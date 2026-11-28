module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_9_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram408_right.bind (run row17503Orientation.signs 2 0x51a4a371))).map Grid.toRows)
private def box17503_9_gram424_run0 : Option (Grid 11) := box17503_9_gram424_run0Rows.map Grid.ofRows
private theorem box17503_9_gram424_run0_eq : (box17503_9_gram408_right.bind (run row17503Orientation.signs 2 0x51a4a371)) = box17503_9_gram424_run0 := by decide +kernel

private theorem box17503_9_gram424_run : box17503_9_gram408_right.bind (run row17503Orientation.signs 2 0x51a4a371) = box17503_9_gram424_run0 :=
  box17503_9_gram424_run0_eq

private def box17503_9_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram424_run0 0 0 8 10 (-72774703502951) false).map Grid.toRows)
private def box17503_9_gram424_left : Option (Grid 11) := box17503_9_gram424_leftRows.map Grid.ofRows
private theorem box17503_9_gram424_left_eq : splitChild? row17503Orientation.signs box17503_9_gram424_run0 0 0 8 10 (-72774703502951) false = box17503_9_gram424_left := by decide +kernel

private def box17503_9_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram424_run0 0 0 8 10 (-72774703502951) true).map Grid.toRows)
private def box17503_9_gram424_right : Option (Grid 11) := box17503_9_gram424_rightRows.map Grid.ofRows
private theorem box17503_9_gram424_right_eq : splitChild? row17503Orientation.signs box17503_9_gram424_run0 0 0 8 10 (-72774703502951) true = box17503_9_gram424_right := by decide +kernel

private theorem box17503_9_gram425_run : box17503_9_gram424_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram424_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram424_left

private def box17503_9_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram424_left 0 0 1 8 (174126806918569) false).map Grid.toRows)
private def box17503_9_gram425_left : Option (Grid 11) := box17503_9_gram425_leftRows.map Grid.ofRows
private theorem box17503_9_gram425_left_eq : splitChild? row17503Orientation.signs box17503_9_gram424_left 0 0 1 8 (174126806918569) false = box17503_9_gram425_left := by decide +kernel

private def box17503_9_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram424_left 0 0 1 8 (174126806918569) true).map Grid.toRows)
private def box17503_9_gram425_right : Option (Grid 11) := box17503_9_gram425_rightRows.map Grid.ofRows
private theorem box17503_9_gram425_right_eq : splitChild? row17503Orientation.signs box17503_9_gram424_left 0 0 1 8 (174126806918569) true = box17503_9_gram425_right := by decide +kernel

private def box17503_9_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram425_left.bind (run row17503Orientation.signs 7 0x9183518353a8a083a38193818031))).map Grid.toRows)
private def box17503_9_gram426_run0 : Option (Grid 11) := box17503_9_gram426_run0Rows.map Grid.ofRows
private theorem box17503_9_gram426_run0_eq : (box17503_9_gram425_left.bind (run row17503Orientation.signs 7 0x9183518353a8a083a38193818031)) = box17503_9_gram426_run0 := by decide +kernel

private theorem box17503_9_gram426_run : box17503_9_gram425_left.bind (run row17503Orientation.signs 7 0x9183518353a8a083a38193818031) = box17503_9_gram426_run0 :=
  box17503_9_gram426_run0_eq

private def box17503_9_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram426_run0 0 0 1 10 (85348871611685) false).map Grid.toRows)
private def box17503_9_gram426_left : Option (Grid 11) := box17503_9_gram426_leftRows.map Grid.ofRows
private theorem box17503_9_gram426_left_eq : splitChild? row17503Orientation.signs box17503_9_gram426_run0 0 0 1 10 (85348871611685) false = box17503_9_gram426_left := by decide +kernel

private def box17503_9_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram426_run0 0 0 1 10 (85348871611685) true).map Grid.toRows)
private def box17503_9_gram426_right : Option (Grid 11) := box17503_9_gram426_rightRows.map Grid.ofRows
private theorem box17503_9_gram426_right_eq : splitChild? row17503Orientation.signs box17503_9_gram426_run0 0 0 1 10 (85348871611685) true = box17503_9_gram426_right := by decide +kernel

private def box17503_9_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram426_left.bind (run row17503Orientation.signs 8 0xa19491a2a251a92121a051879276a2857285a97475a174a19781745182a05187a0879183708387a175a154a19381a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_9_gram427_run0 : Option (Grid 11) := box17503_9_gram427_run0Rows.map Grid.ofRows
private theorem box17503_9_gram427_run0_eq : (box17503_9_gram426_left.bind (run row17503Orientation.signs 8 0xa19491a2a251a92121a051879276a2857285a97475a174a19781745182a05187a0879183708387a175a154a19381a25151a8918487a384a1a381a081)) = box17503_9_gram427_run0 := by decide +kernel

private def box17503_9_gram427_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram427_run0.bind (run row17503Orientation.signs 8 0xa19491a2a251a92121a051879276a2857285a97475a174a19781745182a05187a0879183708387a175a154a1))).map Grid.toRows)
private def box17503_9_gram427_run8 : Option (Grid 11) := box17503_9_gram427_run8Rows.map Grid.ofRows
private theorem box17503_9_gram427_run8_eq : (box17503_9_gram427_run0.bind (run row17503Orientation.signs 8 0xa19491a2a251a92121a051879276a2857285a97475a174a19781745182a05187a0879183708387a175a154a1)) = box17503_9_gram427_run8 := by decide +kernel

private def box17503_9_gram427_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram427_run8.bind (run row17503Orientation.signs 8 0xa19491a2a251a92121a051879276a2857285a97475a174a197817451))).map Grid.toRows)
private def box17503_9_gram427_run16 : Option (Grid 11) := box17503_9_gram427_run16Rows.map Grid.ofRows
private theorem box17503_9_gram427_run16_eq : (box17503_9_gram427_run8.bind (run row17503Orientation.signs 8 0xa19491a2a251a92121a051879276a2857285a97475a174a197817451)) = box17503_9_gram427_run16 := by decide +kernel

private def box17503_9_gram427_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram427_run16.bind (run row17503Orientation.signs 6 0xa19491a2a251a92121a05187))).map Grid.toRows)
private def box17503_9_gram427_run24 : Option (Grid 11) := box17503_9_gram427_run24Rows.map Grid.ofRows
private theorem box17503_9_gram427_run24_eq : (box17503_9_gram427_run16.bind (run row17503Orientation.signs 6 0xa19491a2a251a92121a05187)) = box17503_9_gram427_run24 := by decide +kernel

private theorem box17503_9_gram427_run : box17503_9_gram426_left.bind (run row17503Orientation.signs 30 0xa19491a2a251a92121a051879276a2857285a97475a174a19781745182a05187a0879183708387a175a154a19381a25151a8918487a384a1a381a081) = box17503_9_gram427_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa19491a2a251a92121a051879276a2857285a97475a174a19781745182a05187a0879183708387a175a154a19381a25151a8918487a384a1a381a081 box17503_9_gram427_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa19491a2a251a92121a051879276a2857285a97475a174a19781745182a05187a0879183708387a175a154a1 box17503_9_gram427_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa19491a2a251a92121a051879276a2857285a97475a174a197817451 box17503_9_gram427_run16_eq (box17503_9_gram427_run24_eq)))

def box17503_9_gram427 : Tree 11 := .close 30 0xa19491a2a251a92121a051879276a2857285a97475a174a19781745182a05187a0879183708387a175a154a19381a25151a8918487a384a1a381a081
private theorem box17503_9_gram427_checked : box17503_9_gram427.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram426_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram427_run (by decide +kernel)

private def box17503_9_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram426_right.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_9_gram428_run0 : Option (Grid 11) := box17503_9_gram428_run0Rows.map Grid.ofRows
private theorem box17503_9_gram428_run0_eq : (box17503_9_gram426_right.bind (run row17503Orientation.signs 1 0xa371)) = box17503_9_gram428_run0 := by decide +kernel

private theorem box17503_9_gram428_run : box17503_9_gram426_right.bind (run row17503Orientation.signs 1 0xa371) = box17503_9_gram428_run0 :=
  box17503_9_gram428_run0_eq

private def box17503_9_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram428_run0 0 0 8 10 (-85348871611687) false).map Grid.toRows)
private def box17503_9_gram428_left : Option (Grid 11) := box17503_9_gram428_leftRows.map Grid.ofRows
private theorem box17503_9_gram428_left_eq : splitChild? row17503Orientation.signs box17503_9_gram428_run0 0 0 8 10 (-85348871611687) false = box17503_9_gram428_left := by decide +kernel

private def box17503_9_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram428_run0 0 0 8 10 (-85348871611687) true).map Grid.toRows)
private def box17503_9_gram428_right : Option (Grid 11) := box17503_9_gram428_rightRows.map Grid.ofRows
private theorem box17503_9_gram428_right_eq : splitChild? row17503Orientation.signs box17503_9_gram428_run0 0 0 8 10 (-85348871611687) true = box17503_9_gram428_right := by decide +kernel

private def box17503_9_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram428_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a19781a94191a221a09276a28572a182a021a0a28582a0a28582a0a28582a0a08787a1a981a25151a882a5918487a384a1a381a081))).map Grid.toRows)
private def box17503_9_gram429_run0 : Option (Grid 11) := box17503_9_gram429_run0Rows.map Grid.ofRows
private theorem box17503_9_gram429_run0_eq : (box17503_9_gram428_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a19781a94191a221a09276a28572a182a021a0a28582a0a28582a0a28582a0a08787a1a981a25151a882a5918487a384a1a381a081)) = box17503_9_gram429_run0 := by decide +kernel

private def box17503_9_gram429_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram429_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a19781a94191a221a09276a28572a182a021a0a28582a0a28582a0a28582a0a08787a1a981))).map Grid.toRows)
private def box17503_9_gram429_run8 : Option (Grid 11) := box17503_9_gram429_run8Rows.map Grid.ofRows
private theorem box17503_9_gram429_run8_eq : (box17503_9_gram429_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a19781a94191a221a09276a28572a182a021a0a28582a0a28582a0a28582a0a08787a1a981)) = box17503_9_gram429_run8 := by decide +kernel

private def box17503_9_gram429_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram429_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a19781a94191a221a09276a28572a182a021a0a285))).map Grid.toRows)
private def box17503_9_gram429_run16 : Option (Grid 11) := box17503_9_gram429_run16Rows.map Grid.ofRows
private theorem box17503_9_gram429_run16_eq : (box17503_9_gram429_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a19781a94191a221a09276a28572a182a021a0a285)) = box17503_9_gram429_run16 := by decide +kernel

private def box17503_9_gram429_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram429_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a19781a941))).map Grid.toRows)
private def box17503_9_gram429_run24 : Option (Grid 11) := box17503_9_gram429_run24Rows.map Grid.ofRows
private theorem box17503_9_gram429_run24_eq : (box17503_9_gram429_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a19781a941)) = box17503_9_gram429_run24 := by decide +kernel

private theorem box17503_9_gram429_run : box17503_9_gram428_left.bind (run row17503Orientation.signs 32 0x21a7219772969276976292a19781a94191a221a09276a28572a182a021a0a28582a0a28582a0a28582a0a08787a1a981a25151a882a5918487a384a1a381a081) = box17503_9_gram429_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x21a7219772969276976292a19781a94191a221a09276a28572a182a021a0a28582a0a28582a0a28582a0a08787a1a981a25151a882a5918487a384a1a381a081 box17503_9_gram429_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x21a7219772969276976292a19781a94191a221a09276a28572a182a021a0a28582a0a28582a0a28582a0a08787a1a981 box17503_9_gram429_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x21a7219772969276976292a19781a94191a221a09276a28572a182a021a0a285 box17503_9_gram429_run16_eq (box17503_9_gram429_run24_eq)))

def box17503_9_gram429 : Tree 11 := .close 32 0x21a7219772969276976292a19781a94191a221a09276a28572a182a021a0a28582a0a28582a0a28582a0a08787a1a981a25151a882a5918487a384a1a381a081
private theorem box17503_9_gram429_checked : box17503_9_gram429.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram428_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram429_run (by decide +kernel)

private def box17503_9_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram428_right.bind (run row17503Orientation.signs 8 0x8094905295a192a19041a92121a09276a2857285a97474a140a19781745182a050a8a08787a175a154a1a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_9_gram430_run0 : Option (Grid 11) := box17503_9_gram430_run0Rows.map Grid.ofRows
private theorem box17503_9_gram430_run0_eq : (box17503_9_gram428_right.bind (run row17503Orientation.signs 8 0x8094905295a192a19041a92121a09276a2857285a97474a140a19781745182a050a8a08787a175a154a1a25151a8918487a384a1a381a081)) = box17503_9_gram430_run0 := by decide +kernel

private def box17503_9_gram430_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram430_run0.bind (run row17503Orientation.signs 8 0x8094905295a192a19041a92121a09276a2857285a97474a140a19781745182a050a8a08787a175a1))).map Grid.toRows)
private def box17503_9_gram430_run8 : Option (Grid 11) := box17503_9_gram430_run8Rows.map Grid.ofRows
private theorem box17503_9_gram430_run8_eq : (box17503_9_gram430_run0.bind (run row17503Orientation.signs 8 0x8094905295a192a19041a92121a09276a2857285a97474a140a19781745182a050a8a08787a175a1)) = box17503_9_gram430_run8 := by decide +kernel

private def box17503_9_gram430_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram430_run8.bind (run row17503Orientation.signs 8 0x8094905295a192a19041a92121a09276a2857285a97474a1))).map Grid.toRows)
private def box17503_9_gram430_run16 : Option (Grid 11) := box17503_9_gram430_run16Rows.map Grid.ofRows
private theorem box17503_9_gram430_run16_eq : (box17503_9_gram430_run8.bind (run row17503Orientation.signs 8 0x8094905295a192a19041a92121a09276a2857285a97474a1)) = box17503_9_gram430_run16 := by decide +kernel

private def box17503_9_gram430_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram430_run16.bind (run row17503Orientation.signs 4 0x8094905295a192a1))).map Grid.toRows)
private def box17503_9_gram430_run24 : Option (Grid 11) := box17503_9_gram430_run24Rows.map Grid.ofRows
private theorem box17503_9_gram430_run24_eq : (box17503_9_gram430_run16.bind (run row17503Orientation.signs 4 0x8094905295a192a1)) = box17503_9_gram430_run24 := by decide +kernel

private theorem box17503_9_gram430_run : box17503_9_gram428_right.bind (run row17503Orientation.signs 28 0x8094905295a192a19041a92121a09276a2857285a97474a140a19781745182a050a8a08787a175a154a1a25151a8918487a384a1a381a081) = box17503_9_gram430_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x8094905295a192a19041a92121a09276a2857285a97474a140a19781745182a050a8a08787a175a154a1a25151a8918487a384a1a381a081 box17503_9_gram430_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x8094905295a192a19041a92121a09276a2857285a97474a140a19781745182a050a8a08787a175a1 box17503_9_gram430_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x8094905295a192a19041a92121a09276a2857285a97474a1 box17503_9_gram430_run16_eq (box17503_9_gram430_run24_eq)))

def box17503_9_gram430 : Tree 11 := .close 28 0x8094905295a192a19041a92121a09276a2857285a97474a140a19781745182a050a8a08787a175a154a1a25151a8918487a384a1a381a081
private theorem box17503_9_gram430_checked : box17503_9_gram430.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram428_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram430_run (by decide +kernel)

def box17503_9_gram428 : Tree 11 := .split 1 0xa371 8 10 (-85348871611687) box17503_9_gram429 box17503_9_gram430
private theorem box17503_9_gram428_checked : box17503_9_gram428.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram426_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram428_run box17503_9_gram428_left_eq box17503_9_gram428_right_eq box17503_9_gram429_checked box17503_9_gram430_checked

def box17503_9_gram426 : Tree 11 := .split 7 0x9183518353a8a083a38193818031 1 10 (85348871611685) box17503_9_gram427 box17503_9_gram428
private theorem box17503_9_gram426_checked : box17503_9_gram426.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram425_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram426_run box17503_9_gram426_left_eq box17503_9_gram426_right_eq box17503_9_gram427_checked box17503_9_gram428_checked

private def box17503_9_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram425_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_9_gram431_run0 : Option (Grid 11) := box17503_9_gram431_run0Rows.map Grid.ofRows
private theorem box17503_9_gram431_run0_eq : (box17503_9_gram425_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_9_gram431_run0 := by decide +kernel

private theorem box17503_9_gram431_run : box17503_9_gram425_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_9_gram431_run0 :=
  box17503_9_gram431_run0_eq

private def box17503_9_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram431_run0 0 0 1 10 (85348871611685) false).map Grid.toRows)
private def box17503_9_gram431_left : Option (Grid 11) := box17503_9_gram431_leftRows.map Grid.ofRows
private theorem box17503_9_gram431_left_eq : splitChild? row17503Orientation.signs box17503_9_gram431_run0 0 0 1 10 (85348871611685) false = box17503_9_gram431_left := by decide +kernel

private def box17503_9_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram431_run0 0 0 1 10 (85348871611685) true).map Grid.toRows)
private def box17503_9_gram431_right : Option (Grid 11) := box17503_9_gram431_rightRows.map Grid.ofRows
private theorem box17503_9_gram431_right_eq : splitChild? row17503Orientation.signs box17503_9_gram431_run0 0 0 1 10 (85348871611685) true = box17503_9_gram431_right := by decide +kernel

private theorem box17503_9_gram432_run : box17503_9_gram431_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram431_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram431_left

private def box17503_9_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram431_left 0 0 8 10 (-85348871611687) false).map Grid.toRows)
private def box17503_9_gram432_left : Option (Grid 11) := box17503_9_gram432_leftRows.map Grid.ofRows
private theorem box17503_9_gram432_left_eq : splitChild? row17503Orientation.signs box17503_9_gram431_left 0 0 8 10 (-85348871611687) false = box17503_9_gram432_left := by decide +kernel

private def box17503_9_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram431_left 0 0 8 10 (-85348871611687) true).map Grid.toRows)
private def box17503_9_gram432_right : Option (Grid 11) := box17503_9_gram432_rightRows.map Grid.ofRows
private theorem box17503_9_gram432_right_eq : splitChild? row17503Orientation.signs box17503_9_gram431_left 0 0 8 10 (-85348871611687) true = box17503_9_gram432_right := by decide +kernel

private def box17503_9_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram432_left.bind (run row17503Orientation.signs 5 0x54a151a8a08384a1a381))).map Grid.toRows)
private def box17503_9_gram433_run0 : Option (Grid 11) := box17503_9_gram433_run0Rows.map Grid.ofRows
private theorem box17503_9_gram433_run0_eq : (box17503_9_gram432_left.bind (run row17503Orientation.signs 5 0x54a151a8a08384a1a381)) = box17503_9_gram433_run0 := by decide +kernel

private theorem box17503_9_gram433_run : box17503_9_gram432_left.bind (run row17503Orientation.signs 5 0x54a151a8a08384a1a381) = box17503_9_gram433_run0 :=
  box17503_9_gram433_run0_eq

private def box17503_9_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram433_run0 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram433_left : Option (Grid 11) := box17503_9_gram433_leftRows.map Grid.ofRows
private theorem box17503_9_gram433_left_eq : splitChild? row17503Orientation.signs box17503_9_gram433_run0 0 0 1 8 (186321595754437) false = box17503_9_gram433_left := by decide +kernel

private def box17503_9_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram433_run0 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram433_right : Option (Grid 11) := box17503_9_gram433_rightRows.map Grid.ofRows
private theorem box17503_9_gram433_right_eq : splitChild? row17503Orientation.signs box17503_9_gram433_run0 0 0 1 8 (186321595754437) true = box17503_9_gram433_right := by decide +kernel

private def box17503_9_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram433_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a092769785954387a175a154a172a1a98143814081a2519031215053a851a850a89384918487a384a1a3814381a0818031))).map Grid.toRows)
private def box17503_9_gram434_run0 : Option (Grid 11) := box17503_9_gram434_run0Rows.map Grid.ofRows
private theorem box17503_9_gram434_run0_eq : (box17503_9_gram433_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a092769785954387a175a154a172a1a98143814081a2519031215053a851a850a89384918487a384a1a3814381a0818031)) = box17503_9_gram434_run0 := by decide +kernel

private def box17503_9_gram434_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram434_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a092769785954387a175a154a172a1a98143814081a2519031215053a851a850a8))).map Grid.toRows)
private def box17503_9_gram434_run8 : Option (Grid 11) := box17503_9_gram434_run8Rows.map Grid.ofRows
private theorem box17503_9_gram434_run8_eq : (box17503_9_gram434_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a092769785954387a175a154a172a1a98143814081a2519031215053a851a850a8)) = box17503_9_gram434_run8 := by decide +kernel

private def box17503_9_gram434_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram434_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a092769785954387a175a154a172a1a981))).map Grid.toRows)
private def box17503_9_gram434_run16 : Option (Grid 11) := box17503_9_gram434_run16Rows.map Grid.ofRows
private theorem box17503_9_gram434_run16_eq : (box17503_9_gram434_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a092769785954387a175a154a172a1a981)) = box17503_9_gram434_run16 := by decide +kernel

private def box17503_9_gram434_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram434_run16.bind (run row17503Orientation.signs 6 0x809490a2905292a1a25121a0))).map Grid.toRows)
private def box17503_9_gram434_run24 : Option (Grid 11) := box17503_9_gram434_run24Rows.map Grid.ofRows
private theorem box17503_9_gram434_run24_eq : (box17503_9_gram434_run16.bind (run row17503Orientation.signs 6 0x809490a2905292a1a25121a0)) = box17503_9_gram434_run24 := by decide +kernel

private theorem box17503_9_gram434_run : box17503_9_gram433_left.bind (run row17503Orientation.signs 30 0x809490a2905292a1a25121a092769785954387a175a154a172a1a98143814081a2519031215053a851a850a89384918487a384a1a3814381a0818031) = box17503_9_gram434_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x809490a2905292a1a25121a092769785954387a175a154a172a1a98143814081a2519031215053a851a850a89384918487a384a1a3814381a0818031 box17503_9_gram434_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x809490a2905292a1a25121a092769785954387a175a154a172a1a98143814081a2519031215053a851a850a8 box17503_9_gram434_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a2905292a1a25121a092769785954387a175a154a172a1a981 box17503_9_gram434_run16_eq (box17503_9_gram434_run24_eq)))

def box17503_9_gram434 : Tree 11 := .close 30 0x809490a2905292a1a25121a092769785954387a175a154a172a1a98143814081a2519031215053a851a850a89384918487a384a1a3814381a0818031
private theorem box17503_9_gram434_checked : box17503_9_gram434.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram433_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram434_run (by decide +kernel)

private def box17503_9_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram433_right.bind (run row17503Orientation.signs 8 0x512021a99276a28597a1725182a021a097a475a174a17451a251a941215075a891a851a850a8918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram435_run0 : Option (Grid 11) := box17503_9_gram435_run0Rows.map Grid.ofRows
private theorem box17503_9_gram435_run0_eq : (box17503_9_gram433_right.bind (run row17503Orientation.signs 8 0x512021a99276a28597a1725182a021a097a475a174a17451a251a941215075a891a851a850a8918487a384a1a381a0818031)) = box17503_9_gram435_run0 := by decide +kernel

private def box17503_9_gram435_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram435_run0.bind (run row17503Orientation.signs 8 0x512021a99276a28597a1725182a021a097a475a174a17451a251a941215075a891a8))).map Grid.toRows)
private def box17503_9_gram435_run8 : Option (Grid 11) := box17503_9_gram435_run8Rows.map Grid.ofRows
private theorem box17503_9_gram435_run8_eq : (box17503_9_gram435_run0.bind (run row17503Orientation.signs 8 0x512021a99276a28597a1725182a021a097a475a174a17451a251a941215075a891a8)) = box17503_9_gram435_run8 := by decide +kernel

private def box17503_9_gram435_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram435_run8.bind (run row17503Orientation.signs 8 0x512021a99276a28597a1725182a021a097a4))).map Grid.toRows)
private def box17503_9_gram435_run16 : Option (Grid 11) := box17503_9_gram435_run16Rows.map Grid.ofRows
private theorem box17503_9_gram435_run16_eq : (box17503_9_gram435_run8.bind (run row17503Orientation.signs 8 0x512021a99276a28597a1725182a021a097a4)) = box17503_9_gram435_run16 := by decide +kernel

private def box17503_9_gram435_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram435_run16.bind (run row17503Orientation.signs 1 0x5120))).map Grid.toRows)
private def box17503_9_gram435_run24 : Option (Grid 11) := box17503_9_gram435_run24Rows.map Grid.ofRows
private theorem box17503_9_gram435_run24_eq : (box17503_9_gram435_run16.bind (run row17503Orientation.signs 1 0x5120)) = box17503_9_gram435_run24 := by decide +kernel

private theorem box17503_9_gram435_run : box17503_9_gram433_right.bind (run row17503Orientation.signs 25 0x512021a99276a28597a1725182a021a097a475a174a17451a251a941215075a891a851a850a8918487a384a1a381a0818031) = box17503_9_gram435_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x512021a99276a28597a1725182a021a097a475a174a17451a251a941215075a891a851a850a8918487a384a1a381a0818031 box17503_9_gram435_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x512021a99276a28597a1725182a021a097a475a174a17451a251a941215075a891a8 box17503_9_gram435_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x512021a99276a28597a1725182a021a097a4 box17503_9_gram435_run16_eq (box17503_9_gram435_run24_eq)))

def box17503_9_gram435 : Tree 11 := .close 25 0x512021a99276a28597a1725182a021a097a475a174a17451a251a941215075a891a851a850a8918487a384a1a381a0818031
private theorem box17503_9_gram435_checked : box17503_9_gram435.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram433_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram435_run (by decide +kernel)

def box17503_9_gram433 : Tree 11 := .split 5 0x54a151a8a08384a1a381 1 8 (186321595754437) box17503_9_gram434 box17503_9_gram435
private theorem box17503_9_gram433_checked : box17503_9_gram433.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram432_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram433_run box17503_9_gram433_left_eq box17503_9_gram433_right_eq box17503_9_gram434_checked box17503_9_gram435_checked

private def box17503_9_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram432_right.bind (run row17503Orientation.signs 8 0x87a187a575a174a154a17451a25151a8518375a154a175a853a851a887a3a08384a1a381))).map Grid.toRows)
private def box17503_9_gram436_run0 : Option (Grid 11) := box17503_9_gram436_run0Rows.map Grid.ofRows
private theorem box17503_9_gram436_run0_eq : (box17503_9_gram432_right.bind (run row17503Orientation.signs 8 0x87a187a575a174a154a17451a25151a8518375a154a175a853a851a887a3a08384a1a381)) = box17503_9_gram436_run0 := by decide +kernel

private def box17503_9_gram436_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram436_run0.bind (run row17503Orientation.signs 8 0x87a187a575a174a154a17451a25151a8518375a1))).map Grid.toRows)
private def box17503_9_gram436_run8 : Option (Grid 11) := box17503_9_gram436_run8Rows.map Grid.ofRows
private theorem box17503_9_gram436_run8_eq : (box17503_9_gram436_run0.bind (run row17503Orientation.signs 8 0x87a187a575a174a154a17451a25151a8518375a1)) = box17503_9_gram436_run8 := by decide +kernel

private def box17503_9_gram436_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram436_run8.bind (run row17503Orientation.signs 2 0x87a187a5))).map Grid.toRows)
private def box17503_9_gram436_run16 : Option (Grid 11) := box17503_9_gram436_run16Rows.map Grid.ofRows
private theorem box17503_9_gram436_run16_eq : (box17503_9_gram436_run8.bind (run row17503Orientation.signs 2 0x87a187a5)) = box17503_9_gram436_run16 := by decide +kernel

private theorem box17503_9_gram436_run : box17503_9_gram432_right.bind (run row17503Orientation.signs 18 0x87a187a575a174a154a17451a25151a8518375a154a175a853a851a887a3a08384a1a381) = box17503_9_gram436_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x87a187a575a174a154a17451a25151a8518375a154a175a853a851a887a3a08384a1a381 box17503_9_gram436_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x87a187a575a174a154a17451a25151a8518375a1 box17503_9_gram436_run8_eq (box17503_9_gram436_run16_eq))

private def box17503_9_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram436_run16 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram436_left : Option (Grid 11) := box17503_9_gram436_leftRows.map Grid.ofRows
private theorem box17503_9_gram436_left_eq : splitChild? row17503Orientation.signs box17503_9_gram436_run16 0 0 1 8 (186321595754437) false = box17503_9_gram436_left := by decide +kernel

private def box17503_9_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram436_run16 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram436_right : Option (Grid 11) := box17503_9_gram436_rightRows.map Grid.ofRows
private theorem box17503_9_gram436_right_eq : splitChild? row17503Orientation.signs box17503_9_gram436_run16 0 0 1 8 (186321595754437) true = box17503_9_gram436_right := by decide +kernel

private def box17503_9_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram436_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285954397a154a142a1a98197814381a251425182a0215053a851a850a8a0879384918487a184a1a3814381a0818031))).map Grid.toRows)
private def box17503_9_gram437_run0 : Option (Grid 11) := box17503_9_gram437_run0Rows.map Grid.ofRows
private theorem box17503_9_gram437_run0_eq : (box17503_9_gram436_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285954397a154a142a1a98197814381a251425182a0215053a851a850a8a0879384918487a184a1a3814381a0818031)) = box17503_9_gram437_run0 := by decide +kernel

private def box17503_9_gram437_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram437_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285954397a154a142a1a98197814381a251425182a0215053a851a850a8a087))).map Grid.toRows)
private def box17503_9_gram437_run8 : Option (Grid 11) := box17503_9_gram437_run8Rows.map Grid.ofRows
private theorem box17503_9_gram437_run8_eq : (box17503_9_gram437_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285954397a154a142a1a98197814381a251425182a0215053a851a850a8a087)) = box17503_9_gram437_run8 := by decide +kernel

private def box17503_9_gram437_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram437_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285954397a154a142a1a98197814381))).map Grid.toRows)
private def box17503_9_gram437_run16 : Option (Grid 11) := box17503_9_gram437_run16Rows.map Grid.ofRows
private theorem box17503_9_gram437_run16_eq : (box17503_9_gram437_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285954397a154a142a1a98197814381)) = box17503_9_gram437_run16 := by decide +kernel

private def box17503_9_gram437_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram437_run16.bind (run row17503Orientation.signs 7 0x429882a742a772969276a2859285))).map Grid.toRows)
private def box17503_9_gram437_run24 : Option (Grid 11) := box17503_9_gram437_run24Rows.map Grid.ofRows
private theorem box17503_9_gram437_run24_eq : (box17503_9_gram437_run16.bind (run row17503Orientation.signs 7 0x429882a742a772969276a2859285)) = box17503_9_gram437_run24 := by decide +kernel

private theorem box17503_9_gram437_run : box17503_9_gram436_left.bind (run row17503Orientation.signs 31 0x429882a742a772969276a28592857285954397a154a142a1a98197814381a251425182a0215053a851a850a8a0879384918487a184a1a3814381a0818031) = box17503_9_gram437_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x429882a742a772969276a28592857285954397a154a142a1a98197814381a251425182a0215053a851a850a8a0879384918487a184a1a3814381a0818031 box17503_9_gram437_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x429882a742a772969276a28592857285954397a154a142a1a98197814381a251425182a0215053a851a850a8a087 box17503_9_gram437_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x429882a742a772969276a28592857285954397a154a142a1a98197814381 box17503_9_gram437_run16_eq (box17503_9_gram437_run24_eq)))

def box17503_9_gram437 : Tree 11 := .close 31 0x429882a742a772969276a28592857285954397a154a142a1a98197814381a251425182a0215053a851a850a8a0879384918487a184a1a3814381a0818031
private theorem box17503_9_gram437_checked : box17503_9_gram437.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram436_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram437_run (by decide +kernel)

private def box17503_9_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram436_right.bind (run row17503Orientation.signs 8 0x91434392934292a142a1a25121a0321021a9429892769785a28592859384954375a154a1438172514251a94182a021a053a891a851a89384918484a1a3814381a0818031))).map Grid.toRows)
private def box17503_9_gram438_run0 : Option (Grid 11) := box17503_9_gram438_run0Rows.map Grid.ofRows
private theorem box17503_9_gram438_run0_eq : (box17503_9_gram436_right.bind (run row17503Orientation.signs 8 0x91434392934292a142a1a25121a0321021a9429892769785a28592859384954375a154a1438172514251a94182a021a053a891a851a89384918484a1a3814381a0818031)) = box17503_9_gram438_run0 := by decide +kernel

private def box17503_9_gram438_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram438_run0.bind (run row17503Orientation.signs 8 0x91434392934292a142a1a25121a0321021a9429892769785a28592859384954375a154a1438172514251a94182a021a053a891a8))).map Grid.toRows)
private def box17503_9_gram438_run8 : Option (Grid 11) := box17503_9_gram438_run8Rows.map Grid.ofRows
private theorem box17503_9_gram438_run8_eq : (box17503_9_gram438_run0.bind (run row17503Orientation.signs 8 0x91434392934292a142a1a25121a0321021a9429892769785a28592859384954375a154a1438172514251a94182a021a053a891a8)) = box17503_9_gram438_run8 := by decide +kernel

private def box17503_9_gram438_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram438_run8.bind (run row17503Orientation.signs 8 0x91434392934292a142a1a25121a0321021a9429892769785a28592859384954375a154a1))).map Grid.toRows)
private def box17503_9_gram438_run16 : Option (Grid 11) := box17503_9_gram438_run16Rows.map Grid.ofRows
private theorem box17503_9_gram438_run16_eq : (box17503_9_gram438_run8.bind (run row17503Orientation.signs 8 0x91434392934292a142a1a25121a0321021a9429892769785a28592859384954375a154a1)) = box17503_9_gram438_run16 := by decide +kernel

private def box17503_9_gram438_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram438_run16.bind (run row17503Orientation.signs 8 0x91434392934292a142a1a25121a0321021a94298))).map Grid.toRows)
private def box17503_9_gram438_run24 : Option (Grid 11) := box17503_9_gram438_run24Rows.map Grid.ofRows
private theorem box17503_9_gram438_run24_eq : (box17503_9_gram438_run16.bind (run row17503Orientation.signs 8 0x91434392934292a142a1a25121a0321021a94298)) = box17503_9_gram438_run24 := by decide +kernel

private def box17503_9_gram438_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram438_run24.bind (run row17503Orientation.signs 2 0x91434392))).map Grid.toRows)
private def box17503_9_gram438_run32 : Option (Grid 11) := box17503_9_gram438_run32Rows.map Grid.ofRows
private theorem box17503_9_gram438_run32_eq : (box17503_9_gram438_run24.bind (run row17503Orientation.signs 2 0x91434392)) = box17503_9_gram438_run32 := by decide +kernel

private theorem box17503_9_gram438_run : box17503_9_gram436_right.bind (run row17503Orientation.signs 34 0x91434392934292a142a1a25121a0321021a9429892769785a28592859384954375a154a1438172514251a94182a021a053a891a851a89384918484a1a3814381a0818031) = box17503_9_gram438_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x91434392934292a142a1a25121a0321021a9429892769785a28592859384954375a154a1438172514251a94182a021a053a891a851a89384918484a1a3814381a0818031 box17503_9_gram438_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x91434392934292a142a1a25121a0321021a9429892769785a28592859384954375a154a1438172514251a94182a021a053a891a8 box17503_9_gram438_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x91434392934292a142a1a25121a0321021a9429892769785a28592859384954375a154a1 box17503_9_gram438_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x91434392934292a142a1a25121a0321021a94298 box17503_9_gram438_run24_eq (box17503_9_gram438_run32_eq))))

def box17503_9_gram438 : Tree 11 := .close 34 0x91434392934292a142a1a25121a0321021a9429892769785a28592859384954375a154a1438172514251a94182a021a053a891a851a89384918484a1a3814381a0818031
private theorem box17503_9_gram438_checked : box17503_9_gram438.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram436_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram438_run (by decide +kernel)

def box17503_9_gram436 : Tree 11 := .split 18 0x87a187a575a174a154a17451a25151a8518375a154a175a853a851a887a3a08384a1a381 1 8 (186321595754437) box17503_9_gram437 box17503_9_gram438
private theorem box17503_9_gram436_checked : box17503_9_gram436.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram432_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram436_run box17503_9_gram436_left_eq box17503_9_gram436_right_eq box17503_9_gram437_checked box17503_9_gram438_checked

def box17503_9_gram432 : Tree 11 := .split 0 0x0 8 10 (-85348871611687) box17503_9_gram433 box17503_9_gram436
private theorem box17503_9_gram432_checked : box17503_9_gram432.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram431_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram432_run box17503_9_gram432_left_eq box17503_9_gram432_right_eq box17503_9_gram433_checked box17503_9_gram436_checked

private def box17503_9_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram431_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_9_gram439_run0 : Option (Grid 11) := box17503_9_gram439_run0Rows.map Grid.ofRows
private theorem box17503_9_gram439_run0_eq : (box17503_9_gram431_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_9_gram439_run0 := by decide +kernel

private theorem box17503_9_gram439_run : box17503_9_gram431_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_9_gram439_run0 :=
  box17503_9_gram439_run0_eq

private def box17503_9_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram439_run0 0 0 8 10 (-85348871611687) false).map Grid.toRows)
private def box17503_9_gram439_left : Option (Grid 11) := box17503_9_gram439_leftRows.map Grid.ofRows
private theorem box17503_9_gram439_left_eq : splitChild? row17503Orientation.signs box17503_9_gram439_run0 0 0 8 10 (-85348871611687) false = box17503_9_gram439_left := by decide +kernel

private def box17503_9_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram439_run0 0 0 8 10 (-85348871611687) true).map Grid.toRows)
private def box17503_9_gram439_right : Option (Grid 11) := box17503_9_gram439_rightRows.map Grid.ofRows
private theorem box17503_9_gram439_right_eq : splitChild? row17503Orientation.signs box17503_9_gram439_run0 0 0 8 10 (-85348871611687) true = box17503_9_gram439_right := by decide +kernel

private def box17503_9_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram439_left.bind (run row17503Orientation.signs 7 0xa041403154a1438191a851a884a1))).map Grid.toRows)
private def box17503_9_gram440_run0 : Option (Grid 11) := box17503_9_gram440_run0Rows.map Grid.ofRows
private theorem box17503_9_gram440_run0_eq : (box17503_9_gram439_left.bind (run row17503Orientation.signs 7 0xa041403154a1438191a851a884a1)) = box17503_9_gram440_run0 := by decide +kernel

private theorem box17503_9_gram440_run : box17503_9_gram439_left.bind (run row17503Orientation.signs 7 0xa041403154a1438191a851a884a1) = box17503_9_gram440_run0 :=
  box17503_9_gram440_run0_eq

private def box17503_9_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram440_run0 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram440_left : Option (Grid 11) := box17503_9_gram440_leftRows.map Grid.ofRows
private theorem box17503_9_gram440_left_eq : splitChild? row17503Orientation.signs box17503_9_gram440_run0 0 0 1 8 (186321595754437) false = box17503_9_gram440_left := by decide +kernel

private def box17503_9_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram440_run0 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram440_right : Option (Grid 11) := box17503_9_gram440_rightRows.map Grid.ofRows
private theorem box17503_9_gram440_right_eq : splitChild? row17503Orientation.signs box17503_9_gram440_run0 0 0 1 8 (186321595754437) true = box17503_9_gram440_right := by decide +kernel

private def box17503_9_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram440_left.bind (run row17503Orientation.signs 8 0x927697a4a92072969276a2859285905292a1a2517251502182a021a0a9809276a285725182a021a090849543904375a174a154a143817451a251903175a853a851a850a89384918487a384a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_9_gram441_run0 : Option (Grid 11) := box17503_9_gram441_run0Rows.map Grid.ofRows
private theorem box17503_9_gram441_run0_eq : (box17503_9_gram440_left.bind (run row17503Orientation.signs 8 0x927697a4a92072969276a2859285905292a1a2517251502182a021a0a9809276a285725182a021a090849543904375a174a154a143817451a251903175a853a851a850a89384918487a384a140a1a3814381a0818031)) = box17503_9_gram441_run0 := by decide +kernel

private def box17503_9_gram441_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram441_run0.bind (run row17503Orientation.signs 8 0x927697a4a92072969276a2859285905292a1a2517251502182a021a0a9809276a285725182a021a090849543904375a174a154a143817451a251903175a853a851a850a89384))).map Grid.toRows)
private def box17503_9_gram441_run8 : Option (Grid 11) := box17503_9_gram441_run8Rows.map Grid.ofRows
private theorem box17503_9_gram441_run8_eq : (box17503_9_gram441_run0.bind (run row17503Orientation.signs 8 0x927697a4a92072969276a2859285905292a1a2517251502182a021a0a9809276a285725182a021a090849543904375a174a154a143817451a251903175a853a851a850a89384)) = box17503_9_gram441_run8 := by decide +kernel

private def box17503_9_gram441_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram441_run8.bind (run row17503Orientation.signs 8 0x927697a4a92072969276a2859285905292a1a2517251502182a021a0a9809276a285725182a021a090849543904375a174a154a14381))).map Grid.toRows)
private def box17503_9_gram441_run16 : Option (Grid 11) := box17503_9_gram441_run16Rows.map Grid.ofRows
private theorem box17503_9_gram441_run16_eq : (box17503_9_gram441_run8.bind (run row17503Orientation.signs 8 0x927697a4a92072969276a2859285905292a1a2517251502182a021a0a9809276a285725182a021a090849543904375a174a154a14381)) = box17503_9_gram441_run16 := by decide +kernel

private def box17503_9_gram441_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram441_run16.bind (run row17503Orientation.signs 8 0x927697a4a92072969276a2859285905292a1a2517251502182a021a0a9809276a285725182a0))).map Grid.toRows)
private def box17503_9_gram441_run24 : Option (Grid 11) := box17503_9_gram441_run24Rows.map Grid.ofRows
private theorem box17503_9_gram441_run24_eq : (box17503_9_gram441_run16.bind (run row17503Orientation.signs 8 0x927697a4a92072969276a2859285905292a1a2517251502182a021a0a9809276a285725182a0)) = box17503_9_gram441_run24 := by decide +kernel

private def box17503_9_gram441_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram441_run24.bind (run row17503Orientation.signs 8 0x927697a4a92072969276a2859285905292a1a2517251))).map Grid.toRows)
private def box17503_9_gram441_run32 : Option (Grid 11) := box17503_9_gram441_run32Rows.map Grid.ofRows
private theorem box17503_9_gram441_run32_eq : (box17503_9_gram441_run24.bind (run row17503Orientation.signs 8 0x927697a4a92072969276a2859285905292a1a2517251)) = box17503_9_gram441_run32 := by decide +kernel

private def box17503_9_gram441_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram441_run32.bind (run row17503Orientation.signs 3 0x927697a4a920))).map Grid.toRows)
private def box17503_9_gram441_run40 : Option (Grid 11) := box17503_9_gram441_run40Rows.map Grid.ofRows
private theorem box17503_9_gram441_run40_eq : (box17503_9_gram441_run32.bind (run row17503Orientation.signs 3 0x927697a4a920)) = box17503_9_gram441_run40 := by decide +kernel

private theorem box17503_9_gram441_run : box17503_9_gram440_left.bind (run row17503Orientation.signs 43 0x927697a4a92072969276a2859285905292a1a2517251502182a021a0a9809276a285725182a021a090849543904375a174a154a143817451a251903175a853a851a850a89384918487a384a140a1a3814381a0818031) = box17503_9_gram441_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x927697a4a92072969276a2859285905292a1a2517251502182a021a0a9809276a285725182a021a090849543904375a174a154a143817451a251903175a853a851a850a89384918487a384a140a1a3814381a0818031 box17503_9_gram441_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x927697a4a92072969276a2859285905292a1a2517251502182a021a0a9809276a285725182a021a090849543904375a174a154a143817451a251903175a853a851a850a89384 box17503_9_gram441_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x927697a4a92072969276a2859285905292a1a2517251502182a021a0a9809276a285725182a021a090849543904375a174a154a14381 box17503_9_gram441_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x927697a4a92072969276a2859285905292a1a2517251502182a021a0a9809276a285725182a0 box17503_9_gram441_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x927697a4a92072969276a2859285905292a1a2517251 box17503_9_gram441_run32_eq (box17503_9_gram441_run40_eq)))))

def box17503_9_gram441 : Tree 11 := .close 43 0x927697a4a92072969276a2859285905292a1a2517251502182a021a0a9809276a285725182a021a090849543904375a174a154a143817451a251903175a853a851a850a89384918487a384a140a1a3814381a0818031
private theorem box17503_9_gram441_checked : box17503_9_gram441.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram440_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram441_run (by decide +kernel)

private def box17503_9_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram440_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a075a1a25191a851a8918484a1a0818031))).map Grid.toRows)
private def box17503_9_gram442_run0 : Option (Grid 11) := box17503_9_gram442_run0Rows.map Grid.ofRows
private theorem box17503_9_gram442_run0_eq : (box17503_9_gram440_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a075a1a25191a851a8918484a1a0818031)) = box17503_9_gram442_run0 := by decide +kernel

private def box17503_9_gram442_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram442_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0))).map Grid.toRows)
private def box17503_9_gram442_run8 : Option (Grid 11) := box17503_9_gram442_run8Rows.map Grid.ofRows
private theorem box17503_9_gram442_run8_eq : (box17503_9_gram442_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0)) = box17503_9_gram442_run8 := by decide +kernel

private def box17503_9_gram442_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram442_run8.bind (run row17503Orientation.signs 4 0xa25121a0a25121a0))).map Grid.toRows)
private def box17503_9_gram442_run16 : Option (Grid 11) := box17503_9_gram442_run16Rows.map Grid.ofRows
private theorem box17503_9_gram442_run16_eq : (box17503_9_gram442_run8.bind (run row17503Orientation.signs 4 0xa25121a0a25121a0)) = box17503_9_gram442_run16 := by decide +kernel

private theorem box17503_9_gram442_run : box17503_9_gram440_right.bind (run row17503Orientation.signs 20 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a075a1a25191a851a8918484a1a0818031) = box17503_9_gram442_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a075a1a25191a851a8918484a1a0818031 box17503_9_gram442_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0 box17503_9_gram442_run8_eq (box17503_9_gram442_run16_eq))

private def box17503_9_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram442_run16 0 0 1 10 (91635955666053) false).map Grid.toRows)
private def box17503_9_gram442_left : Option (Grid 11) := box17503_9_gram442_leftRows.map Grid.ofRows
private theorem box17503_9_gram442_left_eq : splitChild? row17503Orientation.signs box17503_9_gram442_run16 0 0 1 10 (91635955666053) false = box17503_9_gram442_left := by decide +kernel

private def box17503_9_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram442_run16 0 0 1 10 (91635955666053) true).map Grid.toRows)
private def box17503_9_gram442_right : Option (Grid 11) := box17503_9_gram442_rightRows.map Grid.ofRows
private theorem box17503_9_gram442_right_eq : splitChild? row17503Orientation.signs box17503_9_gram442_run16 0 0 1 10 (91635955666053) true = box17503_9_gram442_right := by decide +kernel

private def box17503_9_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram442_left.bind (run row17503Orientation.signs 8 0x512021a951a850a89276918497a184a1a081a2517251a941502121a0))).map Grid.toRows)
private def box17503_9_gram443_run0 : Option (Grid 11) := box17503_9_gram443_run0Rows.map Grid.ofRows
private theorem box17503_9_gram443_run0_eq : (box17503_9_gram442_left.bind (run row17503Orientation.signs 8 0x512021a951a850a89276918497a184a1a081a2517251a941502121a0)) = box17503_9_gram443_run0 := by decide +kernel

private def box17503_9_gram443_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram443_run0.bind (run row17503Orientation.signs 6 0x512021a951a850a892769184))).map Grid.toRows)
private def box17503_9_gram443_run8 : Option (Grid 11) := box17503_9_gram443_run8Rows.map Grid.ofRows
private theorem box17503_9_gram443_run8_eq : (box17503_9_gram443_run0.bind (run row17503Orientation.signs 6 0x512021a951a850a892769184)) = box17503_9_gram443_run8 := by decide +kernel

private theorem box17503_9_gram443_run : box17503_9_gram442_left.bind (run row17503Orientation.signs 14 0x512021a951a850a89276918497a184a1a081a2517251a941502121a0) = box17503_9_gram443_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x512021a951a850a89276918497a184a1a081a2517251a941502121a0 box17503_9_gram443_run0_eq (box17503_9_gram443_run8_eq)

def box17503_9_gram443 : Tree 11 := .close 14 0x512021a951a850a89276918497a184a1a081a2517251a941502121a0
private theorem box17503_9_gram443_checked : box17503_9_gram443.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram442_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram443_run (by decide +kernel)

private def box17503_9_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram442_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a94121a091a851a87296918497a184a192a1a081a941))).map Grid.toRows)
private def box17503_9_gram444_run0 : Option (Grid 11) := box17503_9_gram444_run0Rows.map Grid.ofRows
private theorem box17503_9_gram444_run0_eq : (box17503_9_gram442_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a94121a091a851a87296918497a184a192a1a081a941)) = box17503_9_gram444_run0 := by decide +kernel

private def box17503_9_gram444_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram444_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a94121a091a8))).map Grid.toRows)
private def box17503_9_gram444_run8 : Option (Grid 11) := box17503_9_gram444_run8Rows.map Grid.ofRows
private theorem box17503_9_gram444_run8_eq : (box17503_9_gram444_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a94121a091a8)) = box17503_9_gram444_run8 := by decide +kernel

private def box17503_9_gram444_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram444_run8.bind (run row17503Orientation.signs 4 0x21a7219772969276))).map Grid.toRows)
private def box17503_9_gram444_run16 : Option (Grid 11) := box17503_9_gram444_run16Rows.map Grid.ofRows
private theorem box17503_9_gram444_run16_eq : (box17503_9_gram444_run8.bind (run row17503Orientation.signs 4 0x21a7219772969276)) = box17503_9_gram444_run16 := by decide +kernel

private theorem box17503_9_gram444_run : box17503_9_gram442_right.bind (run row17503Orientation.signs 20 0x21a7219772969276976297a192a1a2517251a94121a091a851a87296918497a184a192a1a081a941) = box17503_9_gram444_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x21a7219772969276976297a192a1a2517251a94121a091a851a87296918497a184a192a1a081a941 box17503_9_gram444_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x21a7219772969276976297a192a1a2517251a94121a091a8 box17503_9_gram444_run8_eq (box17503_9_gram444_run16_eq))

def box17503_9_gram444 : Tree 11 := .close 20 0x21a7219772969276976297a192a1a2517251a94121a091a851a87296918497a184a192a1a081a941
private theorem box17503_9_gram444_checked : box17503_9_gram444.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram442_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram444_run (by decide +kernel)

def box17503_9_gram442 : Tree 11 := .split 20 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a075a1a25191a851a8918484a1a0818031 1 10 (91635955666053) box17503_9_gram443 box17503_9_gram444
private theorem box17503_9_gram442_checked : box17503_9_gram442.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram440_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram442_run box17503_9_gram442_left_eq box17503_9_gram442_right_eq box17503_9_gram443_checked box17503_9_gram444_checked

def box17503_9_gram440 : Tree 11 := .split 7 0xa041403154a1438191a851a884a1 1 8 (186321595754437) box17503_9_gram441 box17503_9_gram442
private theorem box17503_9_gram440_checked : box17503_9_gram440.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram439_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram440_run box17503_9_gram440_left_eq box17503_9_gram440_right_eq box17503_9_gram441_checked box17503_9_gram442_checked

private def box17503_9_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram439_right.bind (run row17503Orientation.signs 8 0x74a1745187a575a154a1a25151a8a083a381))).map Grid.toRows)
private def box17503_9_gram445_run0 : Option (Grid 11) := box17503_9_gram445_run0Rows.map Grid.ofRows
private theorem box17503_9_gram445_run0_eq : (box17503_9_gram439_right.bind (run row17503Orientation.signs 8 0x74a1745187a575a154a1a25151a8a083a381)) = box17503_9_gram445_run0 := by decide +kernel

private def box17503_9_gram445_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram445_run0.bind (run row17503Orientation.signs 1 0x74a1))).map Grid.toRows)
private def box17503_9_gram445_run8 : Option (Grid 11) := box17503_9_gram445_run8Rows.map Grid.ofRows
private theorem box17503_9_gram445_run8_eq : (box17503_9_gram445_run0.bind (run row17503Orientation.signs 1 0x74a1)) = box17503_9_gram445_run8 := by decide +kernel

private theorem box17503_9_gram445_run : box17503_9_gram439_right.bind (run row17503Orientation.signs 9 0x74a1745187a575a154a1a25151a8a083a381) = box17503_9_gram445_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x74a1745187a575a154a1a25151a8a083a381 box17503_9_gram445_run0_eq (box17503_9_gram445_run8_eq)

private def box17503_9_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram445_run8 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram445_left : Option (Grid 11) := box17503_9_gram445_leftRows.map Grid.ofRows
private theorem box17503_9_gram445_left_eq : splitChild? row17503Orientation.signs box17503_9_gram445_run8 0 0 1 8 (186321595754437) false = box17503_9_gram445_left := by decide +kernel

private def box17503_9_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram445_run8 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram445_right : Option (Grid 11) := box17503_9_gram445_rightRows.map Grid.ofRows
private theorem box17503_9_gram445_right_eq : splitChild? row17503Orientation.signs box17503_9_gram445_run8 0 0 1 8 (186321595754437) true = box17503_9_gram445_right := by decide +kernel

private def box17503_9_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram445_left.bind (run row17503Orientation.signs 8 0x429882a742a7729692769785a285928595437251425182a021a0a285938475a154a1438182a053a851a887a184a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram446_run0 : Option (Grid 11) := box17503_9_gram446_run0Rows.map Grid.ofRows
private theorem box17503_9_gram446_run0_eq : (box17503_9_gram445_left.bind (run row17503Orientation.signs 8 0x429882a742a7729692769785a285928595437251425182a021a0a285938475a154a1438182a053a851a887a184a1a381a0818031)) = box17503_9_gram446_run0 := by decide +kernel

private def box17503_9_gram446_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram446_run0.bind (run row17503Orientation.signs 8 0x429882a742a7729692769785a285928595437251425182a021a0a285938475a154a14381))).map Grid.toRows)
private def box17503_9_gram446_run8 : Option (Grid 11) := box17503_9_gram446_run8Rows.map Grid.ofRows
private theorem box17503_9_gram446_run8_eq : (box17503_9_gram446_run0.bind (run row17503Orientation.signs 8 0x429882a742a7729692769785a285928595437251425182a021a0a285938475a154a14381)) = box17503_9_gram446_run8 := by decide +kernel

private def box17503_9_gram446_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram446_run8.bind (run row17503Orientation.signs 8 0x429882a742a7729692769785a285928595437251))).map Grid.toRows)
private def box17503_9_gram446_run16 : Option (Grid 11) := box17503_9_gram446_run16Rows.map Grid.ofRows
private theorem box17503_9_gram446_run16_eq : (box17503_9_gram446_run8.bind (run row17503Orientation.signs 8 0x429882a742a7729692769785a285928595437251)) = box17503_9_gram446_run16 := by decide +kernel

private def box17503_9_gram446_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram446_run16.bind (run row17503Orientation.signs 2 0x429882a7))).map Grid.toRows)
private def box17503_9_gram446_run24 : Option (Grid 11) := box17503_9_gram446_run24Rows.map Grid.ofRows
private theorem box17503_9_gram446_run24_eq : (box17503_9_gram446_run16.bind (run row17503Orientation.signs 2 0x429882a7)) = box17503_9_gram446_run24 := by decide +kernel

private theorem box17503_9_gram446_run : box17503_9_gram445_left.bind (run row17503Orientation.signs 26 0x429882a742a7729692769785a285928595437251425182a021a0a285938475a154a1438182a053a851a887a184a1a381a0818031) = box17503_9_gram446_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x429882a742a7729692769785a285928595437251425182a021a0a285938475a154a1438182a053a851a887a184a1a381a0818031 box17503_9_gram446_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x429882a742a7729692769785a285928595437251425182a021a0a285938475a154a14381 box17503_9_gram446_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x429882a742a7729692769785a285928595437251 box17503_9_gram446_run16_eq (box17503_9_gram446_run24_eq)))

def box17503_9_gram446 : Tree 11 := .close 26 0x429882a742a7729692769785a285928595437251425182a021a0a285938475a154a1438182a053a851a887a184a1a381a0818031
private theorem box17503_9_gram446_checked : box17503_9_gram446.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram445_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram446_run (by decide +kernel)

private def box17503_9_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram445_right.bind (run row17503Orientation.signs 8 0x9276725121a0a28582a0a28582a0a28582a075a1a25191a851a8918484a1a0818031))).map Grid.toRows)
private def box17503_9_gram447_run0 : Option (Grid 11) := box17503_9_gram447_run0Rows.map Grid.ofRows
private theorem box17503_9_gram447_run0_eq : (box17503_9_gram445_right.bind (run row17503Orientation.signs 8 0x9276725121a0a28582a0a28582a0a28582a075a1a25191a851a8918484a1a0818031)) = box17503_9_gram447_run0 := by decide +kernel

private def box17503_9_gram447_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram447_run0.bind (run row17503Orientation.signs 8 0x9276725121a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_9_gram447_run8 : Option (Grid 11) := box17503_9_gram447_run8Rows.map Grid.ofRows
private theorem box17503_9_gram447_run8_eq : (box17503_9_gram447_run0.bind (run row17503Orientation.signs 8 0x9276725121a0a28582a0a28582a0a28582a0)) = box17503_9_gram447_run8 := by decide +kernel

private def box17503_9_gram447_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram447_run8.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_9_gram447_run16 : Option (Grid 11) := box17503_9_gram447_run16Rows.map Grid.ofRows
private theorem box17503_9_gram447_run16_eq : (box17503_9_gram447_run8.bind (run row17503Orientation.signs 1 0x9276)) = box17503_9_gram447_run16 := by decide +kernel

private theorem box17503_9_gram447_run : box17503_9_gram445_right.bind (run row17503Orientation.signs 17 0x9276725121a0a28582a0a28582a0a28582a075a1a25191a851a8918484a1a0818031) = box17503_9_gram447_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x9276725121a0a28582a0a28582a0a28582a075a1a25191a851a8918484a1a0818031 box17503_9_gram447_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x9276725121a0a28582a0a28582a0a28582a0 box17503_9_gram447_run8_eq (box17503_9_gram447_run16_eq))

private def box17503_9_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram447_run16 0 0 1 10 (91635955666053) false).map Grid.toRows)
private def box17503_9_gram447_left : Option (Grid 11) := box17503_9_gram447_leftRows.map Grid.ofRows
private theorem box17503_9_gram447_left_eq : splitChild? row17503Orientation.signs box17503_9_gram447_run16 0 0 1 10 (91635955666053) false = box17503_9_gram447_left := by decide +kernel

private def box17503_9_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram447_run16 0 0 1 10 (91635955666053) true).map Grid.toRows)
private def box17503_9_gram447_right : Option (Grid 11) := box17503_9_gram447_rightRows.map Grid.ofRows
private theorem box17503_9_gram447_right_eq : splitChild? row17503Orientation.signs box17503_9_gram447_run16 0 0 1 10 (91635955666053) true = box17503_9_gram447_right := by decide +kernel

private def box17503_9_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram447_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a941))).map Grid.toRows)
private def box17503_9_gram448_run0 : Option (Grid 11) := box17503_9_gram448_run0Rows.map Grid.ofRows
private theorem box17503_9_gram448_run0_eq : (box17503_9_gram447_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a941)) = box17503_9_gram448_run0 := by decide +kernel

private theorem box17503_9_gram448_run : box17503_9_gram447_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a941) = box17503_9_gram448_run0 :=
  box17503_9_gram448_run0_eq

def box17503_9_gram448 : Tree 11 := .close 8 0x21a7219772969276976297a192a1a941
private theorem box17503_9_gram448_checked : box17503_9_gram448.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram447_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram448_run (by decide +kernel)

private def box17503_9_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram447_right.bind (run row17503Orientation.signs 8 0x21a72197729692769184976297a184a192a1a941))).map Grid.toRows)
private def box17503_9_gram449_run0 : Option (Grid 11) := box17503_9_gram449_run0Rows.map Grid.ofRows
private theorem box17503_9_gram449_run0_eq : (box17503_9_gram447_right.bind (run row17503Orientation.signs 8 0x21a72197729692769184976297a184a192a1a941)) = box17503_9_gram449_run0 := by decide +kernel

private def box17503_9_gram449_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram449_run0.bind (run row17503Orientation.signs 2 0x21a72197))).map Grid.toRows)
private def box17503_9_gram449_run8 : Option (Grid 11) := box17503_9_gram449_run8Rows.map Grid.ofRows
private theorem box17503_9_gram449_run8_eq : (box17503_9_gram449_run0.bind (run row17503Orientation.signs 2 0x21a72197)) = box17503_9_gram449_run8 := by decide +kernel

private theorem box17503_9_gram449_run : box17503_9_gram447_right.bind (run row17503Orientation.signs 10 0x21a72197729692769184976297a184a192a1a941) = box17503_9_gram449_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x21a72197729692769184976297a184a192a1a941 box17503_9_gram449_run0_eq (box17503_9_gram449_run8_eq)

def box17503_9_gram449 : Tree 11 := .close 10 0x21a72197729692769184976297a184a192a1a941
private theorem box17503_9_gram449_checked : box17503_9_gram449.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram447_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram449_run (by decide +kernel)

def box17503_9_gram447 : Tree 11 := .split 17 0x9276725121a0a28582a0a28582a0a28582a075a1a25191a851a8918484a1a0818031 1 10 (91635955666053) box17503_9_gram448 box17503_9_gram449
private theorem box17503_9_gram447_checked : box17503_9_gram447.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram445_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram447_run box17503_9_gram447_left_eq box17503_9_gram447_right_eq box17503_9_gram448_checked box17503_9_gram449_checked

def box17503_9_gram445 : Tree 11 := .split 9 0x74a1745187a575a154a1a25151a8a083a381 1 8 (186321595754437) box17503_9_gram446 box17503_9_gram447
private theorem box17503_9_gram445_checked : box17503_9_gram445.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram439_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram445_run box17503_9_gram445_left_eq box17503_9_gram445_right_eq box17503_9_gram446_checked box17503_9_gram447_checked

def box17503_9_gram439 : Tree 11 := .split 1 0x51a4 8 10 (-85348871611687) box17503_9_gram440 box17503_9_gram445
private theorem box17503_9_gram439_checked : box17503_9_gram439.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram431_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram439_run box17503_9_gram439_left_eq box17503_9_gram439_right_eq box17503_9_gram440_checked box17503_9_gram445_checked

def box17503_9_gram431 : Tree 11 := .split 1 0x8431 1 10 (85348871611685) box17503_9_gram432 box17503_9_gram439
private theorem box17503_9_gram431_checked : box17503_9_gram431.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram425_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram431_run box17503_9_gram431_left_eq box17503_9_gram431_right_eq box17503_9_gram432_checked box17503_9_gram439_checked

def box17503_9_gram425 : Tree 11 := .split 0 0x0 1 8 (174126806918569) box17503_9_gram426 box17503_9_gram431
private theorem box17503_9_gram425_checked : box17503_9_gram425.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram424_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram425_run box17503_9_gram425_left_eq box17503_9_gram425_right_eq box17503_9_gram426_checked box17503_9_gram431_checked

private theorem box17503_9_gram450_run : box17503_9_gram424_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram424_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram424_right

private def box17503_9_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram424_right 0 0 1 8 (174126806918569) false).map Grid.toRows)
private def box17503_9_gram450_left : Option (Grid 11) := box17503_9_gram450_leftRows.map Grid.ofRows
private theorem box17503_9_gram450_left_eq : splitChild? row17503Orientation.signs box17503_9_gram424_right 0 0 1 8 (174126806918569) false = box17503_9_gram450_left := by decide +kernel

private def box17503_9_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram424_right 0 0 1 8 (174126806918569) true).map Grid.toRows)
private def box17503_9_gram450_right : Option (Grid 11) := box17503_9_gram450_rightRows.map Grid.ofRows
private theorem box17503_9_gram450_right_eq : splitChild? row17503Orientation.signs box17503_9_gram424_right 0 0 1 8 (174126806918569) true = box17503_9_gram450_right := by decide +kernel

private def box17503_9_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram450_left.bind (run row17503Orientation.signs 8 0x7192976292a1a251a92121a021a951879276a28572859184a97475a174a1978184a082a075a871a85187a087a28591849183708387a140a19381745184a082a075a871a8a08787a575a154a1a25151a870a891835183a0814081403153a887a3a08384a1a381938143818031))).map Grid.toRows)
private def box17503_9_gram451_run0 : Option (Grid 11) := box17503_9_gram451_run0Rows.map Grid.ofRows
private theorem box17503_9_gram451_run0_eq : (box17503_9_gram450_left.bind (run row17503Orientation.signs 8 0x7192976292a1a251a92121a021a951879276a28572859184a97475a174a1978184a082a075a871a85187a087a28591849183708387a140a19381745184a082a075a871a8a08787a575a154a1a25151a870a891835183a0814081403153a887a3a08384a1a381938143818031)) = box17503_9_gram451_run0 := by decide +kernel

private def box17503_9_gram451_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram451_run0.bind (run row17503Orientation.signs 8 0x7192976292a1a251a92121a021a951879276a28572859184a97475a174a1978184a082a075a871a85187a087a28591849183708387a140a19381745184a082a075a871a8a08787a575a154a1a25151a870a891835183a08140814031))).map Grid.toRows)
private def box17503_9_gram451_run8 : Option (Grid 11) := box17503_9_gram451_run8Rows.map Grid.ofRows
private theorem box17503_9_gram451_run8_eq : (box17503_9_gram451_run0.bind (run row17503Orientation.signs 8 0x7192976292a1a251a92121a021a951879276a28572859184a97475a174a1978184a082a075a871a85187a087a28591849183708387a140a19381745184a082a075a871a8a08787a575a154a1a25151a870a891835183a08140814031)) = box17503_9_gram451_run8 := by decide +kernel

private def box17503_9_gram451_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram451_run8.bind (run row17503Orientation.signs 8 0x7192976292a1a251a92121a021a951879276a28572859184a97475a174a1978184a082a075a871a85187a087a28591849183708387a140a19381745184a082a075a871a8a08787a575a154a1))).map Grid.toRows)
private def box17503_9_gram451_run16 : Option (Grid 11) := box17503_9_gram451_run16Rows.map Grid.ofRows
private theorem box17503_9_gram451_run16_eq : (box17503_9_gram451_run8.bind (run row17503Orientation.signs 8 0x7192976292a1a251a92121a021a951879276a28572859184a97475a174a1978184a082a075a871a85187a087a28591849183708387a140a19381745184a082a075a871a8a08787a575a154a1)) = box17503_9_gram451_run16 := by decide +kernel

private def box17503_9_gram451_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram451_run16.bind (run row17503Orientation.signs 8 0x7192976292a1a251a92121a021a951879276a28572859184a97475a174a1978184a082a075a871a85187a087a28591849183708387a140a193817451))).map Grid.toRows)
private def box17503_9_gram451_run24 : Option (Grid 11) := box17503_9_gram451_run24Rows.map Grid.ofRows
private theorem box17503_9_gram451_run24_eq : (box17503_9_gram451_run16.bind (run row17503Orientation.signs 8 0x7192976292a1a251a92121a021a951879276a28572859184a97475a174a1978184a082a075a871a85187a087a28591849183708387a140a193817451)) = box17503_9_gram451_run24 := by decide +kernel

private def box17503_9_gram451_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram451_run24.bind (run row17503Orientation.signs 8 0x7192976292a1a251a92121a021a951879276a28572859184a97475a174a1978184a082a075a871a85187a087))).map Grid.toRows)
private def box17503_9_gram451_run32 : Option (Grid 11) := box17503_9_gram451_run32Rows.map Grid.ofRows
private theorem box17503_9_gram451_run32_eq : (box17503_9_gram451_run24.bind (run row17503Orientation.signs 8 0x7192976292a1a251a92121a021a951879276a28572859184a97475a174a1978184a082a075a871a85187a087)) = box17503_9_gram451_run32 := by decide +kernel

private def box17503_9_gram451_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram451_run32.bind (run row17503Orientation.signs 8 0x7192976292a1a251a92121a021a951879276a28572859184a97475a1))).map Grid.toRows)
private def box17503_9_gram451_run40 : Option (Grid 11) := box17503_9_gram451_run40Rows.map Grid.ofRows
private theorem box17503_9_gram451_run40_eq : (box17503_9_gram451_run32.bind (run row17503Orientation.signs 8 0x7192976292a1a251a92121a021a951879276a28572859184a97475a1)) = box17503_9_gram451_run40 := by decide +kernel

private def box17503_9_gram451_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram451_run40.bind (run row17503Orientation.signs 6 0x7192976292a1a251a92121a0))).map Grid.toRows)
private def box17503_9_gram451_run48 : Option (Grid 11) := box17503_9_gram451_run48Rows.map Grid.ofRows
private theorem box17503_9_gram451_run48_eq : (box17503_9_gram451_run40.bind (run row17503Orientation.signs 6 0x7192976292a1a251a92121a0)) = box17503_9_gram451_run48 := by decide +kernel

private theorem box17503_9_gram451_run : box17503_9_gram450_left.bind (run row17503Orientation.signs 54 0x7192976292a1a251a92121a021a951879276a28572859184a97475a174a1978184a082a075a871a85187a087a28591849183708387a140a19381745184a082a075a871a8a08787a575a154a1a25151a870a891835183a0814081403153a887a3a08384a1a381938143818031) = box17503_9_gram451_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x7192976292a1a251a92121a021a951879276a28572859184a97475a174a1978184a082a075a871a85187a087a28591849183708387a140a19381745184a082a075a871a8a08787a575a154a1a25151a870a891835183a0814081403153a887a3a08384a1a381938143818031 box17503_9_gram451_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x7192976292a1a251a92121a021a951879276a28572859184a97475a174a1978184a082a075a871a85187a087a28591849183708387a140a19381745184a082a075a871a8a08787a575a154a1a25151a870a891835183a08140814031 box17503_9_gram451_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x7192976292a1a251a92121a021a951879276a28572859184a97475a174a1978184a082a075a871a85187a087a28591849183708387a140a19381745184a082a075a871a8a08787a575a154a1 box17503_9_gram451_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x7192976292a1a251a92121a021a951879276a28572859184a97475a174a1978184a082a075a871a85187a087a28591849183708387a140a193817451 box17503_9_gram451_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x7192976292a1a251a92121a021a951879276a28572859184a97475a174a1978184a082a075a871a85187a087 box17503_9_gram451_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x7192976292a1a251a92121a021a951879276a28572859184a97475a1 box17503_9_gram451_run40_eq (box17503_9_gram451_run48_eq))))))

def box17503_9_gram451 : Tree 11 := .close 54 0x7192976292a1a251a92121a021a951879276a28572859184a97475a174a1978184a082a075a871a85187a087a28591849183708387a140a19381745184a082a075a871a8a08787a575a154a1a25151a870a891835183a0814081403153a887a3a08384a1a381938143818031
private theorem box17503_9_gram451_checked : box17503_9_gram451.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram450_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram451_run (by decide +kernel)

private def box17503_9_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram450_right.bind (run row17503Orientation.signs 2 0x84318031))).map Grid.toRows)
private def box17503_9_gram452_run0 : Option (Grid 11) := box17503_9_gram452_run0Rows.map Grid.ofRows
private theorem box17503_9_gram452_run0_eq : (box17503_9_gram450_right.bind (run row17503Orientation.signs 2 0x84318031)) = box17503_9_gram452_run0 := by decide +kernel

private theorem box17503_9_gram452_run : box17503_9_gram450_right.bind (run row17503Orientation.signs 2 0x84318031) = box17503_9_gram452_run0 :=
  box17503_9_gram452_run0_eq

private def box17503_9_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram452_run0 0 0 1 10 (85348871611685) false).map Grid.toRows)
private def box17503_9_gram452_left : Option (Grid 11) := box17503_9_gram452_leftRows.map Grid.ofRows
private theorem box17503_9_gram452_left_eq : splitChild? row17503Orientation.signs box17503_9_gram452_run0 0 0 1 10 (85348871611685) false = box17503_9_gram452_left := by decide +kernel

private def box17503_9_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram452_run0 0 0 1 10 (85348871611685) true).map Grid.toRows)
private def box17503_9_gram452_right : Option (Grid 11) := box17503_9_gram452_rightRows.map Grid.ofRows
private theorem box17503_9_gram452_right_eq : splitChild? row17503Orientation.signs box17503_9_gram452_run0 0 0 1 10 (85348871611685) true = box17503_9_gram452_right := by decide +kernel

private def box17503_9_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram452_left.bind (run row17503Orientation.signs 8 0x9183938175a154a175a851a8918487a39183a08384a1a381))).map Grid.toRows)
private def box17503_9_gram453_run0 : Option (Grid 11) := box17503_9_gram453_run0Rows.map Grid.ofRows
private theorem box17503_9_gram453_run0_eq : (box17503_9_gram452_left.bind (run row17503Orientation.signs 8 0x9183938175a154a175a851a8918487a39183a08384a1a381)) = box17503_9_gram453_run0 := by decide +kernel

private def box17503_9_gram453_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram453_run0.bind (run row17503Orientation.signs 4 0x9183938175a154a1))).map Grid.toRows)
private def box17503_9_gram453_run8 : Option (Grid 11) := box17503_9_gram453_run8Rows.map Grid.ofRows
private theorem box17503_9_gram453_run8_eq : (box17503_9_gram453_run0.bind (run row17503Orientation.signs 4 0x9183938175a154a1)) = box17503_9_gram453_run8 := by decide +kernel

private theorem box17503_9_gram453_run : box17503_9_gram452_left.bind (run row17503Orientation.signs 12 0x9183938175a154a175a851a8918487a39183a08384a1a381) = box17503_9_gram453_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x9183938175a154a175a851a8918487a39183a08384a1a381 box17503_9_gram453_run0_eq (box17503_9_gram453_run8_eq)

private def box17503_9_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram453_run8 0 0 8 10 (-60200535394216) false).map Grid.toRows)
private def box17503_9_gram453_left : Option (Grid 11) := box17503_9_gram453_leftRows.map Grid.ofRows
private theorem box17503_9_gram453_left_eq : splitChild? row17503Orientation.signs box17503_9_gram453_run8 0 0 8 10 (-60200535394216) false = box17503_9_gram453_left := by decide +kernel

private def box17503_9_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram453_run8 0 0 8 10 (-60200535394216) true).map Grid.toRows)
private def box17503_9_gram453_right : Option (Grid 11) := box17503_9_gram453_rightRows.map Grid.ofRows
private theorem box17503_9_gram453_right_eq : splitChild? row17503Orientation.signs box17503_9_gram453_run8 0 0 8 10 (-60200535394216) true = box17503_9_gram453_right := by decide +kernel

private def box17503_9_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram453_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a09183a25121a0a08797a4938487a175a174a143817451a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_9_gram454_run0 : Option (Grid 11) := box17503_9_gram454_run0Rows.map Grid.ofRows
private theorem box17503_9_gram454_run0_eq : (box17503_9_gram453_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a09183a25121a0a08797a4938487a175a174a143817451a25151a8918487a384a1a381a081)) = box17503_9_gram454_run0 := by decide +kernel

private def box17503_9_gram454_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram454_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a09183a25121a0a08797a4938487a175a174a14381))).map Grid.toRows)
private def box17503_9_gram454_run8 : Option (Grid 11) := box17503_9_gram454_run8Rows.map Grid.ofRows
private theorem box17503_9_gram454_run8_eq : (box17503_9_gram454_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a09183a25121a0a08797a4938487a175a174a14381)) = box17503_9_gram454_run8 := by decide +kernel

private def box17503_9_gram454_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram454_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a09183a251))).map Grid.toRows)
private def box17503_9_gram454_run16 : Option (Grid 11) := box17503_9_gram454_run16Rows.map Grid.ofRows
private theorem box17503_9_gram454_run16_eq : (box17503_9_gram454_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a09183a251)) = box17503_9_gram454_run16 := by decide +kernel

private theorem box17503_9_gram454_run : box17503_9_gram453_left.bind (run row17503Orientation.signs 24 0xa28582a0a28582a0a28582a09183a25121a0a08797a4938487a175a174a143817451a25151a8918487a384a1a381a081) = box17503_9_gram454_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa28582a0a28582a0a28582a09183a25121a0a08797a4938487a175a174a143817451a25151a8918487a384a1a381a081 box17503_9_gram454_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa28582a0a28582a0a28582a09183a25121a0a08797a4938487a175a174a14381 box17503_9_gram454_run8_eq (box17503_9_gram454_run16_eq))

private def box17503_9_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram454_run16 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram454_left : Option (Grid 11) := box17503_9_gram454_leftRows.map Grid.ofRows
private theorem box17503_9_gram454_left_eq : splitChild? row17503Orientation.signs box17503_9_gram454_run16 0 0 1 8 (186321595754437) false = box17503_9_gram454_left := by decide +kernel

private def box17503_9_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram454_run16 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram454_right : Option (Grid 11) := box17503_9_gram454_rightRows.map Grid.ofRows
private theorem box17503_9_gram454_right_eq : splitChild? row17503Orientation.signs box17503_9_gram454_run16 0 0 1 8 (186321595754437) true = box17503_9_gram454_right := by decide +kernel

private def box17503_9_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram454_left.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a28572859184a97487a184a19781803182a0))).map Grid.toRows)
private def box17503_9_gram455_run0 : Option (Grid 11) := box17503_9_gram455_run0Rows.map Grid.ofRows
private theorem box17503_9_gram455_run0_eq : (box17503_9_gram454_left.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a28572859184a97487a184a19781803182a0)) = box17503_9_gram455_run0 := by decide +kernel

private def box17503_9_gram455_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram455_run0.bind (run row17503Orientation.signs 5 0xa21021a9a0879276a285))).map Grid.toRows)
private def box17503_9_gram455_run8 : Option (Grid 11) := box17503_9_gram455_run8Rows.map Grid.ofRows
private theorem box17503_9_gram455_run8_eq : (box17503_9_gram455_run0.bind (run row17503Orientation.signs 5 0xa21021a9a0879276a285)) = box17503_9_gram455_run8 := by decide +kernel

private theorem box17503_9_gram455_run : box17503_9_gram454_left.bind (run row17503Orientation.signs 13 0xa21021a9a0879276a28572859184a97487a184a19781803182a0) = box17503_9_gram455_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa21021a9a0879276a28572859184a97487a184a19781803182a0 box17503_9_gram455_run0_eq (box17503_9_gram455_run8_eq)

def box17503_9_gram455 : Tree 11 := .close 13 0xa21021a9a0879276a28572859184a97487a184a19781803182a0
private theorem box17503_9_gram455_checked : box17503_9_gram455.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram454_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram455_run (by decide +kernel)

private def box17503_9_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram454_right.bind (run row17503Orientation.signs 8 0xa19491a2a941a92121a09276a2859184918384a19381a0817251803182a021a0))).map Grid.toRows)
private def box17503_9_gram456_run0 : Option (Grid 11) := box17503_9_gram456_run0Rows.map Grid.ofRows
private theorem box17503_9_gram456_run0_eq : (box17503_9_gram454_right.bind (run row17503Orientation.signs 8 0xa19491a2a941a92121a09276a2859184918384a19381a0817251803182a021a0)) = box17503_9_gram456_run0 := by decide +kernel

private def box17503_9_gram456_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram456_run0.bind (run row17503Orientation.signs 8 0xa19491a2a941a92121a09276a2859184))).map Grid.toRows)
private def box17503_9_gram456_run8 : Option (Grid 11) := box17503_9_gram456_run8Rows.map Grid.ofRows
private theorem box17503_9_gram456_run8_eq : (box17503_9_gram456_run0.bind (run row17503Orientation.signs 8 0xa19491a2a941a92121a09276a2859184)) = box17503_9_gram456_run8 := by decide +kernel

private theorem box17503_9_gram456_run : box17503_9_gram454_right.bind (run row17503Orientation.signs 16 0xa19491a2a941a92121a09276a2859184918384a19381a0817251803182a021a0) = box17503_9_gram456_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa19491a2a941a92121a09276a2859184918384a19381a0817251803182a021a0 box17503_9_gram456_run0_eq (box17503_9_gram456_run8_eq)

def box17503_9_gram456 : Tree 11 := .close 16 0xa19491a2a941a92121a09276a2859184918384a19381a0817251803182a021a0
private theorem box17503_9_gram456_checked : box17503_9_gram456.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram454_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram456_run (by decide +kernel)

def box17503_9_gram454 : Tree 11 := .split 24 0xa28582a0a28582a0a28582a09183a25121a0a08797a4938487a175a174a143817451a25151a8918487a384a1a381a081 1 8 (186321595754437) box17503_9_gram455 box17503_9_gram456
private theorem box17503_9_gram454_checked : box17503_9_gram454.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram453_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram454_run box17503_9_gram454_left_eq box17503_9_gram454_right_eq box17503_9_gram455_checked box17503_9_gram456_checked

private def box17503_9_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram453_right.bind (run row17503Orientation.signs 8 0x9276728597a4976292a1a2517251a92182a021a09276a28572859184a97474a1978182a071a884a7a0879183708387a175a174a193817451a25151a8918487a3918384a19381a081))).map Grid.toRows)
private def box17503_9_gram457_run0 : Option (Grid 11) := box17503_9_gram457_run0Rows.map Grid.ofRows
private theorem box17503_9_gram457_run0_eq : (box17503_9_gram453_right.bind (run row17503Orientation.signs 8 0x9276728597a4976292a1a2517251a92182a021a09276a28572859184a97474a1978182a071a884a7a0879183708387a175a174a193817451a25151a8918487a3918384a19381a081)) = box17503_9_gram457_run0 := by decide +kernel

private def box17503_9_gram457_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram457_run0.bind (run row17503Orientation.signs 8 0x9276728597a4976292a1a2517251a92182a021a09276a28572859184a97474a1978182a071a884a7a0879183708387a175a174a193817451))).map Grid.toRows)
private def box17503_9_gram457_run8 : Option (Grid 11) := box17503_9_gram457_run8Rows.map Grid.ofRows
private theorem box17503_9_gram457_run8_eq : (box17503_9_gram457_run0.bind (run row17503Orientation.signs 8 0x9276728597a4976292a1a2517251a92182a021a09276a28572859184a97474a1978182a071a884a7a0879183708387a175a174a193817451)) = box17503_9_gram457_run8 := by decide +kernel

private def box17503_9_gram457_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram457_run8.bind (run row17503Orientation.signs 8 0x9276728597a4976292a1a2517251a92182a021a09276a28572859184a97474a1978182a071a884a7))).map Grid.toRows)
private def box17503_9_gram457_run16 : Option (Grid 11) := box17503_9_gram457_run16Rows.map Grid.ofRows
private theorem box17503_9_gram457_run16_eq : (box17503_9_gram457_run8.bind (run row17503Orientation.signs 8 0x9276728597a4976292a1a2517251a92182a021a09276a28572859184a97474a1978182a071a884a7)) = box17503_9_gram457_run16 := by decide +kernel

private def box17503_9_gram457_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram457_run16.bind (run row17503Orientation.signs 8 0x9276728597a4976292a1a2517251a92182a021a09276a285))).map Grid.toRows)
private def box17503_9_gram457_run24 : Option (Grid 11) := box17503_9_gram457_run24Rows.map Grid.ofRows
private theorem box17503_9_gram457_run24_eq : (box17503_9_gram457_run16.bind (run row17503Orientation.signs 8 0x9276728597a4976292a1a2517251a92182a021a09276a285)) = box17503_9_gram457_run24 := by decide +kernel

private def box17503_9_gram457_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram457_run24.bind (run row17503Orientation.signs 4 0x9276728597a49762))).map Grid.toRows)
private def box17503_9_gram457_run32 : Option (Grid 11) := box17503_9_gram457_run32Rows.map Grid.ofRows
private theorem box17503_9_gram457_run32_eq : (box17503_9_gram457_run24.bind (run row17503Orientation.signs 4 0x9276728597a49762)) = box17503_9_gram457_run32 := by decide +kernel

private theorem box17503_9_gram457_run : box17503_9_gram453_right.bind (run row17503Orientation.signs 36 0x9276728597a4976292a1a2517251a92182a021a09276a28572859184a97474a1978182a071a884a7a0879183708387a175a174a193817451a25151a8918487a3918384a19381a081) = box17503_9_gram457_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x9276728597a4976292a1a2517251a92182a021a09276a28572859184a97474a1978182a071a884a7a0879183708387a175a174a193817451a25151a8918487a3918384a19381a081 box17503_9_gram457_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x9276728597a4976292a1a2517251a92182a021a09276a28572859184a97474a1978182a071a884a7a0879183708387a175a174a193817451 box17503_9_gram457_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x9276728597a4976292a1a2517251a92182a021a09276a28572859184a97474a1978182a071a884a7 box17503_9_gram457_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x9276728597a4976292a1a2517251a92182a021a09276a285 box17503_9_gram457_run24_eq (box17503_9_gram457_run32_eq))))

def box17503_9_gram457 : Tree 11 := .close 36 0x9276728597a4976292a1a2517251a92182a021a09276a28572859184a97474a1978182a071a884a7a0879183708387a175a174a193817451a25151a8918487a3918384a19381a081
private theorem box17503_9_gram457_checked : box17503_9_gram457.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram453_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram457_run (by decide +kernel)

def box17503_9_gram453 : Tree 11 := .split 12 0x9183938175a154a175a851a8918487a39183a08384a1a381 8 10 (-60200535394216) box17503_9_gram454 box17503_9_gram457
private theorem box17503_9_gram453_checked : box17503_9_gram453.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram452_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram453_run box17503_9_gram453_left_eq box17503_9_gram453_right_eq box17503_9_gram454_checked box17503_9_gram457_checked

private def box17503_9_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram452_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_9_gram458_run0 : Option (Grid 11) := box17503_9_gram458_run0Rows.map Grid.ofRows
private theorem box17503_9_gram458_run0_eq : (box17503_9_gram452_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_9_gram458_run0 := by decide +kernel

private theorem box17503_9_gram458_run : box17503_9_gram452_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_9_gram458_run0 :=
  box17503_9_gram458_run0_eq

private def box17503_9_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram458_run0 0 0 8 10 (-60200535394216) false).map Grid.toRows)
private def box17503_9_gram458_left : Option (Grid 11) := box17503_9_gram458_leftRows.map Grid.ofRows
private theorem box17503_9_gram458_left_eq : splitChild? row17503Orientation.signs box17503_9_gram458_run0 0 0 8 10 (-60200535394216) false = box17503_9_gram458_left := by decide +kernel

private def box17503_9_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram458_run0 0 0 8 10 (-60200535394216) true).map Grid.toRows)
private def box17503_9_gram458_right : Option (Grid 11) := box17503_9_gram458_rightRows.map Grid.ofRows
private theorem box17503_9_gram458_right_eq : splitChild? row17503Orientation.signs box17503_9_gram458_run0 0 0 8 10 (-60200535394216) true = box17503_9_gram458_right := by decide +kernel

private def box17503_9_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram458_left.bind (run row17503Orientation.signs 8 0xa0879183708387a174a1745187a575a154a1a25151a8))).map Grid.toRows)
private def box17503_9_gram459_run0 : Option (Grid 11) := box17503_9_gram459_run0Rows.map Grid.ofRows
private theorem box17503_9_gram459_run0_eq : (box17503_9_gram458_left.bind (run row17503Orientation.signs 8 0xa0879183708387a174a1745187a575a154a1a25151a8)) = box17503_9_gram459_run0 := by decide +kernel

private def box17503_9_gram459_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram459_run0.bind (run row17503Orientation.signs 3 0xa08791837083))).map Grid.toRows)
private def box17503_9_gram459_run8 : Option (Grid 11) := box17503_9_gram459_run8Rows.map Grid.ofRows
private theorem box17503_9_gram459_run8_eq : (box17503_9_gram459_run0.bind (run row17503Orientation.signs 3 0xa08791837083)) = box17503_9_gram459_run8 := by decide +kernel

private theorem box17503_9_gram459_run : box17503_9_gram458_left.bind (run row17503Orientation.signs 11 0xa0879183708387a174a1745187a575a154a1a25151a8) = box17503_9_gram459_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa0879183708387a174a1745187a575a154a1a25151a8 box17503_9_gram459_run0_eq (box17503_9_gram459_run8_eq)

private def box17503_9_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram459_run8 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram459_left : Option (Grid 11) := box17503_9_gram459_leftRows.map Grid.ofRows
private theorem box17503_9_gram459_left_eq : splitChild? row17503Orientation.signs box17503_9_gram459_run8 0 0 1 8 (186321595754437) false = box17503_9_gram459_left := by decide +kernel

private def box17503_9_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram459_run8 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram459_right : Option (Grid 11) := box17503_9_gram459_rightRows.map Grid.ofRows
private theorem box17503_9_gram459_right_eq : splitChild? row17503Orientation.signs box17503_9_gram459_run8 0 0 1 8 (186321595754437) true = box17503_9_gram459_right := by decide +kernel

private def box17503_9_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram459_left.bind (run row17503Orientation.signs 8 0x512021a99276a285a97497a1a9819781725182a0215051a850a8a0879184918387a184a19381a0818031))).map Grid.toRows)
private def box17503_9_gram460_run0 : Option (Grid 11) := box17503_9_gram460_run0Rows.map Grid.ofRows
private theorem box17503_9_gram460_run0_eq : (box17503_9_gram459_left.bind (run row17503Orientation.signs 8 0x512021a99276a285a97497a1a9819781725182a0215051a850a8a0879184918387a184a19381a0818031)) = box17503_9_gram460_run0 := by decide +kernel

private def box17503_9_gram460_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram460_run0.bind (run row17503Orientation.signs 8 0x512021a99276a285a97497a1a9819781725182a0215051a850a8))).map Grid.toRows)
private def box17503_9_gram460_run8 : Option (Grid 11) := box17503_9_gram460_run8Rows.map Grid.ofRows
private theorem box17503_9_gram460_run8_eq : (box17503_9_gram460_run0.bind (run row17503Orientation.signs 8 0x512021a99276a285a97497a1a9819781725182a0215051a850a8)) = box17503_9_gram460_run8 := by decide +kernel

private def box17503_9_gram460_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram460_run8.bind (run row17503Orientation.signs 5 0x512021a99276a285a974))).map Grid.toRows)
private def box17503_9_gram460_run16 : Option (Grid 11) := box17503_9_gram460_run16Rows.map Grid.ofRows
private theorem box17503_9_gram460_run16_eq : (box17503_9_gram460_run8.bind (run row17503Orientation.signs 5 0x512021a99276a285a974)) = box17503_9_gram460_run16 := by decide +kernel

private theorem box17503_9_gram460_run : box17503_9_gram459_left.bind (run row17503Orientation.signs 21 0x512021a99276a285a97497a1a9819781725182a0215051a850a8a0879184918387a184a19381a0818031) = box17503_9_gram460_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x512021a99276a285a97497a1a9819781725182a0215051a850a8a0879184918387a184a19381a0818031 box17503_9_gram460_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x512021a99276a285a97497a1a9819781725182a0215051a850a8 box17503_9_gram460_run8_eq (box17503_9_gram460_run16_eq))

def box17503_9_gram460 : Tree 11 := .close 21 0x512021a99276a285a97497a1a9819781725182a0215051a850a8a0879184918387a184a19381a0818031
private theorem box17503_9_gram460_checked : box17503_9_gram460.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram459_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram460_run (by decide +kernel)

private def box17503_9_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram459_right.bind (run row17503Orientation.signs 8 0x809490a2905292a140a19571a041a94040989762905292a1a94121a09276a285918395439381725182a021a0a28582a0a2859084918375a154a193814381903182a053a891a851a850a89384918484a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_9_gram461_run0 : Option (Grid 11) := box17503_9_gram461_run0Rows.map Grid.ofRows
private theorem box17503_9_gram461_run0_eq : (box17503_9_gram459_right.bind (run row17503Orientation.signs 8 0x809490a2905292a140a19571a041a94040989762905292a1a94121a09276a285918395439381725182a021a0a28582a0a2859084918375a154a193814381903182a053a891a851a850a89384918484a140a1a3814381a0818031)) = box17503_9_gram461_run0 := by decide +kernel

private def box17503_9_gram461_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram461_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a140a19571a041a94040989762905292a1a94121a09276a285918395439381725182a021a0a28582a0a2859084918375a154a193814381903182a053a891a851a850a8))).map Grid.toRows)
private def box17503_9_gram461_run8 : Option (Grid 11) := box17503_9_gram461_run8Rows.map Grid.ofRows
private theorem box17503_9_gram461_run8_eq : (box17503_9_gram461_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a140a19571a041a94040989762905292a1a94121a09276a285918395439381725182a021a0a28582a0a2859084918375a154a193814381903182a053a891a851a850a8)) = box17503_9_gram461_run8 := by decide +kernel

private def box17503_9_gram461_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram461_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a140a19571a041a94040989762905292a1a94121a09276a285918395439381725182a021a0a28582a0a2859084918375a154a1))).map Grid.toRows)
private def box17503_9_gram461_run16 : Option (Grid 11) := box17503_9_gram461_run16Rows.map Grid.ofRows
private theorem box17503_9_gram461_run16_eq : (box17503_9_gram461_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a140a19571a041a94040989762905292a1a94121a09276a285918395439381725182a021a0a28582a0a2859084918375a154a1)) = box17503_9_gram461_run16 := by decide +kernel

private def box17503_9_gram461_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram461_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a140a19571a041a94040989762905292a1a94121a09276a285918395439381725182a0))).map Grid.toRows)
private def box17503_9_gram461_run24 : Option (Grid 11) := box17503_9_gram461_run24Rows.map Grid.ofRows
private theorem box17503_9_gram461_run24_eq : (box17503_9_gram461_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a140a19571a041a94040989762905292a1a94121a09276a285918395439381725182a0)) = box17503_9_gram461_run24 := by decide +kernel

private def box17503_9_gram461_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram461_run24.bind (run row17503Orientation.signs 8 0x809490a2905292a140a19571a041a94040989762905292a1a941))).map Grid.toRows)
private def box17503_9_gram461_run32 : Option (Grid 11) := box17503_9_gram461_run32Rows.map Grid.ofRows
private theorem box17503_9_gram461_run32_eq : (box17503_9_gram461_run24.bind (run row17503Orientation.signs 8 0x809490a2905292a140a19571a041a94040989762905292a1a941)) = box17503_9_gram461_run32 := by decide +kernel

private def box17503_9_gram461_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram461_run32.bind (run row17503Orientation.signs 5 0x809490a2905292a140a1))).map Grid.toRows)
private def box17503_9_gram461_run40 : Option (Grid 11) := box17503_9_gram461_run40Rows.map Grid.ofRows
private theorem box17503_9_gram461_run40_eq : (box17503_9_gram461_run32.bind (run row17503Orientation.signs 5 0x809490a2905292a140a1)) = box17503_9_gram461_run40 := by decide +kernel

private theorem box17503_9_gram461_run : box17503_9_gram459_right.bind (run row17503Orientation.signs 45 0x809490a2905292a140a19571a041a94040989762905292a1a94121a09276a285918395439381725182a021a0a28582a0a2859084918375a154a193814381903182a053a891a851a850a89384918484a140a1a3814381a0818031) = box17503_9_gram461_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x809490a2905292a140a19571a041a94040989762905292a1a94121a09276a285918395439381725182a021a0a28582a0a2859084918375a154a193814381903182a053a891a851a850a89384918484a140a1a3814381a0818031 box17503_9_gram461_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x809490a2905292a140a19571a041a94040989762905292a1a94121a09276a285918395439381725182a021a0a28582a0a2859084918375a154a193814381903182a053a891a851a850a8 box17503_9_gram461_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x809490a2905292a140a19571a041a94040989762905292a1a94121a09276a285918395439381725182a021a0a28582a0a2859084918375a154a1 box17503_9_gram461_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x809490a2905292a140a19571a041a94040989762905292a1a94121a09276a285918395439381725182a0 box17503_9_gram461_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a2905292a140a19571a041a94040989762905292a1a941 box17503_9_gram461_run32_eq (box17503_9_gram461_run40_eq)))))

def box17503_9_gram461 : Tree 11 := .close 45 0x809490a2905292a140a19571a041a94040989762905292a1a94121a09276a285918395439381725182a021a0a28582a0a2859084918375a154a193814381903182a053a891a851a850a89384918484a140a1a3814381a0818031
private theorem box17503_9_gram461_checked : box17503_9_gram461.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram459_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram461_run (by decide +kernel)

def box17503_9_gram459 : Tree 11 := .split 11 0xa0879183708387a174a1745187a575a154a1a25151a8 1 8 (186321595754437) box17503_9_gram460 box17503_9_gram461
private theorem box17503_9_gram459_checked : box17503_9_gram459.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram458_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram459_run box17503_9_gram459_left_eq box17503_9_gram459_right_eq box17503_9_gram460_checked box17503_9_gram461_checked

private def box17503_9_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram458_right.bind (run row17503Orientation.signs 8 0xa0879183708387a187a575a1a25151a8918484a1a081))).map Grid.toRows)
private def box17503_9_gram462_run0 : Option (Grid 11) := box17503_9_gram462_run0Rows.map Grid.ofRows
private theorem box17503_9_gram462_run0_eq : (box17503_9_gram458_right.bind (run row17503Orientation.signs 8 0xa0879183708387a187a575a1a25151a8918484a1a081)) = box17503_9_gram462_run0 := by decide +kernel

private def box17503_9_gram462_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram462_run0.bind (run row17503Orientation.signs 3 0xa08791837083))).map Grid.toRows)
private def box17503_9_gram462_run8 : Option (Grid 11) := box17503_9_gram462_run8Rows.map Grid.ofRows
private theorem box17503_9_gram462_run8_eq : (box17503_9_gram462_run0.bind (run row17503Orientation.signs 3 0xa08791837083)) = box17503_9_gram462_run8 := by decide +kernel

private theorem box17503_9_gram462_run : box17503_9_gram458_right.bind (run row17503Orientation.signs 11 0xa0879183708387a187a575a1a25151a8918484a1a081) = box17503_9_gram462_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa0879183708387a187a575a1a25151a8918484a1a081 box17503_9_gram462_run0_eq (box17503_9_gram462_run8_eq)

private def box17503_9_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram462_run8 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram462_left : Option (Grid 11) := box17503_9_gram462_leftRows.map Grid.ofRows
private theorem box17503_9_gram462_left_eq : splitChild? row17503Orientation.signs box17503_9_gram462_run8 0 0 1 8 (186321595754437) false = box17503_9_gram462_left := by decide +kernel

private def box17503_9_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram462_run8 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram462_right : Option (Grid 11) := box17503_9_gram462_rightRows.map Grid.ofRows
private theorem box17503_9_gram462_right_eq : splitChild? row17503Orientation.signs box17503_9_gram462_run8 0 0 1 8 (186321595754437) true = box17503_9_gram462_right := by decide +kernel

private def box17503_9_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram462_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a19781a2517251a941215075a871a851a850a8a0879184918387a184a19381a0818031))).map Grid.toRows)
private def box17503_9_gram463_run0 : Option (Grid 11) := box17503_9_gram463_run0Rows.map Grid.ofRows
private theorem box17503_9_gram463_run0_eq : (box17503_9_gram462_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a19781a2517251a941215075a871a851a850a8a0879184918387a184a19381a0818031)) = box17503_9_gram463_run0 := by decide +kernel

private def box17503_9_gram463_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram463_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a19781a2517251a941215075a871a851a850a8))).map Grid.toRows)
private def box17503_9_gram463_run8 : Option (Grid 11) := box17503_9_gram463_run8Rows.map Grid.ofRows
private theorem box17503_9_gram463_run8_eq : (box17503_9_gram463_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a19781a2517251a941215075a871a851a850a8)) = box17503_9_gram463_run8 := by decide +kernel

private def box17503_9_gram463_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram463_run8.bind (run row17503Orientation.signs 7 0x21a7219772969276976292a19781))).map Grid.toRows)
private def box17503_9_gram463_run16 : Option (Grid 11) := box17503_9_gram463_run16Rows.map Grid.ofRows
private theorem box17503_9_gram463_run16_eq : (box17503_9_gram463_run8.bind (run row17503Orientation.signs 7 0x21a7219772969276976292a19781)) = box17503_9_gram463_run16 := by decide +kernel

private theorem box17503_9_gram463_run : box17503_9_gram462_left.bind (run row17503Orientation.signs 23 0x21a7219772969276976292a19781a2517251a941215075a871a851a850a8a0879184918387a184a19381a0818031) = box17503_9_gram463_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x21a7219772969276976292a19781a2517251a941215075a871a851a850a8a0879184918387a184a19381a0818031 box17503_9_gram463_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x21a7219772969276976292a19781a2517251a941215075a871a851a850a8 box17503_9_gram463_run8_eq (box17503_9_gram463_run16_eq))

def box17503_9_gram463 : Tree 11 := .close 23 0x21a7219772969276976292a19781a2517251a941215075a871a851a850a8a0879184918387a184a19381a0818031
private theorem box17503_9_gram463_checked : box17503_9_gram463.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram462_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram463_run (by decide +kernel)

private def box17503_9_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram462_right.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592857285954397a19381a94182a021a0a285918354a19381438182a053a851a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_9_gram464_run0 : Option (Grid 11) := box17503_9_gram464_run0Rows.map Grid.ofRows
private theorem box17503_9_gram464_run0_eq : (box17503_9_gram462_right.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592857285954397a19381a94182a021a0a285918354a19381438182a053a851a89184918384a1a3819381a0818031)) = box17503_9_gram464_run0 := by decide +kernel

private def box17503_9_gram464_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram464_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592857285954397a19381a94182a021a0a285918354a19381438182a053a8))).map Grid.toRows)
private def box17503_9_gram464_run8 : Option (Grid 11) := box17503_9_gram464_run8Rows.map Grid.ofRows
private theorem box17503_9_gram464_run8_eq : (box17503_9_gram464_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592857285954397a19381a94182a021a0a285918354a19381438182a053a8)) = box17503_9_gram464_run8 := by decide +kernel

private def box17503_9_gram464_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram464_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592857285954397a19381a94182a0))).map Grid.toRows)
private def box17503_9_gram464_run16 : Option (Grid 11) := box17503_9_gram464_run16Rows.map Grid.ofRows
private theorem box17503_9_gram464_run16_eq : (box17503_9_gram464_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592857285954397a19381a94182a0)) = box17503_9_gram464_run16 := by decide +kernel

private def box17503_9_gram464_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram464_run16.bind (run row17503Orientation.signs 4 0x21a921a772969276))).map Grid.toRows)
private def box17503_9_gram464_run24 : Option (Grid 11) := box17503_9_gram464_run24Rows.map Grid.ofRows
private theorem box17503_9_gram464_run24_eq : (box17503_9_gram464_run16.bind (run row17503Orientation.signs 4 0x21a921a772969276)) = box17503_9_gram464_run24 := by decide +kernel

private theorem box17503_9_gram464_run : box17503_9_gram462_right.bind (run row17503Orientation.signs 28 0x21a921a772969276a28592857285954397a19381a94182a021a0a285918354a19381438182a053a851a89184918384a1a3819381a0818031) = box17503_9_gram464_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x21a921a772969276a28592857285954397a19381a94182a021a0a285918354a19381438182a053a851a89184918384a1a3819381a0818031 box17503_9_gram464_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x21a921a772969276a28592857285954397a19381a94182a021a0a285918354a19381438182a053a8 box17503_9_gram464_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x21a921a772969276a28592857285954397a19381a94182a0 box17503_9_gram464_run16_eq (box17503_9_gram464_run24_eq)))

def box17503_9_gram464 : Tree 11 := .close 28 0x21a921a772969276a28592857285954397a19381a94182a021a0a285918354a19381438182a053a851a89184918384a1a3819381a0818031
private theorem box17503_9_gram464_checked : box17503_9_gram464.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram462_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram464_run (by decide +kernel)

def box17503_9_gram462 : Tree 11 := .split 11 0xa0879183708387a187a575a1a25151a8918484a1a081 1 8 (186321595754437) box17503_9_gram463 box17503_9_gram464
private theorem box17503_9_gram462_checked : box17503_9_gram462.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram458_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram462_run box17503_9_gram462_left_eq box17503_9_gram462_right_eq box17503_9_gram463_checked box17503_9_gram464_checked

def box17503_9_gram458 : Tree 11 := .split 1 0x51a4 8 10 (-60200535394216) box17503_9_gram459 box17503_9_gram462
private theorem box17503_9_gram458_checked : box17503_9_gram458.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram452_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram458_run box17503_9_gram458_left_eq box17503_9_gram458_right_eq box17503_9_gram459_checked box17503_9_gram462_checked

def box17503_9_gram452 : Tree 11 := .split 2 0x84318031 1 10 (85348871611685) box17503_9_gram453 box17503_9_gram458
private theorem box17503_9_gram452_checked : box17503_9_gram452.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram450_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram452_run box17503_9_gram452_left_eq box17503_9_gram452_right_eq box17503_9_gram453_checked box17503_9_gram458_checked

def box17503_9_gram450 : Tree 11 := .split 0 0x0 1 8 (174126806918569) box17503_9_gram451 box17503_9_gram452
private theorem box17503_9_gram450_checked : box17503_9_gram450.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram424_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram450_run box17503_9_gram450_left_eq box17503_9_gram450_right_eq box17503_9_gram451_checked box17503_9_gram452_checked

def box17503_9_gram424 : Tree 11 := .split 2 0x51a4a371 8 10 (-72774703502951) box17503_9_gram425 box17503_9_gram450
theorem box17503_9_gram424_checked : box17503_9_gram424.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram408_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram424_run box17503_9_gram424_left_eq box17503_9_gram424_right_eq box17503_9_gram425_checked box17503_9_gram450_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
