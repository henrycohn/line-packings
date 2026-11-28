module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

/-! # Gram checks for row 36647 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_10_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram240_right.bind (run row36647Orientation.signs 6 0xa05285a682a642a6a2655062))).map Grid.toRows)
private def box36647_10_gram256_run0 : Option (Grid 11) := box36647_10_gram256_run0Rows.map Grid.ofRows
private theorem box36647_10_gram256_run0_eq : (box36647_10_gram240_right.bind (run row36647Orientation.signs 6 0xa05285a682a642a6a2655062)) = box36647_10_gram256_run0 := by decide +kernel

private theorem box36647_10_gram256_run : box36647_10_gram240_right.bind (run row36647Orientation.signs 6 0xa05285a682a642a6a2655062) = box36647_10_gram256_run0 :=
  box36647_10_gram256_run0_eq

private def box36647_10_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram256_run0 0 0 4 5 (36117040247763) false).map Grid.toRows)
private def box36647_10_gram256_left : Option (Grid 11) := box36647_10_gram256_leftRows.map Grid.ofRows
private theorem box36647_10_gram256_left_eq : splitChild? row36647Orientation.signs box36647_10_gram256_run0 0 0 4 5 (36117040247763) false = box36647_10_gram256_left := by decide +kernel

private def box36647_10_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram256_run0 0 0 4 5 (36117040247763) true).map Grid.toRows)
private def box36647_10_gram256_right : Option (Grid 11) := box36647_10_gram256_rightRows.map Grid.ofRows
private theorem box36647_10_gram256_right_eq : splitChild? row36647Orientation.signs box36647_10_gram256_run0 0 0 4 5 (36117040247763) true = box36647_10_gram256_right := by decide +kernel

private def box36647_10_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram256_left.bind (run row36647Orientation.signs 2 0x91549564))).map Grid.toRows)
private def box36647_10_gram257_run0 : Option (Grid 11) := box36647_10_gram257_run0Rows.map Grid.ofRows
private theorem box36647_10_gram257_run0_eq : (box36647_10_gram256_left.bind (run row36647Orientation.signs 2 0x91549564)) = box36647_10_gram257_run0 := by decide +kernel

private theorem box36647_10_gram257_run : box36647_10_gram256_left.bind (run row36647Orientation.signs 2 0x91549564) = box36647_10_gram257_run0 :=
  box36647_10_gram257_run0_eq

private def box36647_10_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram257_run0 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram257_left : Option (Grid 11) := box36647_10_gram257_leftRows.map Grid.ofRows
private theorem box36647_10_gram257_left_eq : splitChild? row36647Orientation.signs box36647_10_gram257_run0 0 0 4 6 (-186420925855644) false = box36647_10_gram257_left := by decide +kernel

private def box36647_10_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram257_run0 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram257_right : Option (Grid 11) := box36647_10_gram257_rightRows.map Grid.ofRows
private theorem box36647_10_gram257_right_eq : splitChild? row36647Orientation.signs box36647_10_gram257_run0 0 0 4 6 (-186420925855644) true = box36647_10_gram257_right := by decide +kernel

private def box36647_10_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram257_left.bind (run row36647Orientation.signs 6 0x21a661949154869498649564))).map Grid.toRows)
private def box36647_10_gram258_run0 : Option (Grid 11) := box36647_10_gram258_run0Rows.map Grid.ofRows
private theorem box36647_10_gram258_run0_eq : (box36647_10_gram257_left.bind (run row36647Orientation.signs 6 0x21a661949154869498649564)) = box36647_10_gram258_run0 := by decide +kernel

private theorem box36647_10_gram258_run : box36647_10_gram257_left.bind (run row36647Orientation.signs 6 0x21a661949154869498649564) = box36647_10_gram258_run0 :=
  box36647_10_gram258_run0_eq

private def box36647_10_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram258_run0 0 0 5 6 (136319630653016) false).map Grid.toRows)
private def box36647_10_gram258_left : Option (Grid 11) := box36647_10_gram258_leftRows.map Grid.ofRows
private theorem box36647_10_gram258_left_eq : splitChild? row36647Orientation.signs box36647_10_gram258_run0 0 0 5 6 (136319630653016) false = box36647_10_gram258_left := by decide +kernel

private def box36647_10_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram258_run0 0 0 5 6 (136319630653016) true).map Grid.toRows)
private def box36647_10_gram258_right : Option (Grid 11) := box36647_10_gram258_rightRows.map Grid.ofRows
private theorem box36647_10_gram258_right_eq : splitChild? row36647Orientation.signs box36647_10_gram258_run0 0 0 5 6 (136319630653016) true = box36647_10_gram258_right := by decide +kernel

private def box36647_10_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram258_left.bind (run row36647Orientation.signs 8 0x4085406550846052405250424081812085a682a6806550848654605240815061804185a68654815485a6865485a686544051502185a681a6a2654265a165216561546152))).map Grid.toRows)
private def box36647_10_gram259_run0 : Option (Grid 11) := box36647_10_gram259_run0Rows.map Grid.ofRows
private theorem box36647_10_gram259_run0_eq : (box36647_10_gram258_left.bind (run row36647Orientation.signs 8 0x4085406550846052405250424081812085a682a6806550848654605240815061804185a68654815485a6865485a686544051502185a681a6a2654265a165216561546152)) = box36647_10_gram259_run0 := by decide +kernel

private def box36647_10_gram259_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram259_run0.bind (run row36647Orientation.signs 8 0x4085406550846052405250424081812085a682a6806550848654605240815061804185a68654815485a6865485a6865440515021))).map Grid.toRows)
private def box36647_10_gram259_run8 : Option (Grid 11) := box36647_10_gram259_run8Rows.map Grid.ofRows
private theorem box36647_10_gram259_run8_eq : (box36647_10_gram259_run0.bind (run row36647Orientation.signs 8 0x4085406550846052405250424081812085a682a6806550848654605240815061804185a68654815485a6865485a6865440515021)) = box36647_10_gram259_run8 := by decide +kernel

private def box36647_10_gram259_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram259_run8.bind (run row36647Orientation.signs 8 0x4085406550846052405250424081812085a682a6806550848654605240815061804185a6))).map Grid.toRows)
private def box36647_10_gram259_run16 : Option (Grid 11) := box36647_10_gram259_run16Rows.map Grid.ofRows
private theorem box36647_10_gram259_run16_eq : (box36647_10_gram259_run8.bind (run row36647Orientation.signs 8 0x4085406550846052405250424081812085a682a6806550848654605240815061804185a6)) = box36647_10_gram259_run16 := by decide +kernel

private def box36647_10_gram259_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram259_run16.bind (run row36647Orientation.signs 8 0x4085406550846052405250424081812085a682a6))).map Grid.toRows)
private def box36647_10_gram259_run24 : Option (Grid 11) := box36647_10_gram259_run24Rows.map Grid.ofRows
private theorem box36647_10_gram259_run24_eq : (box36647_10_gram259_run16.bind (run row36647Orientation.signs 8 0x4085406550846052405250424081812085a682a6)) = box36647_10_gram259_run24 := by decide +kernel

private def box36647_10_gram259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram259_run24.bind (run row36647Orientation.signs 2 0x40854065))).map Grid.toRows)
private def box36647_10_gram259_run32 : Option (Grid 11) := box36647_10_gram259_run32Rows.map Grid.ofRows
private theorem box36647_10_gram259_run32_eq : (box36647_10_gram259_run24.bind (run row36647Orientation.signs 2 0x40854065)) = box36647_10_gram259_run32 := by decide +kernel

private theorem box36647_10_gram259_run : box36647_10_gram258_left.bind (run row36647Orientation.signs 34 0x4085406550846052405250424081812085a682a6806550848654605240815061804185a68654815485a6865485a686544051502185a681a6a2654265a165216561546152) = box36647_10_gram259_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x4085406550846052405250424081812085a682a6806550848654605240815061804185a68654815485a6865485a686544051502185a681a6a2654265a165216561546152 box36647_10_gram259_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x4085406550846052405250424081812085a682a6806550848654605240815061804185a68654815485a6865485a6865440515021 box36647_10_gram259_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x4085406550846052405250424081812085a682a6806550848654605240815061804185a6 box36647_10_gram259_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x4085406550846052405250424081812085a682a6 box36647_10_gram259_run24_eq (box36647_10_gram259_run32_eq))))

def box36647_10_gram259 : Tree 11 := .close 34 0x4085406550846052405250424081812085a682a6806550848654605240815061804185a68654815485a6865485a686544051502185a681a6a2654265a165216561546152
private theorem box36647_10_gram259_checked : box36647_10_gram259.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram258_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram259_run (by decide +kernel)

private def box36647_10_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram258_right.bind (run row36647Orientation.signs 8 0x40a8a498a0654065a0845084605250424081812082a985a6508498548654408140518041812082a985a6985486545061405180418120821082a985a6985486546052a96150614051804185a6a165865481546152605250614051502185a681a6a165216586546154867261526052506182a985a686a46194a964985491542154615285a6a465a265426521659564))).map Grid.toRows)
private def box36647_10_gram260_run0 : Option (Grid 11) := box36647_10_gram260_run0Rows.map Grid.ofRows
private theorem box36647_10_gram260_run0_eq : (box36647_10_gram258_right.bind (run row36647Orientation.signs 8 0x40a8a498a0654065a0845084605250424081812082a985a6508498548654408140518041812082a985a6985486545061405180418120821082a985a6985486546052a96150614051804185a6a165865481546152605250614051502185a681a6a165216586546154867261526052506182a985a686a46194a964985491542154615285a6a465a265426521659564)) = box36647_10_gram260_run0 := by decide +kernel

private def box36647_10_gram260_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram260_run0.bind (run row36647Orientation.signs 8 0x40a8a498a0654065a0845084605250424081812082a985a6508498548654408140518041812082a985a6985486545061405180418120821082a985a6985486546052a96150614051804185a6a165865481546152605250614051502185a681a6a165216586546154867261526052506182a985a686a46194a96498549154))).map Grid.toRows)
private def box36647_10_gram260_run8 : Option (Grid 11) := box36647_10_gram260_run8Rows.map Grid.ofRows
private theorem box36647_10_gram260_run8_eq : (box36647_10_gram260_run0.bind (run row36647Orientation.signs 8 0x40a8a498a0654065a0845084605250424081812082a985a6508498548654408140518041812082a985a6985486545061405180418120821082a985a6985486546052a96150614051804185a6a165865481546152605250614051502185a681a6a165216586546154867261526052506182a985a686a46194a96498549154)) = box36647_10_gram260_run8 := by decide +kernel

private def box36647_10_gram260_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram260_run8.bind (run row36647Orientation.signs 8 0x40a8a498a0654065a0845084605250424081812082a985a6508498548654408140518041812082a985a6985486545061405180418120821082a985a6985486546052a96150614051804185a6a165865481546152605250614051502185a681a6a165216586546154867261526052))).map Grid.toRows)
private def box36647_10_gram260_run16 : Option (Grid 11) := box36647_10_gram260_run16Rows.map Grid.ofRows
private theorem box36647_10_gram260_run16_eq : (box36647_10_gram260_run8.bind (run row36647Orientation.signs 8 0x40a8a498a0654065a0845084605250424081812082a985a6508498548654408140518041812082a985a6985486545061405180418120821082a985a6985486546052a96150614051804185a6a165865481546152605250614051502185a681a6a165216586546154867261526052)) = box36647_10_gram260_run16 := by decide +kernel

private def box36647_10_gram260_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram260_run16.bind (run row36647Orientation.signs 8 0x40a8a498a0654065a0845084605250424081812082a985a6508498548654408140518041812082a985a6985486545061405180418120821082a985a6985486546052a96150614051804185a6a165865481546152605250614051502185a6))).map Grid.toRows)
private def box36647_10_gram260_run24 : Option (Grid 11) := box36647_10_gram260_run24Rows.map Grid.ofRows
private theorem box36647_10_gram260_run24_eq : (box36647_10_gram260_run16.bind (run row36647Orientation.signs 8 0x40a8a498a0654065a0845084605250424081812082a985a6508498548654408140518041812082a985a6985486545061405180418120821082a985a6985486546052a96150614051804185a6a165865481546152605250614051502185a6)) = box36647_10_gram260_run24 := by decide +kernel

private def box36647_10_gram260_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram260_run24.bind (run row36647Orientation.signs 8 0x40a8a498a0654065a0845084605250424081812082a985a6508498548654408140518041812082a985a6985486545061405180418120821082a985a6985486546052a96150614051804185a6a165))).map Grid.toRows)
private def box36647_10_gram260_run32 : Option (Grid 11) := box36647_10_gram260_run32Rows.map Grid.ofRows
private theorem box36647_10_gram260_run32_eq : (box36647_10_gram260_run24.bind (run row36647Orientation.signs 8 0x40a8a498a0654065a0845084605250424081812082a985a6508498548654408140518041812082a985a6985486545061405180418120821082a985a6985486546052a96150614051804185a6a165)) = box36647_10_gram260_run32 := by decide +kernel

private def box36647_10_gram260_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram260_run32.bind (run row36647Orientation.signs 8 0x40a8a498a0654065a0845084605250424081812082a985a6508498548654408140518041812082a985a6985486545061405180418120821082a985a69854))).map Grid.toRows)
private def box36647_10_gram260_run40 : Option (Grid 11) := box36647_10_gram260_run40Rows.map Grid.ofRows
private theorem box36647_10_gram260_run40_eq : (box36647_10_gram260_run32.bind (run row36647Orientation.signs 8 0x40a8a498a0654065a0845084605250424081812082a985a6508498548654408140518041812082a985a6985486545061405180418120821082a985a69854)) = box36647_10_gram260_run40 := by decide +kernel

private def box36647_10_gram260_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram260_run40.bind (run row36647Orientation.signs 8 0x40a8a498a0654065a0845084605250424081812082a985a6508498548654408140518041812082a985a698548654))).map Grid.toRows)
private def box36647_10_gram260_run48 : Option (Grid 11) := box36647_10_gram260_run48Rows.map Grid.ofRows
private theorem box36647_10_gram260_run48_eq : (box36647_10_gram260_run40.bind (run row36647Orientation.signs 8 0x40a8a498a0654065a0845084605250424081812082a985a6508498548654408140518041812082a985a698548654)) = box36647_10_gram260_run48 := by decide +kernel

private def box36647_10_gram260_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram260_run48.bind (run row36647Orientation.signs 8 0x40a8a498a0654065a0845084605250424081812082a985a6508498548654))).map Grid.toRows)
private def box36647_10_gram260_run56 : Option (Grid 11) := box36647_10_gram260_run56Rows.map Grid.ofRows
private theorem box36647_10_gram260_run56_eq : (box36647_10_gram260_run48.bind (run row36647Orientation.signs 8 0x40a8a498a0654065a0845084605250424081812082a985a6508498548654)) = box36647_10_gram260_run56 := by decide +kernel

private def box36647_10_gram260_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram260_run56.bind (run row36647Orientation.signs 7 0x40a8a498a0654065a08450846052))).map Grid.toRows)
private def box36647_10_gram260_run64 : Option (Grid 11) := box36647_10_gram260_run64Rows.map Grid.ofRows
private theorem box36647_10_gram260_run64_eq : (box36647_10_gram260_run56.bind (run row36647Orientation.signs 7 0x40a8a498a0654065a08450846052)) = box36647_10_gram260_run64 := by decide +kernel

private theorem box36647_10_gram260_run : box36647_10_gram258_right.bind (run row36647Orientation.signs 71 0x40a8a498a0654065a0845084605250424081812082a985a6508498548654408140518041812082a985a6985486545061405180418120821082a985a6985486546052a96150614051804185a6a165865481546152605250614051502185a681a6a165216586546154867261526052506182a985a686a46194a964985491542154615285a6a465a265426521659564) = box36647_10_gram260_run64 :=
  run_from_eq row36647Orientation.signs 8 63 0x40a8a498a0654065a0845084605250424081812082a985a6508498548654408140518041812082a985a6985486545061405180418120821082a985a6985486546052a96150614051804185a6a165865481546152605250614051502185a681a6a165216586546154867261526052506182a985a686a46194a964985491542154615285a6a465a265426521659564 box36647_10_gram260_run0_eq (run_from_eq row36647Orientation.signs 8 55 0x40a8a498a0654065a0845084605250424081812082a985a6508498548654408140518041812082a985a6985486545061405180418120821082a985a6985486546052a96150614051804185a6a165865481546152605250614051502185a681a6a165216586546154867261526052506182a985a686a46194a96498549154 box36647_10_gram260_run8_eq (run_from_eq row36647Orientation.signs 8 47 0x40a8a498a0654065a0845084605250424081812082a985a6508498548654408140518041812082a985a6985486545061405180418120821082a985a6985486546052a96150614051804185a6a165865481546152605250614051502185a681a6a165216586546154867261526052 box36647_10_gram260_run16_eq (run_from_eq row36647Orientation.signs 8 39 0x40a8a498a0654065a0845084605250424081812082a985a6508498548654408140518041812082a985a6985486545061405180418120821082a985a6985486546052a96150614051804185a6a165865481546152605250614051502185a6 box36647_10_gram260_run24_eq (run_from_eq row36647Orientation.signs 8 31 0x40a8a498a0654065a0845084605250424081812082a985a6508498548654408140518041812082a985a6985486545061405180418120821082a985a6985486546052a96150614051804185a6a165 box36647_10_gram260_run32_eq (run_from_eq row36647Orientation.signs 8 23 0x40a8a498a0654065a0845084605250424081812082a985a6508498548654408140518041812082a985a6985486545061405180418120821082a985a69854 box36647_10_gram260_run40_eq (run_from_eq row36647Orientation.signs 8 15 0x40a8a498a0654065a0845084605250424081812082a985a6508498548654408140518041812082a985a698548654 box36647_10_gram260_run48_eq (run_from_eq row36647Orientation.signs 8 7 0x40a8a498a0654065a0845084605250424081812082a985a6508498548654 box36647_10_gram260_run56_eq (box36647_10_gram260_run64_eq))))))))

def box36647_10_gram260 : Tree 11 := .close 71 0x40a8a498a0654065a0845084605250424081812082a985a6508498548654408140518041812082a985a6985486545061405180418120821082a985a6985486546052a96150614051804185a6a165865481546152605250614051502185a681a6a165216586546154867261526052506182a985a686a46194a964985491542154615285a6a465a265426521659564
private theorem box36647_10_gram260_checked : box36647_10_gram260.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram258_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram260_run (by decide +kernel)

def box36647_10_gram258 : Tree 11 := .split 6 0x21a661949154869498649564 5 6 (136319630653016) box36647_10_gram259 box36647_10_gram260
private theorem box36647_10_gram258_checked : box36647_10_gram258.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram257_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram258_run box36647_10_gram258_left_eq box36647_10_gram258_right_eq box36647_10_gram259_checked box36647_10_gram260_checked

private def box36647_10_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram257_right.bind (run row36647Orientation.signs 8 0x605250619041804181a6a16561524051502161542154425185a6216586a46194a9649154615221a6a4654265619498649564))).map Grid.toRows)
private def box36647_10_gram261_run0 : Option (Grid 11) := box36647_10_gram261_run0Rows.map Grid.ofRows
private theorem box36647_10_gram261_run0_eq : (box36647_10_gram257_right.bind (run row36647Orientation.signs 8 0x605250619041804181a6a16561524051502161542154425185a6216586a46194a9649154615221a6a4654265619498649564)) = box36647_10_gram261_run0 := by decide +kernel

private def box36647_10_gram261_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram261_run0.bind (run row36647Orientation.signs 8 0x605250619041804181a6a16561524051502161542154425185a6216586a46194a964))).map Grid.toRows)
private def box36647_10_gram261_run8 : Option (Grid 11) := box36647_10_gram261_run8Rows.map Grid.ofRows
private theorem box36647_10_gram261_run8_eq : (box36647_10_gram261_run0.bind (run row36647Orientation.signs 8 0x605250619041804181a6a16561524051502161542154425185a6216586a46194a964)) = box36647_10_gram261_run8 := by decide +kernel

private def box36647_10_gram261_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram261_run8.bind (run row36647Orientation.signs 8 0x605250619041804181a6a165615240515021))).map Grid.toRows)
private def box36647_10_gram261_run16 : Option (Grid 11) := box36647_10_gram261_run16Rows.map Grid.ofRows
private theorem box36647_10_gram261_run16_eq : (box36647_10_gram261_run8.bind (run row36647Orientation.signs 8 0x605250619041804181a6a165615240515021)) = box36647_10_gram261_run16 := by decide +kernel

private def box36647_10_gram261_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram261_run16.bind (run row36647Orientation.signs 1 0x6052))).map Grid.toRows)
private def box36647_10_gram261_run24 : Option (Grid 11) := box36647_10_gram261_run24Rows.map Grid.ofRows
private theorem box36647_10_gram261_run24_eq : (box36647_10_gram261_run16.bind (run row36647Orientation.signs 1 0x6052)) = box36647_10_gram261_run24 := by decide +kernel

private theorem box36647_10_gram261_run : box36647_10_gram257_right.bind (run row36647Orientation.signs 25 0x605250619041804181a6a16561524051502161542154425185a6216586a46194a9649154615221a6a4654265619498649564) = box36647_10_gram261_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x605250619041804181a6a16561524051502161542154425185a6216586a46194a9649154615221a6a4654265619498649564 box36647_10_gram261_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x605250619041804181a6a16561524051502161542154425185a6216586a46194a964 box36647_10_gram261_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x605250619041804181a6a165615240515021 box36647_10_gram261_run16_eq (box36647_10_gram261_run24_eq)))

private def box36647_10_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram261_run24 0 0 5 6 (136319630653016) false).map Grid.toRows)
private def box36647_10_gram261_left : Option (Grid 11) := box36647_10_gram261_leftRows.map Grid.ofRows
private theorem box36647_10_gram261_left_eq : splitChild? row36647Orientation.signs box36647_10_gram261_run24 0 0 5 6 (136319630653016) false = box36647_10_gram261_left := by decide +kernel

private def box36647_10_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram261_run24 0 0 5 6 (136319630653016) true).map Grid.toRows)
private def box36647_10_gram261_right : Option (Grid 11) := box36647_10_gram261_rightRows.map Grid.ofRows
private theorem box36647_10_gram261_right_eq : splitChild? row36647Orientation.signs box36647_10_gram261_run24 0 0 5 6 (136319630653016) true = box36647_10_gram261_right := by decide +kernel

private def box36647_10_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram261_left.bind (run row36647Orientation.signs 8 0xa120a098a08498544072854290a14081a06180418120821082a985a6806598548654925472547083a45260528742a9615061405180415021821082a985a681a67495a465a2654265a165216581949564916486546154615260525061))).map Grid.toRows)
private def box36647_10_gram262_run0 : Option (Grid 11) := box36647_10_gram262_run0Rows.map Grid.ofRows
private theorem box36647_10_gram262_run0_eq : (box36647_10_gram261_left.bind (run row36647Orientation.signs 8 0xa120a098a08498544072854290a14081a06180418120821082a985a6806598548654925472547083a45260528742a9615061405180415021821082a985a681a67495a465a2654265a165216581949564916486546154615260525061)) = box36647_10_gram262_run0 := by decide +kernel

private def box36647_10_gram262_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram262_run0.bind (run row36647Orientation.signs 8 0xa120a098a08498544072854290a14081a06180418120821082a985a6806598548654925472547083a45260528742a9615061405180415021821082a985a681a67495a465a2654265a1652165))).map Grid.toRows)
private def box36647_10_gram262_run8 : Option (Grid 11) := box36647_10_gram262_run8Rows.map Grid.ofRows
private theorem box36647_10_gram262_run8_eq : (box36647_10_gram262_run0.bind (run row36647Orientation.signs 8 0xa120a098a08498544072854290a14081a06180418120821082a985a6806598548654925472547083a45260528742a9615061405180415021821082a985a681a67495a465a2654265a1652165)) = box36647_10_gram262_run8 := by decide +kernel

private def box36647_10_gram262_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram262_run8.bind (run row36647Orientation.signs 8 0xa120a098a08498544072854290a14081a06180418120821082a985a6806598548654925472547083a45260528742a9615061405180415021821082a9))).map Grid.toRows)
private def box36647_10_gram262_run16 : Option (Grid 11) := box36647_10_gram262_run16Rows.map Grid.ofRows
private theorem box36647_10_gram262_run16_eq : (box36647_10_gram262_run8.bind (run row36647Orientation.signs 8 0xa120a098a08498544072854290a14081a06180418120821082a985a6806598548654925472547083a45260528742a9615061405180415021821082a9)) = box36647_10_gram262_run16 := by decide +kernel

private def box36647_10_gram262_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram262_run16.bind (run row36647Orientation.signs 8 0xa120a098a08498544072854290a14081a06180418120821082a985a6806598548654925472547083a4526052))).map Grid.toRows)
private def box36647_10_gram262_run24 : Option (Grid 11) := box36647_10_gram262_run24Rows.map Grid.ofRows
private theorem box36647_10_gram262_run24_eq : (box36647_10_gram262_run16.bind (run row36647Orientation.signs 8 0xa120a098a08498544072854290a14081a06180418120821082a985a6806598548654925472547083a4526052)) = box36647_10_gram262_run24 := by decide +kernel

private def box36647_10_gram262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram262_run24.bind (run row36647Orientation.signs 8 0xa120a098a08498544072854290a14081a06180418120821082a985a6))).map Grid.toRows)
private def box36647_10_gram262_run32 : Option (Grid 11) := box36647_10_gram262_run32Rows.map Grid.ofRows
private theorem box36647_10_gram262_run32_eq : (box36647_10_gram262_run24.bind (run row36647Orientation.signs 8 0xa120a098a08498544072854290a14081a06180418120821082a985a6)) = box36647_10_gram262_run32 := by decide +kernel

private def box36647_10_gram262_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram262_run32.bind (run row36647Orientation.signs 6 0xa120a098a084985440728542))).map Grid.toRows)
private def box36647_10_gram262_run40 : Option (Grid 11) := box36647_10_gram262_run40Rows.map Grid.ofRows
private theorem box36647_10_gram262_run40_eq : (box36647_10_gram262_run32.bind (run row36647Orientation.signs 6 0xa120a098a084985440728542)) = box36647_10_gram262_run40 := by decide +kernel

private theorem box36647_10_gram262_run : box36647_10_gram261_left.bind (run row36647Orientation.signs 46 0xa120a098a08498544072854290a14081a06180418120821082a985a6806598548654925472547083a45260528742a9615061405180415021821082a985a681a67495a465a2654265a165216581949564916486546154615260525061) = box36647_10_gram262_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0xa120a098a08498544072854290a14081a06180418120821082a985a6806598548654925472547083a45260528742a9615061405180415021821082a985a681a67495a465a2654265a165216581949564916486546154615260525061 box36647_10_gram262_run0_eq (run_from_eq row36647Orientation.signs 8 30 0xa120a098a08498544072854290a14081a06180418120821082a985a6806598548654925472547083a45260528742a9615061405180415021821082a985a681a67495a465a2654265a1652165 box36647_10_gram262_run8_eq (run_from_eq row36647Orientation.signs 8 22 0xa120a098a08498544072854290a14081a06180418120821082a985a6806598548654925472547083a45260528742a9615061405180415021821082a9 box36647_10_gram262_run16_eq (run_from_eq row36647Orientation.signs 8 14 0xa120a098a08498544072854290a14081a06180418120821082a985a6806598548654925472547083a4526052 box36647_10_gram262_run24_eq (run_from_eq row36647Orientation.signs 8 6 0xa120a098a08498544072854290a14081a06180418120821082a985a6 box36647_10_gram262_run32_eq (box36647_10_gram262_run40_eq)))))

def box36647_10_gram262 : Tree 11 := .close 46 0xa120a098a08498544072854290a14081a06180418120821082a985a6806598548654925472547083a45260528742a9615061405180415021821082a985a681a67495a465a2654265a165216581949564916486546154615260525061
private theorem box36647_10_gram262_checked : box36647_10_gram262.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram261_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram262_run (by decide +kernel)

private def box36647_10_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram261_right.bind (run row36647Orientation.signs 8 0x914090a840a8a4989854a961a061804185a681a6865491544051502185a6a16521659564615460525061))).map Grid.toRows)
private def box36647_10_gram263_run0 : Option (Grid 11) := box36647_10_gram263_run0Rows.map Grid.ofRows
private theorem box36647_10_gram263_run0_eq : (box36647_10_gram261_right.bind (run row36647Orientation.signs 8 0x914090a840a8a4989854a961a061804185a681a6865491544051502185a6a16521659564615460525061)) = box36647_10_gram263_run0 := by decide +kernel

private def box36647_10_gram263_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram263_run0.bind (run row36647Orientation.signs 8 0x914090a840a8a4989854a961a061804185a681a6865491544051))).map Grid.toRows)
private def box36647_10_gram263_run8 : Option (Grid 11) := box36647_10_gram263_run8Rows.map Grid.ofRows
private theorem box36647_10_gram263_run8_eq : (box36647_10_gram263_run0.bind (run row36647Orientation.signs 8 0x914090a840a8a4989854a961a061804185a681a6865491544051)) = box36647_10_gram263_run8 := by decide +kernel

private def box36647_10_gram263_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram263_run8.bind (run row36647Orientation.signs 5 0x914090a840a8a4989854))).map Grid.toRows)
private def box36647_10_gram263_run16 : Option (Grid 11) := box36647_10_gram263_run16Rows.map Grid.ofRows
private theorem box36647_10_gram263_run16_eq : (box36647_10_gram263_run8.bind (run row36647Orientation.signs 5 0x914090a840a8a4989854)) = box36647_10_gram263_run16 := by decide +kernel

private theorem box36647_10_gram263_run : box36647_10_gram261_right.bind (run row36647Orientation.signs 21 0x914090a840a8a4989854a961a061804185a681a6865491544051502185a6a16521659564615460525061) = box36647_10_gram263_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x914090a840a8a4989854a961a061804185a681a6865491544051502185a6a16521659564615460525061 box36647_10_gram263_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x914090a840a8a4989854a961a061804185a681a6865491544051 box36647_10_gram263_run8_eq (box36647_10_gram263_run16_eq))

def box36647_10_gram263 : Tree 11 := .close 21 0x914090a840a8a4989854a961a061804185a681a6865491544051502185a6a16521659564615460525061
private theorem box36647_10_gram263_checked : box36647_10_gram263.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram261_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram263_run (by decide +kernel)

def box36647_10_gram261 : Tree 11 := .split 25 0x605250619041804181a6a16561524051502161542154425185a6216586a46194a9649154615221a6a4654265619498649564 5 6 (136319630653016) box36647_10_gram262 box36647_10_gram263
private theorem box36647_10_gram261_checked : box36647_10_gram261.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram257_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram261_run box36647_10_gram261_left_eq box36647_10_gram261_right_eq box36647_10_gram262_checked box36647_10_gram263_checked

def box36647_10_gram257 : Tree 11 := .split 2 0x91549564 4 6 (-186420925855644) box36647_10_gram258 box36647_10_gram261
private theorem box36647_10_gram257_checked : box36647_10_gram257.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram256_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram257_run box36647_10_gram257_left_eq box36647_10_gram257_right_eq box36647_10_gram258_checked box36647_10_gram261_checked

private def box36647_10_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram256_right.bind (run row36647Orientation.signs 3 0x915495644051))).map Grid.toRows)
private def box36647_10_gram264_run0 : Option (Grid 11) := box36647_10_gram264_run0Rows.map Grid.ofRows
private theorem box36647_10_gram264_run0_eq : (box36647_10_gram256_right.bind (run row36647Orientation.signs 3 0x915495644051)) = box36647_10_gram264_run0 := by decide +kernel

private theorem box36647_10_gram264_run : box36647_10_gram256_right.bind (run row36647Orientation.signs 3 0x915495644051) = box36647_10_gram264_run0 :=
  box36647_10_gram264_run0_eq

private def box36647_10_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram264_run0 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram264_left : Option (Grid 11) := box36647_10_gram264_leftRows.map Grid.ofRows
private theorem box36647_10_gram264_left_eq : splitChild? row36647Orientation.signs box36647_10_gram264_run0 0 0 4 6 (-186420925855644) false = box36647_10_gram264_left := by decide +kernel

private def box36647_10_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram264_run0 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram264_right : Option (Grid 11) := box36647_10_gram264_rightRows.map Grid.ofRows
private theorem box36647_10_gram264_right_eq : splitChild? row36647Orientation.signs box36647_10_gram264_run0 0 0 4 6 (-186420925855644) true = box36647_10_gram264_right := by decide +kernel

private def box36647_10_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram264_left.bind (run row36647Orientation.signs 8 0x90416194915442a621a6a4968694619498649564))).map Grid.toRows)
private def box36647_10_gram265_run0 : Option (Grid 11) := box36647_10_gram265_run0Rows.map Grid.ofRows
private theorem box36647_10_gram265_run0_eq : (box36647_10_gram264_left.bind (run row36647Orientation.signs 8 0x90416194915442a621a6a4968694619498649564)) = box36647_10_gram265_run0 := by decide +kernel

private def box36647_10_gram265_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram265_run0.bind (run row36647Orientation.signs 2 0x90416194))).map Grid.toRows)
private def box36647_10_gram265_run8 : Option (Grid 11) := box36647_10_gram265_run8Rows.map Grid.ofRows
private theorem box36647_10_gram265_run8_eq : (box36647_10_gram265_run0.bind (run row36647Orientation.signs 2 0x90416194)) = box36647_10_gram265_run8 := by decide +kernel

private theorem box36647_10_gram265_run : box36647_10_gram264_left.bind (run row36647Orientation.signs 10 0x90416194915442a621a6a4968694619498649564) = box36647_10_gram265_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x90416194915442a621a6a4968694619498649564 box36647_10_gram265_run0_eq (box36647_10_gram265_run8_eq)

private def box36647_10_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram265_run8 0 0 5 6 (136319630653016) false).map Grid.toRows)
private def box36647_10_gram265_left : Option (Grid 11) := box36647_10_gram265_leftRows.map Grid.ofRows
private theorem box36647_10_gram265_left_eq : splitChild? row36647Orientation.signs box36647_10_gram265_run8 0 0 5 6 (136319630653016) false = box36647_10_gram265_left := by decide +kernel

private def box36647_10_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram265_run8 0 0 5 6 (136319630653016) true).map Grid.toRows)
private def box36647_10_gram265_right : Option (Grid 11) := box36647_10_gram265_rightRows.map Grid.ofRows
private theorem box36647_10_gram265_right_eq : splitChild? row36647Orientation.signs box36647_10_gram265_run8 0 0 5 6 (136319630653016) true = box36647_10_gram265_right := by decide +kernel

private def box36647_10_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram265_left.bind (run row36647Orientation.signs 8 0x82a985a69854865481545061804185a68654815460525061405185a6865460525061321085a68654605250613120321085a68654605250613120321063726052a9615061312085a681a6a16586a461529276a465a2652165956461547652))).map Grid.toRows)
private def box36647_10_gram266_run0 : Option (Grid 11) := box36647_10_gram266_run0Rows.map Grid.ofRows
private theorem box36647_10_gram266_run0_eq : (box36647_10_gram265_left.bind (run row36647Orientation.signs 8 0x82a985a69854865481545061804185a68654815460525061405185a6865460525061321085a68654605250613120321085a68654605250613120321063726052a9615061312085a681a6a16586a461529276a465a2652165956461547652)) = box36647_10_gram266_run0 := by decide +kernel

private def box36647_10_gram266_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram266_run0.bind (run row36647Orientation.signs 8 0x82a985a69854865481545061804185a68654815460525061405185a6865460525061321085a68654605250613120321085a68654605250613120321063726052a9615061312085a681a6a16586a4))).map Grid.toRows)
private def box36647_10_gram266_run8 : Option (Grid 11) := box36647_10_gram266_run8Rows.map Grid.ofRows
private theorem box36647_10_gram266_run8_eq : (box36647_10_gram266_run0.bind (run row36647Orientation.signs 8 0x82a985a69854865481545061804185a68654815460525061405185a6865460525061321085a68654605250613120321085a68654605250613120321063726052a9615061312085a681a6a16586a4)) = box36647_10_gram266_run8 := by decide +kernel

private def box36647_10_gram266_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram266_run8.bind (run row36647Orientation.signs 8 0x82a985a69854865481545061804185a68654815460525061405185a6865460525061321085a68654605250613120321085a6865460525061312032106372))).map Grid.toRows)
private def box36647_10_gram266_run16 : Option (Grid 11) := box36647_10_gram266_run16Rows.map Grid.ofRows
private theorem box36647_10_gram266_run16_eq : (box36647_10_gram266_run8.bind (run row36647Orientation.signs 8 0x82a985a69854865481545061804185a68654815460525061405185a6865460525061321085a68654605250613120321085a6865460525061312032106372)) = box36647_10_gram266_run16 := by decide +kernel

private def box36647_10_gram266_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram266_run16.bind (run row36647Orientation.signs 8 0x82a985a69854865481545061804185a68654815460525061405185a6865460525061321085a68654605250613120))).map Grid.toRows)
private def box36647_10_gram266_run24 : Option (Grid 11) := box36647_10_gram266_run24Rows.map Grid.ofRows
private theorem box36647_10_gram266_run24_eq : (box36647_10_gram266_run16.bind (run row36647Orientation.signs 8 0x82a985a69854865481545061804185a68654815460525061405185a6865460525061321085a68654605250613120)) = box36647_10_gram266_run24 := by decide +kernel

private def box36647_10_gram266_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram266_run24.bind (run row36647Orientation.signs 8 0x82a985a69854865481545061804185a68654815460525061405185a68654))).map Grid.toRows)
private def box36647_10_gram266_run32 : Option (Grid 11) := box36647_10_gram266_run32Rows.map Grid.ofRows
private theorem box36647_10_gram266_run32_eq : (box36647_10_gram266_run24.bind (run row36647Orientation.signs 8 0x82a985a69854865481545061804185a68654815460525061405185a68654)) = box36647_10_gram266_run32 := by decide +kernel

private def box36647_10_gram266_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram266_run32.bind (run row36647Orientation.signs 7 0x82a985a698548654815450618041))).map Grid.toRows)
private def box36647_10_gram266_run40 : Option (Grid 11) := box36647_10_gram266_run40Rows.map Grid.ofRows
private theorem box36647_10_gram266_run40_eq : (box36647_10_gram266_run32.bind (run row36647Orientation.signs 7 0x82a985a698548654815450618041)) = box36647_10_gram266_run40 := by decide +kernel

private theorem box36647_10_gram266_run : box36647_10_gram265_left.bind (run row36647Orientation.signs 47 0x82a985a69854865481545061804185a68654815460525061405185a6865460525061321085a68654605250613120321085a68654605250613120321063726052a9615061312085a681a6a16586a461529276a465a2652165956461547652) = box36647_10_gram266_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x82a985a69854865481545061804185a68654815460525061405185a6865460525061321085a68654605250613120321085a68654605250613120321063726052a9615061312085a681a6a16586a461529276a465a2652165956461547652 box36647_10_gram266_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x82a985a69854865481545061804185a68654815460525061405185a6865460525061321085a68654605250613120321085a68654605250613120321063726052a9615061312085a681a6a16586a4 box36647_10_gram266_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x82a985a69854865481545061804185a68654815460525061405185a6865460525061321085a68654605250613120321085a6865460525061312032106372 box36647_10_gram266_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x82a985a69854865481545061804185a68654815460525061405185a6865460525061321085a68654605250613120 box36647_10_gram266_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x82a985a69854865481545061804185a68654815460525061405185a68654 box36647_10_gram266_run32_eq (box36647_10_gram266_run40_eq)))))

private def box36647_10_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram266_run40 0 0 4 5 (42379702148091) false).map Grid.toRows)
private def box36647_10_gram266_left : Option (Grid 11) := box36647_10_gram266_leftRows.map Grid.ofRows
private theorem box36647_10_gram266_left_eq : splitChild? row36647Orientation.signs box36647_10_gram266_run40 0 0 4 5 (42379702148091) false = box36647_10_gram266_left := by decide +kernel

private def box36647_10_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram266_run40 0 0 4 5 (42379702148091) true).map Grid.toRows)
private def box36647_10_gram266_right : Option (Grid 11) := box36647_10_gram266_rightRows.map Grid.ofRows
private theorem box36647_10_gram266_right_eq : splitChild? row36647Orientation.signs box36647_10_gram266_run40 0 0 4 5 (42379702148091) true = box36647_10_gram266_right := by decide +kernel

private def box36647_10_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram266_left.bind (run row36647Orientation.signs 8 0x432040a8a498325443824081a961a061804132908120821082a990a853979276a0849854765493549254915481544382605290a14081a961a0615061405180415021821082a943a8a498539785a67495a4654265a1652165956498548654915481546154938260524251405180418210))).map Grid.toRows)
private def box36647_10_gram267_run0 : Option (Grid 11) := box36647_10_gram267_run0Rows.map Grid.ofRows
private theorem box36647_10_gram267_run0_eq : (box36647_10_gram266_left.bind (run row36647Orientation.signs 8 0x432040a8a498325443824081a961a061804132908120821082a990a853979276a0849854765493549254915481544382605290a14081a961a0615061405180415021821082a943a8a498539785a67495a4654265a1652165956498548654915481546154938260524251405180418210)) = box36647_10_gram267_run0 := by decide +kernel

private def box36647_10_gram267_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram267_run0.bind (run row36647Orientation.signs 8 0x432040a8a498325443824081a961a061804132908120821082a990a853979276a0849854765493549254915481544382605290a14081a961a0615061405180415021821082a943a8a498539785a67495a4654265a16521659564985486549154))).map Grid.toRows)
private def box36647_10_gram267_run8 : Option (Grid 11) := box36647_10_gram267_run8Rows.map Grid.ofRows
private theorem box36647_10_gram267_run8_eq : (box36647_10_gram267_run0.bind (run row36647Orientation.signs 8 0x432040a8a498325443824081a961a061804132908120821082a990a853979276a0849854765493549254915481544382605290a14081a961a0615061405180415021821082a943a8a498539785a67495a4654265a16521659564985486549154)) = box36647_10_gram267_run8 := by decide +kernel

private def box36647_10_gram267_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram267_run8.bind (run row36647Orientation.signs 8 0x432040a8a498325443824081a961a061804132908120821082a990a853979276a0849854765493549254915481544382605290a14081a961a0615061405180415021821082a943a8a498539785a67495))).map Grid.toRows)
private def box36647_10_gram267_run16 : Option (Grid 11) := box36647_10_gram267_run16Rows.map Grid.ofRows
private theorem box36647_10_gram267_run16_eq : (box36647_10_gram267_run8.bind (run row36647Orientation.signs 8 0x432040a8a498325443824081a961a061804132908120821082a990a853979276a0849854765493549254915481544382605290a14081a961a0615061405180415021821082a943a8a498539785a67495)) = box36647_10_gram267_run16 := by decide +kernel

private def box36647_10_gram267_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram267_run16.bind (run row36647Orientation.signs 8 0x432040a8a498325443824081a961a061804132908120821082a990a853979276a0849854765493549254915481544382605290a14081a961a061506140518041))).map Grid.toRows)
private def box36647_10_gram267_run24 : Option (Grid 11) := box36647_10_gram267_run24Rows.map Grid.ofRows
private theorem box36647_10_gram267_run24_eq : (box36647_10_gram267_run16.bind (run row36647Orientation.signs 8 0x432040a8a498325443824081a961a061804132908120821082a990a853979276a0849854765493549254915481544382605290a14081a961a061506140518041)) = box36647_10_gram267_run24 := by decide +kernel

private def box36647_10_gram267_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram267_run24.bind (run row36647Orientation.signs 8 0x432040a8a498325443824081a961a061804132908120821082a990a853979276a0849854765493549254915481544382))).map Grid.toRows)
private def box36647_10_gram267_run32 : Option (Grid 11) := box36647_10_gram267_run32Rows.map Grid.ofRows
private theorem box36647_10_gram267_run32_eq : (box36647_10_gram267_run24.bind (run row36647Orientation.signs 8 0x432040a8a498325443824081a961a061804132908120821082a990a853979276a0849854765493549254915481544382)) = box36647_10_gram267_run32 := by decide +kernel

private def box36647_10_gram267_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram267_run32.bind (run row36647Orientation.signs 8 0x432040a8a498325443824081a961a061804132908120821082a990a853979276))).map Grid.toRows)
private def box36647_10_gram267_run40 : Option (Grid 11) := box36647_10_gram267_run40Rows.map Grid.ofRows
private theorem box36647_10_gram267_run40_eq : (box36647_10_gram267_run32.bind (run row36647Orientation.signs 8 0x432040a8a498325443824081a961a061804132908120821082a990a853979276)) = box36647_10_gram267_run40 := by decide +kernel

private def box36647_10_gram267_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram267_run40.bind (run row36647Orientation.signs 8 0x432040a8a498325443824081a961a061))).map Grid.toRows)
private def box36647_10_gram267_run48 : Option (Grid 11) := box36647_10_gram267_run48Rows.map Grid.ofRows
private theorem box36647_10_gram267_run48_eq : (box36647_10_gram267_run40.bind (run row36647Orientation.signs 8 0x432040a8a498325443824081a961a061)) = box36647_10_gram267_run48 := by decide +kernel

private theorem box36647_10_gram267_run : box36647_10_gram266_left.bind (run row36647Orientation.signs 56 0x432040a8a498325443824081a961a061804132908120821082a990a853979276a0849854765493549254915481544382605290a14081a961a0615061405180415021821082a943a8a498539785a67495a4654265a1652165956498548654915481546154938260524251405180418210) = box36647_10_gram267_run48 :=
  run_from_eq row36647Orientation.signs 8 48 0x432040a8a498325443824081a961a061804132908120821082a990a853979276a0849854765493549254915481544382605290a14081a961a0615061405180415021821082a943a8a498539785a67495a4654265a1652165956498548654915481546154938260524251405180418210 box36647_10_gram267_run0_eq (run_from_eq row36647Orientation.signs 8 40 0x432040a8a498325443824081a961a061804132908120821082a990a853979276a0849854765493549254915481544382605290a14081a961a0615061405180415021821082a943a8a498539785a67495a4654265a16521659564985486549154 box36647_10_gram267_run8_eq (run_from_eq row36647Orientation.signs 8 32 0x432040a8a498325443824081a961a061804132908120821082a990a853979276a0849854765493549254915481544382605290a14081a961a0615061405180415021821082a943a8a498539785a67495 box36647_10_gram267_run16_eq (run_from_eq row36647Orientation.signs 8 24 0x432040a8a498325443824081a961a061804132908120821082a990a853979276a0849854765493549254915481544382605290a14081a961a061506140518041 box36647_10_gram267_run24_eq (run_from_eq row36647Orientation.signs 8 16 0x432040a8a498325443824081a961a061804132908120821082a990a853979276a0849854765493549254915481544382 box36647_10_gram267_run32_eq (run_from_eq row36647Orientation.signs 8 8 0x432040a8a498325443824081a961a061804132908120821082a990a853979276 box36647_10_gram267_run40_eq (box36647_10_gram267_run48_eq))))))

def box36647_10_gram267 : Tree 11 := .close 56 0x432040a8a498325443824081a961a061804132908120821082a990a853979276a0849854765493549254915481544382605290a14081a961a0615061405180415021821082a943a8a498539785a67495a4654265a1652165956498548654915481546154938260524251405180418210
private theorem box36647_10_gram267_checked : box36647_10_gram267.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram266_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram267_run (by decide +kernel)

private def box36647_10_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram266_right.bind (run row36647Orientation.signs 8 0x857385434372874253423280821085a982a980a943a890a8a498a098539798549354a0834382a34290a1a961a061821085a982a981a943a853979854725491549382a4526052a961a361506180418210749574654265a1659564985463549154815461544251))).map Grid.toRows)
private def box36647_10_gram268_run0 : Option (Grid 11) := box36647_10_gram268_run0Rows.map Grid.ofRows
private theorem box36647_10_gram268_run0_eq : (box36647_10_gram266_right.bind (run row36647Orientation.signs 8 0x857385434372874253423280821085a982a980a943a890a8a498a098539798549354a0834382a34290a1a961a061821085a982a981a943a853979854725491549382a4526052a961a361506180418210749574654265a1659564985463549154815461544251)) = box36647_10_gram268_run0 := by decide +kernel

private def box36647_10_gram268_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram268_run0.bind (run row36647Orientation.signs 8 0x857385434372874253423280821085a982a980a943a890a8a498a098539798549354a0834382a34290a1a961a061821085a982a981a943a853979854725491549382a4526052a961a361506180418210749574654265))).map Grid.toRows)
private def box36647_10_gram268_run8 : Option (Grid 11) := box36647_10_gram268_run8Rows.map Grid.ofRows
private theorem box36647_10_gram268_run8_eq : (box36647_10_gram268_run0.bind (run row36647Orientation.signs 8 0x857385434372874253423280821085a982a980a943a890a8a498a098539798549354a0834382a34290a1a961a061821085a982a981a943a853979854725491549382a4526052a961a361506180418210749574654265)) = box36647_10_gram268_run8 := by decide +kernel

private def box36647_10_gram268_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram268_run8.bind (run row36647Orientation.signs 8 0x857385434372874253423280821085a982a980a943a890a8a498a098539798549354a0834382a34290a1a961a061821085a982a981a943a853979854725491549382a4526052))).map Grid.toRows)
private def box36647_10_gram268_run16 : Option (Grid 11) := box36647_10_gram268_run16Rows.map Grid.ofRows
private theorem box36647_10_gram268_run16_eq : (box36647_10_gram268_run8.bind (run row36647Orientation.signs 8 0x857385434372874253423280821085a982a980a943a890a8a498a098539798549354a0834382a34290a1a961a061821085a982a981a943a853979854725491549382a4526052)) = box36647_10_gram268_run16 := by decide +kernel

private def box36647_10_gram268_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram268_run16.bind (run row36647Orientation.signs 8 0x857385434372874253423280821085a982a980a943a890a8a498a098539798549354a0834382a34290a1a961a061821085a982a981a9))).map Grid.toRows)
private def box36647_10_gram268_run24 : Option (Grid 11) := box36647_10_gram268_run24Rows.map Grid.ofRows
private theorem box36647_10_gram268_run24_eq : (box36647_10_gram268_run16.bind (run row36647Orientation.signs 8 0x857385434372874253423280821085a982a980a943a890a8a498a098539798549354a0834382a34290a1a961a061821085a982a981a9)) = box36647_10_gram268_run24 := by decide +kernel

private def box36647_10_gram268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram268_run24.bind (run row36647Orientation.signs 8 0x857385434372874253423280821085a982a980a943a890a8a498a098539798549354a0834382))).map Grid.toRows)
private def box36647_10_gram268_run32 : Option (Grid 11) := box36647_10_gram268_run32Rows.map Grid.ofRows
private theorem box36647_10_gram268_run32_eq : (box36647_10_gram268_run24.bind (run row36647Orientation.signs 8 0x857385434372874253423280821085a982a980a943a890a8a498a098539798549354a0834382)) = box36647_10_gram268_run32 := by decide +kernel

private def box36647_10_gram268_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram268_run32.bind (run row36647Orientation.signs 8 0x857385434372874253423280821085a982a980a943a8))).map Grid.toRows)
private def box36647_10_gram268_run40 : Option (Grid 11) := box36647_10_gram268_run40Rows.map Grid.ofRows
private theorem box36647_10_gram268_run40_eq : (box36647_10_gram268_run32.bind (run row36647Orientation.signs 8 0x857385434372874253423280821085a982a980a943a8)) = box36647_10_gram268_run40 := by decide +kernel

private def box36647_10_gram268_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram268_run40.bind (run row36647Orientation.signs 3 0x857385434372))).map Grid.toRows)
private def box36647_10_gram268_run48 : Option (Grid 11) := box36647_10_gram268_run48Rows.map Grid.ofRows
private theorem box36647_10_gram268_run48_eq : (box36647_10_gram268_run40.bind (run row36647Orientation.signs 3 0x857385434372)) = box36647_10_gram268_run48 := by decide +kernel

private theorem box36647_10_gram268_run : box36647_10_gram266_right.bind (run row36647Orientation.signs 51 0x857385434372874253423280821085a982a980a943a890a8a498a098539798549354a0834382a34290a1a961a061821085a982a981a943a853979854725491549382a4526052a961a361506180418210749574654265a1659564985463549154815461544251) = box36647_10_gram268_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0x857385434372874253423280821085a982a980a943a890a8a498a098539798549354a0834382a34290a1a961a061821085a982a981a943a853979854725491549382a4526052a961a361506180418210749574654265a1659564985463549154815461544251 box36647_10_gram268_run0_eq (run_from_eq row36647Orientation.signs 8 35 0x857385434372874253423280821085a982a980a943a890a8a498a098539798549354a0834382a34290a1a961a061821085a982a981a943a853979854725491549382a4526052a961a361506180418210749574654265 box36647_10_gram268_run8_eq (run_from_eq row36647Orientation.signs 8 27 0x857385434372874253423280821085a982a980a943a890a8a498a098539798549354a0834382a34290a1a961a061821085a982a981a943a853979854725491549382a4526052 box36647_10_gram268_run16_eq (run_from_eq row36647Orientation.signs 8 19 0x857385434372874253423280821085a982a980a943a890a8a498a098539798549354a0834382a34290a1a961a061821085a982a981a9 box36647_10_gram268_run24_eq (run_from_eq row36647Orientation.signs 8 11 0x857385434372874253423280821085a982a980a943a890a8a498a098539798549354a0834382 box36647_10_gram268_run32_eq (run_from_eq row36647Orientation.signs 8 3 0x857385434372874253423280821085a982a980a943a8 box36647_10_gram268_run40_eq (box36647_10_gram268_run48_eq))))))

def box36647_10_gram268 : Tree 11 := .close 51 0x857385434372874253423280821085a982a980a943a890a8a498a098539798549354a0834382a34290a1a961a061821085a982a981a943a853979854725491549382a4526052a961a361506180418210749574654265a1659564985463549154815461544251
private theorem box36647_10_gram268_checked : box36647_10_gram268.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram266_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram268_run (by decide +kernel)

def box36647_10_gram266 : Tree 11 := .split 47 0x82a985a69854865481545061804185a68654815460525061405185a6865460525061321085a68654605250613120321085a68654605250613120321063726052a9615061312085a681a6a16586a461529276a465a2652165956461547652 4 5 (42379702148091) box36647_10_gram267 box36647_10_gram268
private theorem box36647_10_gram266_checked : box36647_10_gram266.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram265_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram266_run box36647_10_gram266_left_eq box36647_10_gram266_right_eq box36647_10_gram267_checked box36647_10_gram268_checked

private def box36647_10_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram265_right.bind (run row36647Orientation.signs 8 0x804181543120321085a99854a9614051312085a96152a96150212154425181a921656194a96498549154615285a621a69276a465a265426595647652))).map Grid.toRows)
private def box36647_10_gram269_run0 : Option (Grid 11) := box36647_10_gram269_run0Rows.map Grid.ofRows
private theorem box36647_10_gram269_run0_eq : (box36647_10_gram265_right.bind (run row36647Orientation.signs 8 0x804181543120321085a99854a9614051312085a96152a96150212154425181a921656194a96498549154615285a621a69276a465a265426595647652)) = box36647_10_gram269_run0 := by decide +kernel

private def box36647_10_gram269_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram269_run0.bind (run row36647Orientation.signs 8 0x804181543120321085a99854a9614051312085a96152a96150212154425181a921656194a964985491546152))).map Grid.toRows)
private def box36647_10_gram269_run8 : Option (Grid 11) := box36647_10_gram269_run8Rows.map Grid.ofRows
private theorem box36647_10_gram269_run8_eq : (box36647_10_gram269_run0.bind (run row36647Orientation.signs 8 0x804181543120321085a99854a9614051312085a96152a96150212154425181a921656194a964985491546152)) = box36647_10_gram269_run8 := by decide +kernel

private def box36647_10_gram269_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram269_run8.bind (run row36647Orientation.signs 8 0x804181543120321085a99854a9614051312085a96152a96150212154))).map Grid.toRows)
private def box36647_10_gram269_run16 : Option (Grid 11) := box36647_10_gram269_run16Rows.map Grid.ofRows
private theorem box36647_10_gram269_run16_eq : (box36647_10_gram269_run8.bind (run row36647Orientation.signs 8 0x804181543120321085a99854a9614051312085a96152a96150212154)) = box36647_10_gram269_run16 := by decide +kernel

private def box36647_10_gram269_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram269_run16.bind (run row36647Orientation.signs 6 0x804181543120321085a99854))).map Grid.toRows)
private def box36647_10_gram269_run24 : Option (Grid 11) := box36647_10_gram269_run24Rows.map Grid.ofRows
private theorem box36647_10_gram269_run24_eq : (box36647_10_gram269_run16.bind (run row36647Orientation.signs 6 0x804181543120321085a99854)) = box36647_10_gram269_run24 := by decide +kernel

private theorem box36647_10_gram269_run : box36647_10_gram265_right.bind (run row36647Orientation.signs 30 0x804181543120321085a99854a9614051312085a96152a96150212154425181a921656194a96498549154615285a621a69276a465a265426595647652) = box36647_10_gram269_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x804181543120321085a99854a9614051312085a96152a96150212154425181a921656194a96498549154615285a621a69276a465a265426595647652 box36647_10_gram269_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x804181543120321085a99854a9614051312085a96152a96150212154425181a921656194a964985491546152 box36647_10_gram269_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x804181543120321085a99854a9614051312085a96152a96150212154 box36647_10_gram269_run16_eq (box36647_10_gram269_run24_eq)))

private def box36647_10_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram269_run24 0 0 4 5 (42379702148091) false).map Grid.toRows)
private def box36647_10_gram269_left : Option (Grid 11) := box36647_10_gram269_leftRows.map Grid.ofRows
private theorem box36647_10_gram269_left_eq : splitChild? row36647Orientation.signs box36647_10_gram269_run24 0 0 4 5 (42379702148091) false = box36647_10_gram269_left := by decide +kernel

private def box36647_10_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram269_run24 0 0 4 5 (42379702148091) true).map Grid.toRows)
private def box36647_10_gram269_right : Option (Grid 11) := box36647_10_gram269_rightRows.map Grid.ofRows
private theorem box36647_10_gram269_right_eq : splitChild? row36647Orientation.signs box36647_10_gram269_run24 0 0 4 5 (42379702148091) true = box36647_10_gram269_right := by decide +kernel

private def box36647_10_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram269_left.bind (run row36647Orientation.signs 8 0x542040a8a4984085508480544081a061506140515021812085a982a92154805460524081a961506140515021a4654265a16521659564985481546154))).map Grid.toRows)
private def box36647_10_gram270_run0 : Option (Grid 11) := box36647_10_gram270_run0Rows.map Grid.ofRows
private theorem box36647_10_gram270_run0_eq : (box36647_10_gram269_left.bind (run row36647Orientation.signs 8 0x542040a8a4984085508480544081a061506140515021812085a982a92154805460524081a961506140515021a4654265a16521659564985481546154)) = box36647_10_gram270_run0 := by decide +kernel

private def box36647_10_gram270_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram270_run0.bind (run row36647Orientation.signs 8 0x542040a8a4984085508480544081a061506140515021812085a982a92154805460524081a961506140515021))).map Grid.toRows)
private def box36647_10_gram270_run8 : Option (Grid 11) := box36647_10_gram270_run8Rows.map Grid.ofRows
private theorem box36647_10_gram270_run8_eq : (box36647_10_gram270_run0.bind (run row36647Orientation.signs 8 0x542040a8a4984085508480544081a061506140515021812085a982a92154805460524081a961506140515021)) = box36647_10_gram270_run8 := by decide +kernel

private def box36647_10_gram270_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram270_run8.bind (run row36647Orientation.signs 8 0x542040a8a4984085508480544081a061506140515021812085a982a9))).map Grid.toRows)
private def box36647_10_gram270_run16 : Option (Grid 11) := box36647_10_gram270_run16Rows.map Grid.ofRows
private theorem box36647_10_gram270_run16_eq : (box36647_10_gram270_run8.bind (run row36647Orientation.signs 8 0x542040a8a4984085508480544081a061506140515021812085a982a9)) = box36647_10_gram270_run16 := by decide +kernel

private def box36647_10_gram270_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram270_run16.bind (run row36647Orientation.signs 6 0x542040a8a498408550848054))).map Grid.toRows)
private def box36647_10_gram270_run24 : Option (Grid 11) := box36647_10_gram270_run24Rows.map Grid.ofRows
private theorem box36647_10_gram270_run24_eq : (box36647_10_gram270_run16.bind (run row36647Orientation.signs 6 0x542040a8a498408550848054)) = box36647_10_gram270_run24 := by decide +kernel

private theorem box36647_10_gram270_run : box36647_10_gram269_left.bind (run row36647Orientation.signs 30 0x542040a8a4984085508480544081a061506140515021812085a982a92154805460524081a961506140515021a4654265a16521659564985481546154) = box36647_10_gram270_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x542040a8a4984085508480544081a061506140515021812085a982a92154805460524081a961506140515021a4654265a16521659564985481546154 box36647_10_gram270_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x542040a8a4984085508480544081a061506140515021812085a982a92154805460524081a961506140515021 box36647_10_gram270_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x542040a8a4984085508480544081a061506140515021812085a982a9 box36647_10_gram270_run16_eq (box36647_10_gram270_run24_eq)))

def box36647_10_gram270 : Tree 11 := .close 30 0x542040a8a4984085508480544081a061506140515021812085a982a92154805460524081a961506140515021a4654265a16521659564985481546154
private theorem box36647_10_gram270_checked : box36647_10_gram270.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram269_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram270_run (by decide +kernel)

private def box36647_10_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram269_right.bind (run row36647Orientation.signs 8 0x42a04280a4608240a420a210821082a940a8429698549254815421548054a0839562a3424081a961a0614051502185a943a8a4984296a16598549254915481542154a392938295626152605292a1a9615061821085a982a9a4654265a165216595649854915481546154954242513210))).map Grid.toRows)
private def box36647_10_gram271_run0 : Option (Grid 11) := box36647_10_gram271_run0Rows.map Grid.ofRows
private theorem box36647_10_gram271_run0_eq : (box36647_10_gram269_right.bind (run row36647Orientation.signs 8 0x42a04280a4608240a420a210821082a940a8429698549254815421548054a0839562a3424081a961a0614051502185a943a8a4984296a16598549254915481542154a392938295626152605292a1a9615061821085a982a9a4654265a165216595649854915481546154954242513210)) = box36647_10_gram271_run0 := by decide +kernel

private def box36647_10_gram271_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram271_run0.bind (run row36647Orientation.signs 8 0x42a04280a4608240a420a210821082a940a8429698549254815421548054a0839562a3424081a961a0614051502185a943a8a4984296a16598549254915481542154a392938295626152605292a1a9615061821085a982a9a4654265a1652165))).map Grid.toRows)
private def box36647_10_gram271_run8 : Option (Grid 11) := box36647_10_gram271_run8Rows.map Grid.ofRows
private theorem box36647_10_gram271_run8_eq : (box36647_10_gram271_run0.bind (run row36647Orientation.signs 8 0x42a04280a4608240a420a210821082a940a8429698549254815421548054a0839562a3424081a961a0614051502185a943a8a4984296a16598549254915481542154a392938295626152605292a1a9615061821085a982a9a4654265a1652165)) = box36647_10_gram271_run8 := by decide +kernel

private def box36647_10_gram271_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram271_run8.bind (run row36647Orientation.signs 8 0x42a04280a4608240a420a210821082a940a8429698549254815421548054a0839562a3424081a961a0614051502185a943a8a4984296a16598549254915481542154a392938295626152605292a1a961))).map Grid.toRows)
private def box36647_10_gram271_run16 : Option (Grid 11) := box36647_10_gram271_run16Rows.map Grid.ofRows
private theorem box36647_10_gram271_run16_eq : (box36647_10_gram271_run8.bind (run row36647Orientation.signs 8 0x42a04280a4608240a420a210821082a940a8429698549254815421548054a0839562a3424081a961a0614051502185a943a8a4984296a16598549254915481542154a392938295626152605292a1a961)) = box36647_10_gram271_run16 := by decide +kernel

private def box36647_10_gram271_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram271_run16.bind (run row36647Orientation.signs 8 0x42a04280a4608240a420a210821082a940a8429698549254815421548054a0839562a3424081a961a0614051502185a943a8a4984296a1659854925491548154))).map Grid.toRows)
private def box36647_10_gram271_run24 : Option (Grid 11) := box36647_10_gram271_run24Rows.map Grid.ofRows
private theorem box36647_10_gram271_run24_eq : (box36647_10_gram271_run16.bind (run row36647Orientation.signs 8 0x42a04280a4608240a420a210821082a940a8429698549254815421548054a0839562a3424081a961a0614051502185a943a8a4984296a1659854925491548154)) = box36647_10_gram271_run24 := by decide +kernel

private def box36647_10_gram271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram271_run24.bind (run row36647Orientation.signs 8 0x42a04280a4608240a420a210821082a940a8429698549254815421548054a0839562a3424081a961a0614051502185a9))).map Grid.toRows)
private def box36647_10_gram271_run32 : Option (Grid 11) := box36647_10_gram271_run32Rows.map Grid.ofRows
private theorem box36647_10_gram271_run32_eq : (box36647_10_gram271_run24.bind (run row36647Orientation.signs 8 0x42a04280a4608240a420a210821082a940a8429698549254815421548054a0839562a3424081a961a0614051502185a9)) = box36647_10_gram271_run32 := by decide +kernel

private def box36647_10_gram271_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram271_run32.bind (run row36647Orientation.signs 8 0x42a04280a4608240a420a210821082a940a8429698549254815421548054a083))).map Grid.toRows)
private def box36647_10_gram271_run40 : Option (Grid 11) := box36647_10_gram271_run40Rows.map Grid.ofRows
private theorem box36647_10_gram271_run40_eq : (box36647_10_gram271_run32.bind (run row36647Orientation.signs 8 0x42a04280a4608240a420a210821082a940a8429698549254815421548054a083)) = box36647_10_gram271_run40 := by decide +kernel

private def box36647_10_gram271_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram271_run40.bind (run row36647Orientation.signs 8 0x42a04280a4608240a420a210821082a9))).map Grid.toRows)
private def box36647_10_gram271_run48 : Option (Grid 11) := box36647_10_gram271_run48Rows.map Grid.ofRows
private theorem box36647_10_gram271_run48_eq : (box36647_10_gram271_run40.bind (run row36647Orientation.signs 8 0x42a04280a4608240a420a210821082a9)) = box36647_10_gram271_run48 := by decide +kernel

private theorem box36647_10_gram271_run : box36647_10_gram269_right.bind (run row36647Orientation.signs 56 0x42a04280a4608240a420a210821082a940a8429698549254815421548054a0839562a3424081a961a0614051502185a943a8a4984296a16598549254915481542154a392938295626152605292a1a9615061821085a982a9a4654265a165216595649854915481546154954242513210) = box36647_10_gram271_run48 :=
  run_from_eq row36647Orientation.signs 8 48 0x42a04280a4608240a420a210821082a940a8429698549254815421548054a0839562a3424081a961a0614051502185a943a8a4984296a16598549254915481542154a392938295626152605292a1a9615061821085a982a9a4654265a165216595649854915481546154954242513210 box36647_10_gram271_run0_eq (run_from_eq row36647Orientation.signs 8 40 0x42a04280a4608240a420a210821082a940a8429698549254815421548054a0839562a3424081a961a0614051502185a943a8a4984296a16598549254915481542154a392938295626152605292a1a9615061821085a982a9a4654265a1652165 box36647_10_gram271_run8_eq (run_from_eq row36647Orientation.signs 8 32 0x42a04280a4608240a420a210821082a940a8429698549254815421548054a0839562a3424081a961a0614051502185a943a8a4984296a16598549254915481542154a392938295626152605292a1a961 box36647_10_gram271_run16_eq (run_from_eq row36647Orientation.signs 8 24 0x42a04280a4608240a420a210821082a940a8429698549254815421548054a0839562a3424081a961a0614051502185a943a8a4984296a1659854925491548154 box36647_10_gram271_run24_eq (run_from_eq row36647Orientation.signs 8 16 0x42a04280a4608240a420a210821082a940a8429698549254815421548054a0839562a3424081a961a0614051502185a9 box36647_10_gram271_run32_eq (run_from_eq row36647Orientation.signs 8 8 0x42a04280a4608240a420a210821082a940a8429698549254815421548054a083 box36647_10_gram271_run40_eq (box36647_10_gram271_run48_eq))))))

def box36647_10_gram271 : Tree 11 := .close 56 0x42a04280a4608240a420a210821082a940a8429698549254815421548054a0839562a3424081a961a0614051502185a943a8a4984296a16598549254915481542154a392938295626152605292a1a9615061821085a982a9a4654265a165216595649854915481546154954242513210
private theorem box36647_10_gram271_checked : box36647_10_gram271.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram269_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram271_run (by decide +kernel)

def box36647_10_gram269 : Tree 11 := .split 30 0x804181543120321085a99854a9614051312085a96152a96150212154425181a921656194a96498549154615285a621a69276a465a265426595647652 4 5 (42379702148091) box36647_10_gram270 box36647_10_gram271
private theorem box36647_10_gram269_checked : box36647_10_gram269.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram265_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram269_run box36647_10_gram269_left_eq box36647_10_gram269_right_eq box36647_10_gram270_checked box36647_10_gram271_checked

def box36647_10_gram265 : Tree 11 := .split 10 0x90416194915442a621a6a4968694619498649564 5 6 (136319630653016) box36647_10_gram266 box36647_10_gram269
private theorem box36647_10_gram265_checked : box36647_10_gram265.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram264_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram265_run box36647_10_gram265_left_eq box36647_10_gram265_right_eq box36647_10_gram266_checked box36647_10_gram269_checked

private def box36647_10_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram264_right.bind (run row36647Orientation.signs 8 0x85a99854405185a96052a9615061a165615260525061615421544251904121656194a9649154615242a621a6a465619498649564))).map Grid.toRows)
private def box36647_10_gram272_run0 : Option (Grid 11) := box36647_10_gram272_run0Rows.map Grid.ofRows
private theorem box36647_10_gram272_run0_eq : (box36647_10_gram264_right.bind (run row36647Orientation.signs 8 0x85a99854405185a96052a9615061a165615260525061615421544251904121656194a9649154615242a621a6a465619498649564)) = box36647_10_gram272_run0 := by decide +kernel

private def box36647_10_gram272_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram272_run0.bind (run row36647Orientation.signs 8 0x85a99854405185a96052a9615061a165615260525061615421544251904121656194a964))).map Grid.toRows)
private def box36647_10_gram272_run8 : Option (Grid 11) := box36647_10_gram272_run8Rows.map Grid.ofRows
private theorem box36647_10_gram272_run8_eq : (box36647_10_gram272_run0.bind (run row36647Orientation.signs 8 0x85a99854405185a96052a9615061a165615260525061615421544251904121656194a964)) = box36647_10_gram272_run8 := by decide +kernel

private def box36647_10_gram272_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram272_run8.bind (run row36647Orientation.signs 8 0x85a99854405185a96052a9615061a16561526052))).map Grid.toRows)
private def box36647_10_gram272_run16 : Option (Grid 11) := box36647_10_gram272_run16Rows.map Grid.ofRows
private theorem box36647_10_gram272_run16_eq : (box36647_10_gram272_run8.bind (run row36647Orientation.signs 8 0x85a99854405185a96052a9615061a16561526052)) = box36647_10_gram272_run16 := by decide +kernel

private def box36647_10_gram272_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram272_run16.bind (run row36647Orientation.signs 2 0x85a99854))).map Grid.toRows)
private def box36647_10_gram272_run24 : Option (Grid 11) := box36647_10_gram272_run24Rows.map Grid.ofRows
private theorem box36647_10_gram272_run24_eq : (box36647_10_gram272_run16.bind (run row36647Orientation.signs 2 0x85a99854)) = box36647_10_gram272_run24 := by decide +kernel

private theorem box36647_10_gram272_run : box36647_10_gram264_right.bind (run row36647Orientation.signs 26 0x85a99854405185a96052a9615061a165615260525061615421544251904121656194a9649154615242a621a6a465619498649564) = box36647_10_gram272_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x85a99854405185a96052a9615061a165615260525061615421544251904121656194a9649154615242a621a6a465619498649564 box36647_10_gram272_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x85a99854405185a96052a9615061a165615260525061615421544251904121656194a964 box36647_10_gram272_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x85a99854405185a96052a9615061a16561526052 box36647_10_gram272_run16_eq (box36647_10_gram272_run24_eq)))

private def box36647_10_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram272_run24 0 0 5 6 (136319630653016) false).map Grid.toRows)
private def box36647_10_gram272_left : Option (Grid 11) := box36647_10_gram272_leftRows.map Grid.ofRows
private theorem box36647_10_gram272_left_eq : splitChild? row36647Orientation.signs box36647_10_gram272_run24 0 0 5 6 (136319630653016) false = box36647_10_gram272_left := by decide +kernel

private def box36647_10_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram272_run24 0 0 5 6 (136319630653016) true).map Grid.toRows)
private def box36647_10_gram272_right : Option (Grid 11) := box36647_10_gram272_rightRows.map Grid.ofRows
private theorem box36647_10_gram272_right_eq : splitChild? row36647Orientation.signs box36647_10_gram272_run24 0 0 5 6 (136319630653016) true = box36647_10_gram272_right := by decide +kernel

private def box36647_10_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram272_left.bind (run row36647Orientation.signs 8 0x914090a840a8806586a486949854a4526452605290a1a961a461a06150614051a0215021a465a2654265a165216595646154615260525061))).map Grid.toRows)
private def box36647_10_gram273_run0 : Option (Grid 11) := box36647_10_gram273_run0Rows.map Grid.ofRows
private theorem box36647_10_gram273_run0_eq : (box36647_10_gram272_left.bind (run row36647Orientation.signs 8 0x914090a840a8806586a486949854a4526452605290a1a961a461a06150614051a0215021a465a2654265a165216595646154615260525061)) = box36647_10_gram273_run0 := by decide +kernel

private def box36647_10_gram273_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram273_run0.bind (run row36647Orientation.signs 8 0x914090a840a8806586a486949854a4526452605290a1a961a461a06150614051a0215021a465a265))).map Grid.toRows)
private def box36647_10_gram273_run8 : Option (Grid 11) := box36647_10_gram273_run8Rows.map Grid.ofRows
private theorem box36647_10_gram273_run8_eq : (box36647_10_gram273_run0.bind (run row36647Orientation.signs 8 0x914090a840a8806586a486949854a4526452605290a1a961a461a06150614051a0215021a465a265)) = box36647_10_gram273_run8 := by decide +kernel

private def box36647_10_gram273_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram273_run8.bind (run row36647Orientation.signs 8 0x914090a840a8806586a486949854a4526452605290a1a961))).map Grid.toRows)
private def box36647_10_gram273_run16 : Option (Grid 11) := box36647_10_gram273_run16Rows.map Grid.ofRows
private theorem box36647_10_gram273_run16_eq : (box36647_10_gram273_run8.bind (run row36647Orientation.signs 8 0x914090a840a8806586a486949854a4526452605290a1a961)) = box36647_10_gram273_run16 := by decide +kernel

private def box36647_10_gram273_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram273_run16.bind (run row36647Orientation.signs 4 0x914090a840a88065))).map Grid.toRows)
private def box36647_10_gram273_run24 : Option (Grid 11) := box36647_10_gram273_run24Rows.map Grid.ofRows
private theorem box36647_10_gram273_run24_eq : (box36647_10_gram273_run16.bind (run row36647Orientation.signs 4 0x914090a840a88065)) = box36647_10_gram273_run24 := by decide +kernel

private theorem box36647_10_gram273_run : box36647_10_gram272_left.bind (run row36647Orientation.signs 28 0x914090a840a8806586a486949854a4526452605290a1a961a461a06150614051a0215021a465a2654265a165216595646154615260525061) = box36647_10_gram273_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x914090a840a8806586a486949854a4526452605290a1a961a461a06150614051a0215021a465a2654265a165216595646154615260525061 box36647_10_gram273_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x914090a840a8806586a486949854a4526452605290a1a961a461a06150614051a0215021a465a265 box36647_10_gram273_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x914090a840a8806586a486949854a4526452605290a1a961 box36647_10_gram273_run16_eq (box36647_10_gram273_run24_eq)))

def box36647_10_gram273 : Tree 11 := .close 28 0x914090a840a8806586a486949854a4526452605290a1a961a461a06150614051a0215021a465a2654265a165216595646154615260525061
private theorem box36647_10_gram273_checked : box36647_10_gram273.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram272_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram273_run (by decide +kernel)

private def box36647_10_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram272_right.bind (run row36647Orientation.signs 8 0x8140812082a940a898548054a452a961a061506140518041502185a981a9a2654265a16521659564615460525061))).map Grid.toRows)
private def box36647_10_gram274_run0 : Option (Grid 11) := box36647_10_gram274_run0Rows.map Grid.ofRows
private theorem box36647_10_gram274_run0_eq : (box36647_10_gram272_right.bind (run row36647Orientation.signs 8 0x8140812082a940a898548054a452a961a061506140518041502185a981a9a2654265a16521659564615460525061)) = box36647_10_gram274_run0 := by decide +kernel

private def box36647_10_gram274_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram274_run0.bind (run row36647Orientation.signs 8 0x8140812082a940a898548054a452a961a061506140518041502185a981a9))).map Grid.toRows)
private def box36647_10_gram274_run8 : Option (Grid 11) := box36647_10_gram274_run8Rows.map Grid.ofRows
private theorem box36647_10_gram274_run8_eq : (box36647_10_gram274_run0.bind (run row36647Orientation.signs 8 0x8140812082a940a898548054a452a961a061506140518041502185a981a9)) = box36647_10_gram274_run8 := by decide +kernel

private def box36647_10_gram274_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram274_run8.bind (run row36647Orientation.signs 7 0x8140812082a940a898548054a452))).map Grid.toRows)
private def box36647_10_gram274_run16 : Option (Grid 11) := box36647_10_gram274_run16Rows.map Grid.ofRows
private theorem box36647_10_gram274_run16_eq : (box36647_10_gram274_run8.bind (run row36647Orientation.signs 7 0x8140812082a940a898548054a452)) = box36647_10_gram274_run16 := by decide +kernel

private theorem box36647_10_gram274_run : box36647_10_gram272_right.bind (run row36647Orientation.signs 23 0x8140812082a940a898548054a452a961a061506140518041502185a981a9a2654265a16521659564615460525061) = box36647_10_gram274_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x8140812082a940a898548054a452a961a061506140518041502185a981a9a2654265a16521659564615460525061 box36647_10_gram274_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x8140812082a940a898548054a452a961a061506140518041502185a981a9 box36647_10_gram274_run8_eq (box36647_10_gram274_run16_eq))

def box36647_10_gram274 : Tree 11 := .close 23 0x8140812082a940a898548054a452a961a061506140518041502185a981a9a2654265a16521659564615460525061
private theorem box36647_10_gram274_checked : box36647_10_gram274.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram272_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram274_run (by decide +kernel)

def box36647_10_gram272 : Tree 11 := .split 26 0x85a99854405185a96052a9615061a165615260525061615421544251904121656194a9649154615242a621a6a465619498649564 5 6 (136319630653016) box36647_10_gram273 box36647_10_gram274
private theorem box36647_10_gram272_checked : box36647_10_gram272.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram264_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram272_run box36647_10_gram272_left_eq box36647_10_gram272_right_eq box36647_10_gram273_checked box36647_10_gram274_checked

def box36647_10_gram264 : Tree 11 := .split 3 0x915495644051 4 6 (-186420925855644) box36647_10_gram265 box36647_10_gram272
private theorem box36647_10_gram264_checked : box36647_10_gram264.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram256_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram264_run box36647_10_gram264_left_eq box36647_10_gram264_right_eq box36647_10_gram265_checked box36647_10_gram272_checked

def box36647_10_gram256 : Tree 11 := .split 6 0xa05285a682a642a6a2655062 4 5 (36117040247763) box36647_10_gram257 box36647_10_gram264
theorem box36647_10_gram256_checked : box36647_10_gram256.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram240_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram256_run box36647_10_gram256_left_eq box36647_10_gram256_right_eq box36647_10_gram257_checked box36647_10_gram264_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
