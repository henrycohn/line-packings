module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_14_gram708_run : box17503_14_gram707_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram707_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram707_left

private def box17503_14_gram708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram707_left 0 0 8 10 (-28069434922940) false).map Grid.toRows)
private def box17503_14_gram708_left : Option (Grid 11) := box17503_14_gram708_leftRows.map Grid.ofRows
private theorem box17503_14_gram708_left_eq : splitChild? row17503Orientation.signs box17503_14_gram707_left 0 0 8 10 (-28069434922940) false = box17503_14_gram708_left := by decide +kernel

private def box17503_14_gram708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram707_left 0 0 8 10 (-28069434922940) true).map Grid.toRows)
private def box17503_14_gram708_right : Option (Grid 11) := box17503_14_gram708_rightRows.map Grid.ofRows
private theorem box17503_14_gram708_right_eq : splitChild? row17503Orientation.signs box17503_14_gram707_left 0 0 8 10 (-28069434922940) true = box17503_14_gram708_right := by decide +kernel

private theorem box17503_14_gram709_run : box17503_14_gram708_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram708_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram708_left

private def box17503_14_gram709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram708_left 0 0 1 8 (176708850399454) false).map Grid.toRows)
private def box17503_14_gram709_left : Option (Grid 11) := box17503_14_gram709_leftRows.map Grid.ofRows
private theorem box17503_14_gram709_left_eq : splitChild? row17503Orientation.signs box17503_14_gram708_left 0 0 1 8 (176708850399454) false = box17503_14_gram709_left := by decide +kernel

private def box17503_14_gram709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram708_left 0 0 1 8 (176708850399454) true).map Grid.toRows)
private def box17503_14_gram709_right : Option (Grid 11) := box17503_14_gram709_rightRows.map Grid.ofRows
private theorem box17503_14_gram709_right_eq : splitChild? row17503Orientation.signs box17503_14_gram708_left 0 0 1 8 (176708850399454) true = box17503_14_gram709_right := by decide +kernel

private def box17503_14_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram709_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_14_gram710_run0 : Option (Grid 11) := box17503_14_gram710_run0Rows.map Grid.ofRows
private theorem box17503_14_gram710_run0_eq : (box17503_14_gram709_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_14_gram710_run0 := by decide +kernel

private theorem box17503_14_gram710_run : box17503_14_gram709_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_14_gram710_run0 :=
  box17503_14_gram710_run0_eq

def box17503_14_gram710 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_14_gram710_checked : box17503_14_gram710.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram709_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram710_run (by decide +kernel)

private def box17503_14_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram709_right.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92121a021a99276728597a491a2a251a92182a021a05187927672859184a97475a184a19781a25182a021a0a1875187918387a175a1a25121a05187a08793849184a08375a184a1a251703184a743a781a7518775a174a1a871a37175a871a881a7a187518787a1745175a871a870a887a5a07375a154a151a8a38787a3518353a8a083a381))).map Grid.toRows)
private def box17503_14_gram711_run0 : Option (Grid 11) := box17503_14_gram711_run0Rows.map Grid.ofRows
private theorem box17503_14_gram711_run0_eq : (box17503_14_gram709_right.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92121a021a99276728597a491a2a251a92182a021a05187927672859184a97475a184a19781a25182a021a0a1875187918387a175a1a25121a05187a08793849184a08375a184a1a251703184a743a781a7518775a174a1a871a37175a871a881a7a187518787a1745175a871a870a887a5a07375a154a151a8a38787a3518353a8a083a381)) = box17503_14_gram711_run0 := by decide +kernel

private def box17503_14_gram711_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram711_run0.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92121a021a99276728597a491a2a251a92182a021a05187927672859184a97475a184a19781a25182a021a0a1875187918387a175a1a25121a05187a08793849184a08375a184a1a251703184a743a781a7518775a174a1a871a37175a871a881a7a187518787a1745175a871a870a887a5a07375a1))).map Grid.toRows)
private def box17503_14_gram711_run8 : Option (Grid 11) := box17503_14_gram711_run8Rows.map Grid.ofRows
private theorem box17503_14_gram711_run8_eq : (box17503_14_gram711_run0.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92121a021a99276728597a491a2a251a92182a021a05187927672859184a97475a184a19781a25182a021a0a1875187918387a175a1a25121a05187a08793849184a08375a184a1a251703184a743a781a7518775a174a1a871a37175a871a881a7a187518787a1745175a871a870a887a5a07375a1)) = box17503_14_gram711_run8 := by decide +kernel

private def box17503_14_gram711_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram711_run8.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92121a021a99276728597a491a2a251a92182a021a05187927672859184a97475a184a19781a25182a021a0a1875187918387a175a1a25121a05187a08793849184a08375a184a1a251703184a743a781a7518775a174a1a871a37175a871a881a7a1875187))).map Grid.toRows)
private def box17503_14_gram711_run16 : Option (Grid 11) := box17503_14_gram711_run16Rows.map Grid.ofRows
private theorem box17503_14_gram711_run16_eq : (box17503_14_gram711_run8.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92121a021a99276728597a491a2a251a92182a021a05187927672859184a97475a184a19781a25182a021a0a1875187918387a175a1a25121a05187a08793849184a08375a184a1a251703184a743a781a7518775a174a1a871a37175a871a881a7a1875187)) = box17503_14_gram711_run16 := by decide +kernel

private def box17503_14_gram711_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram711_run16.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92121a021a99276728597a491a2a251a92182a021a05187927672859184a97475a184a19781a25182a021a0a1875187918387a175a1a25121a05187a08793849184a08375a184a1a251703184a743a781a7518775a1))).map Grid.toRows)
private def box17503_14_gram711_run24 : Option (Grid 11) := box17503_14_gram711_run24Rows.map Grid.ofRows
private theorem box17503_14_gram711_run24_eq : (box17503_14_gram711_run16.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92121a021a99276728597a491a2a251a92182a021a05187927672859184a97475a184a19781a25182a021a0a1875187918387a175a1a25121a05187a08793849184a08375a184a1a251703184a743a781a7518775a1)) = box17503_14_gram711_run24 := by decide +kernel

private def box17503_14_gram711_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram711_run24.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92121a021a99276728597a491a2a251a92182a021a05187927672859184a97475a184a19781a25182a021a0a1875187918387a175a1a25121a05187a08793849184a08375a1))).map Grid.toRows)
private def box17503_14_gram711_run32 : Option (Grid 11) := box17503_14_gram711_run32Rows.map Grid.ofRows
private theorem box17503_14_gram711_run32_eq : (box17503_14_gram711_run24.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92121a021a99276728597a491a2a251a92182a021a05187927672859184a97475a184a19781a25182a021a0a1875187918387a175a1a25121a05187a08793849184a08375a1)) = box17503_14_gram711_run32 := by decide +kernel

private def box17503_14_gram711_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram711_run32.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92121a021a99276728597a491a2a251a92182a021a05187927672859184a97475a184a19781a25182a021a0a1875187918387a175a1))).map Grid.toRows)
private def box17503_14_gram711_run40 : Option (Grid 11) := box17503_14_gram711_run40Rows.map Grid.ofRows
private theorem box17503_14_gram711_run40_eq : (box17503_14_gram711_run32.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92121a021a99276728597a491a2a251a92182a021a05187927672859184a97475a184a19781a25182a021a0a1875187918387a175a1)) = box17503_14_gram711_run40 := by decide +kernel

private def box17503_14_gram711_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram711_run40.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92121a021a99276728597a491a2a251a92182a021a05187927672859184a97475a184a19781))).map Grid.toRows)
private def box17503_14_gram711_run48 : Option (Grid 11) := box17503_14_gram711_run48Rows.map Grid.ofRows
private theorem box17503_14_gram711_run48_eq : (box17503_14_gram711_run40.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92121a021a99276728597a491a2a251a92182a021a05187927672859184a97475a184a19781)) = box17503_14_gram711_run48 := by decide +kernel

private def box17503_14_gram711_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram711_run48.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92121a021a99276728597a491a2a251a92182a021a0))).map Grid.toRows)
private def box17503_14_gram711_run56 : Option (Grid 11) := box17503_14_gram711_run56Rows.map Grid.ofRows
private theorem box17503_14_gram711_run56_eq : (box17503_14_gram711_run48.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92121a021a99276728597a491a2a251a92182a021a0)) = box17503_14_gram711_run56 := by decide +kernel

private def box17503_14_gram711_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram711_run56.bind (run row17503Orientation.signs 7 0x92a1a291a251a941a92121a021a9))).map Grid.toRows)
private def box17503_14_gram711_run64 : Option (Grid 11) := box17503_14_gram711_run64Rows.map Grid.ofRows
private theorem box17503_14_gram711_run64_eq : (box17503_14_gram711_run56.bind (run row17503Orientation.signs 7 0x92a1a291a251a941a92121a021a9)) = box17503_14_gram711_run64 := by decide +kernel

private theorem box17503_14_gram711_run : box17503_14_gram709_right.bind (run row17503Orientation.signs 71 0x92a1a291a251a941a92121a021a99276728597a491a2a251a92182a021a05187927672859184a97475a184a19781a25182a021a0a1875187918387a175a1a25121a05187a08793849184a08375a184a1a251703184a743a781a7518775a174a1a871a37175a871a881a7a187518787a1745175a871a870a887a5a07375a154a151a8a38787a3518353a8a083a381) = box17503_14_gram711_run64 :=
  run_from_eq row17503Orientation.signs 8 63 0x92a1a291a251a941a92121a021a99276728597a491a2a251a92182a021a05187927672859184a97475a184a19781a25182a021a0a1875187918387a175a1a25121a05187a08793849184a08375a184a1a251703184a743a781a7518775a174a1a871a37175a871a881a7a187518787a1745175a871a870a887a5a07375a154a151a8a38787a3518353a8a083a381 box17503_14_gram711_run0_eq (run_from_eq row17503Orientation.signs 8 55 0x92a1a291a251a941a92121a021a99276728597a491a2a251a92182a021a05187927672859184a97475a184a19781a25182a021a0a1875187918387a175a1a25121a05187a08793849184a08375a184a1a251703184a743a781a7518775a174a1a871a37175a871a881a7a187518787a1745175a871a870a887a5a07375a1 box17503_14_gram711_run8_eq (run_from_eq row17503Orientation.signs 8 47 0x92a1a291a251a941a92121a021a99276728597a491a2a251a92182a021a05187927672859184a97475a184a19781a25182a021a0a1875187918387a175a1a25121a05187a08793849184a08375a184a1a251703184a743a781a7518775a174a1a871a37175a871a881a7a1875187 box17503_14_gram711_run16_eq (run_from_eq row17503Orientation.signs 8 39 0x92a1a291a251a941a92121a021a99276728597a491a2a251a92182a021a05187927672859184a97475a184a19781a25182a021a0a1875187918387a175a1a25121a05187a08793849184a08375a184a1a251703184a743a781a7518775a1 box17503_14_gram711_run24_eq (run_from_eq row17503Orientation.signs 8 31 0x92a1a291a251a941a92121a021a99276728597a491a2a251a92182a021a05187927672859184a97475a184a19781a25182a021a0a1875187918387a175a1a25121a05187a08793849184a08375a1 box17503_14_gram711_run32_eq (run_from_eq row17503Orientation.signs 8 23 0x92a1a291a251a941a92121a021a99276728597a491a2a251a92182a021a05187927672859184a97475a184a19781a25182a021a0a1875187918387a175a1 box17503_14_gram711_run40_eq (run_from_eq row17503Orientation.signs 8 15 0x92a1a291a251a941a92121a021a99276728597a491a2a251a92182a021a05187927672859184a97475a184a19781 box17503_14_gram711_run48_eq (run_from_eq row17503Orientation.signs 8 7 0x92a1a291a251a941a92121a021a99276728597a491a2a251a92182a021a0 box17503_14_gram711_run56_eq (box17503_14_gram711_run64_eq))))))))

def box17503_14_gram711 : Tree 11 := .close 71 0x92a1a291a251a941a92121a021a99276728597a491a2a251a92182a021a05187927672859184a97475a184a19781a25182a021a0a1875187918387a175a1a25121a05187a08793849184a08375a184a1a251703184a743a781a7518775a174a1a871a37175a871a881a7a187518787a1745175a871a870a887a5a07375a154a151a8a38787a3518353a8a083a381
private theorem box17503_14_gram711_checked : box17503_14_gram711.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram709_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram711_run (by decide +kernel)

def box17503_14_gram709 : Tree 11 := .split 0 0x0 1 8 (176708850399454) box17503_14_gram710 box17503_14_gram711
private theorem box17503_14_gram709_checked : box17503_14_gram709.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram708_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram709_run box17503_14_gram709_left_eq box17503_14_gram709_right_eq box17503_14_gram710_checked box17503_14_gram711_checked

private def box17503_14_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram708_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_14_gram712_run0 : Option (Grid 11) := box17503_14_gram712_run0Rows.map Grid.ofRows
private theorem box17503_14_gram712_run0_eq : (box17503_14_gram708_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_14_gram712_run0 := by decide +kernel

private theorem box17503_14_gram712_run : box17503_14_gram708_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_14_gram712_run0 :=
  box17503_14_gram712_run0_eq

def box17503_14_gram712 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_14_gram712_checked : box17503_14_gram712.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram708_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram712_run (by decide +kernel)

def box17503_14_gram708 : Tree 11 := .split 0 0x0 8 10 (-28069434922940) box17503_14_gram709 box17503_14_gram712
theorem box17503_14_gram708_checked : box17503_14_gram708.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram707_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram708_run box17503_14_gram708_left_eq box17503_14_gram708_right_eq box17503_14_gram709_checked box17503_14_gram712_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
