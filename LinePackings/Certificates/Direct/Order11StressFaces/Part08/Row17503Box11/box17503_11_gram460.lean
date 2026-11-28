module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_11_gram460_run : box17503_11_gram459_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram459_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram459_left

private def box17503_11_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram459_left 0 0 8 10 (-49660330265027) false).map Grid.toRows)
private def box17503_11_gram460_left : Option (Grid 11) := box17503_11_gram460_leftRows.map Grid.ofRows
private theorem box17503_11_gram460_left_eq : splitChild? row17503Orientation.signs box17503_11_gram459_left 0 0 8 10 (-49660330265027) false = box17503_11_gram460_left := by decide +kernel

private def box17503_11_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram459_left 0 0 8 10 (-49660330265027) true).map Grid.toRows)
private def box17503_11_gram460_right : Option (Grid 11) := box17503_11_gram460_rightRows.map Grid.ofRows
private theorem box17503_11_gram460_right_eq : splitChild? row17503Orientation.signs box17503_11_gram459_left 0 0 8 10 (-49660330265027) true = box17503_11_gram460_right := by decide +kernel

private theorem box17503_11_gram461_run : box17503_11_gram460_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram460_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram460_left

private def box17503_11_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram460_left 0 0 1 8 (150940375035785) false).map Grid.toRows)
private def box17503_11_gram461_left : Option (Grid 11) := box17503_11_gram461_leftRows.map Grid.ofRows
private theorem box17503_11_gram461_left_eq : splitChild? row17503Orientation.signs box17503_11_gram460_left 0 0 1 8 (150940375035785) false = box17503_11_gram461_left := by decide +kernel

private def box17503_11_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram460_left 0 0 1 8 (150940375035785) true).map Grid.toRows)
private def box17503_11_gram461_right : Option (Grid 11) := box17503_11_gram461_rightRows.map Grid.ofRows
private theorem box17503_11_gram461_right_eq : splitChild? row17503Orientation.signs box17503_11_gram460_left 0 0 1 8 (150940375035785) true = box17503_11_gram461_right := by decide +kernel

private def box17503_11_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram461_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_11_gram462_run0 : Option (Grid 11) := box17503_11_gram462_run0Rows.map Grid.ofRows
private theorem box17503_11_gram462_run0_eq : (box17503_11_gram461_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_11_gram462_run0 := by decide +kernel

private theorem box17503_11_gram462_run : box17503_11_gram461_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_11_gram462_run0 :=
  box17503_11_gram462_run0_eq

def box17503_11_gram462 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_11_gram462_checked : box17503_11_gram462.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram461_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram462_run (by decide +kernel)

private theorem box17503_11_gram463_run : box17503_11_gram461_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram461_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram461_right

private def box17503_11_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram461_right 0 0 1 10 (24707699522148) false).map Grid.toRows)
private def box17503_11_gram463_left : Option (Grid 11) := box17503_11_gram463_leftRows.map Grid.ofRows
private theorem box17503_11_gram463_left_eq : splitChild? row17503Orientation.signs box17503_11_gram461_right 0 0 1 10 (24707699522148) false = box17503_11_gram463_left := by decide +kernel

private def box17503_11_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram461_right 0 0 1 10 (24707699522148) true).map Grid.toRows)
private def box17503_11_gram463_right : Option (Grid 11) := box17503_11_gram463_rightRows.map Grid.ofRows
private theorem box17503_11_gram463_right_eq : splitChild? row17503Orientation.signs box17503_11_gram461_right 0 0 1 10 (24707699522148) true = box17503_11_gram463_right := by decide +kernel

private theorem box17503_11_gram464_run : box17503_11_gram463_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram463_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram463_left

private def box17503_11_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram463_left 0 0 8 10 (-74612961007905) false).map Grid.toRows)
private def box17503_11_gram464_left : Option (Grid 11) := box17503_11_gram464_leftRows.map Grid.ofRows
private theorem box17503_11_gram464_left_eq : splitChild? row17503Orientation.signs box17503_11_gram463_left 0 0 8 10 (-74612961007905) false = box17503_11_gram464_left := by decide +kernel

private def box17503_11_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram463_left 0 0 8 10 (-74612961007905) true).map Grid.toRows)
private def box17503_11_gram464_right : Option (Grid 11) := box17503_11_gram464_rightRows.map Grid.ofRows
private theorem box17503_11_gram464_right_eq : splitChild? row17503Orientation.signs box17503_11_gram463_left 0 0 8 10 (-74612961007905) true = box17503_11_gram464_right := by decide +kernel

private def box17503_11_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram464_left.bind (run row17503Orientation.signs 8 0x729692767285978475a184a174a197817481a87184318270723091a871a851a881a7a1875187708387a1a871873175a871a881a787a3a381))).map Grid.toRows)
private def box17503_11_gram465_run0 : Option (Grid 11) := box17503_11_gram465_run0Rows.map Grid.ofRows
private theorem box17503_11_gram465_run0_eq : (box17503_11_gram464_left.bind (run row17503Orientation.signs 8 0x729692767285978475a184a174a197817481a87184318270723091a871a851a881a7a1875187708387a1a871873175a871a881a787a3a381)) = box17503_11_gram465_run0 := by decide +kernel

private def box17503_11_gram465_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram465_run0.bind (run row17503Orientation.signs 8 0x729692767285978475a184a174a197817481a87184318270723091a871a851a881a7a18751877083))).map Grid.toRows)
private def box17503_11_gram465_run8 : Option (Grid 11) := box17503_11_gram465_run8Rows.map Grid.ofRows
private theorem box17503_11_gram465_run8_eq : (box17503_11_gram465_run0.bind (run row17503Orientation.signs 8 0x729692767285978475a184a174a197817481a87184318270723091a871a851a881a7a18751877083)) = box17503_11_gram465_run8 := by decide +kernel

private def box17503_11_gram465_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram465_run8.bind (run row17503Orientation.signs 8 0x729692767285978475a184a174a197817481a87184318270))).map Grid.toRows)
private def box17503_11_gram465_run16 : Option (Grid 11) := box17503_11_gram465_run16Rows.map Grid.ofRows
private theorem box17503_11_gram465_run16_eq : (box17503_11_gram465_run8.bind (run row17503Orientation.signs 8 0x729692767285978475a184a174a197817481a87184318270)) = box17503_11_gram465_run16 := by decide +kernel

private def box17503_11_gram465_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram465_run16.bind (run row17503Orientation.signs 4 0x7296927672859784))).map Grid.toRows)
private def box17503_11_gram465_run24 : Option (Grid 11) := box17503_11_gram465_run24Rows.map Grid.ofRows
private theorem box17503_11_gram465_run24_eq : (box17503_11_gram465_run16.bind (run row17503Orientation.signs 4 0x7296927672859784)) = box17503_11_gram465_run24 := by decide +kernel

private theorem box17503_11_gram465_run : box17503_11_gram464_left.bind (run row17503Orientation.signs 28 0x729692767285978475a184a174a197817481a87184318270723091a871a851a881a7a1875187708387a1a871873175a871a881a787a3a381) = box17503_11_gram465_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x729692767285978475a184a174a197817481a87184318270723091a871a851a881a7a1875187708387a1a871873175a871a881a787a3a381 box17503_11_gram465_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x729692767285978475a184a174a197817481a87184318270723091a871a851a881a7a18751877083 box17503_11_gram465_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x729692767285978475a184a174a197817481a87184318270 box17503_11_gram465_run16_eq (box17503_11_gram465_run24_eq)))

def box17503_11_gram465 : Tree 11 := .close 28 0x729692767285978475a184a174a197817481a87184318270723091a871a851a881a7a1875187708387a1a871873175a871a881a787a3a381
private theorem box17503_11_gram465_checked : box17503_11_gram465.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram464_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram465_run (by decide +kernel)

private def box17503_11_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram464_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_11_gram466_run0 : Option (Grid 11) := box17503_11_gram466_run0Rows.map Grid.ofRows
private theorem box17503_11_gram466_run0_eq : (box17503_11_gram464_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_11_gram466_run0 := by decide +kernel

private theorem box17503_11_gram466_run : box17503_11_gram464_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_11_gram466_run0 :=
  box17503_11_gram466_run0_eq

def box17503_11_gram466 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_11_gram466_checked : box17503_11_gram466.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram464_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram466_run (by decide +kernel)

def box17503_11_gram464 : Tree 11 := .split 0 0x0 8 10 (-74612961007905) box17503_11_gram465 box17503_11_gram466
private theorem box17503_11_gram464_checked : box17503_11_gram464.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram463_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram464_run box17503_11_gram464_left_eq box17503_11_gram464_right_eq box17503_11_gram465_checked box17503_11_gram466_checked

private theorem box17503_11_gram467_run : box17503_11_gram463_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram463_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram463_right

private def box17503_11_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram463_right 0 0 8 10 (-74612961007905) false).map Grid.toRows)
private def box17503_11_gram467_left : Option (Grid 11) := box17503_11_gram467_leftRows.map Grid.ofRows
private theorem box17503_11_gram467_left_eq : splitChild? row17503Orientation.signs box17503_11_gram463_right 0 0 8 10 (-74612961007905) false = box17503_11_gram467_left := by decide +kernel

private def box17503_11_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram463_right 0 0 8 10 (-74612961007905) true).map Grid.toRows)
private def box17503_11_gram467_right : Option (Grid 11) := box17503_11_gram467_rightRows.map Grid.ofRows
private theorem box17503_11_gram467_right_eq : splitChild? row17503Orientation.signs box17503_11_gram463_right 0 0 8 10 (-74612961007905) true = box17503_11_gram467_right := by decide +kernel

private def box17503_11_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram467_left.bind (run row17503Orientation.signs 2 0x53a8a381))).map Grid.toRows)
private def box17503_11_gram468_run0 : Option (Grid 11) := box17503_11_gram468_run0Rows.map Grid.ofRows
private theorem box17503_11_gram468_run0_eq : (box17503_11_gram467_left.bind (run row17503Orientation.signs 2 0x53a8a381)) = box17503_11_gram468_run0 := by decide +kernel

private theorem box17503_11_gram468_run : box17503_11_gram467_left.bind (run row17503Orientation.signs 2 0x53a8a381) = box17503_11_gram468_run0 :=
  box17503_11_gram468_run0_eq

private def box17503_11_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram468_run0 0 0 1 8 (175158244879040) false).map Grid.toRows)
private def box17503_11_gram468_left : Option (Grid 11) := box17503_11_gram468_leftRows.map Grid.ofRows
private theorem box17503_11_gram468_left_eq : splitChild? row17503Orientation.signs box17503_11_gram468_run0 0 0 1 8 (175158244879040) false = box17503_11_gram468_left := by decide +kernel

private def box17503_11_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram468_run0 0 0 1 8 (175158244879040) true).map Grid.toRows)
private def box17503_11_gram468_right : Option (Grid 11) := box17503_11_gram468_rightRows.map Grid.ofRows
private theorem box17503_11_gram468_right_eq : splitChild? row17503Orientation.signs box17503_11_gram468_run0 0 0 1 8 (175158244879040) true = box17503_11_gram468_right := by decide +kernel

private def box17503_11_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram468_left.bind (run row17503Orientation.signs 8 0x976292a172a19781a251a92121a0a980a1875187a08792769076a2857285607387a175a182a19781a871a2519041873180317031403171a851a870a881a787a391835183a083a38193814381a081))).map Grid.toRows)
private def box17503_11_gram469_run0 : Option (Grid 11) := box17503_11_gram469_run0Rows.map Grid.ofRows
private theorem box17503_11_gram469_run0_eq : (box17503_11_gram468_left.bind (run row17503Orientation.signs 8 0x976292a172a19781a251a92121a0a980a1875187a08792769076a2857285607387a175a182a19781a871a2519041873180317031403171a851a870a881a787a391835183a083a38193814381a081)) = box17503_11_gram469_run0 := by decide +kernel

private def box17503_11_gram469_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram469_run0.bind (run row17503Orientation.signs 8 0x976292a172a19781a251a92121a0a980a1875187a08792769076a2857285607387a175a182a19781a871a2519041873180317031403171a851a870a881a7))).map Grid.toRows)
private def box17503_11_gram469_run8 : Option (Grid 11) := box17503_11_gram469_run8Rows.map Grid.ofRows
private theorem box17503_11_gram469_run8_eq : (box17503_11_gram469_run0.bind (run row17503Orientation.signs 8 0x976292a172a19781a251a92121a0a980a1875187a08792769076a2857285607387a175a182a19781a871a2519041873180317031403171a851a870a881a7)) = box17503_11_gram469_run8 := by decide +kernel

private def box17503_11_gram469_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram469_run8.bind (run row17503Orientation.signs 8 0x976292a172a19781a251a92121a0a980a1875187a08792769076a2857285607387a175a182a19781a871a2519041))).map Grid.toRows)
private def box17503_11_gram469_run16 : Option (Grid 11) := box17503_11_gram469_run16Rows.map Grid.ofRows
private theorem box17503_11_gram469_run16_eq : (box17503_11_gram469_run8.bind (run row17503Orientation.signs 8 0x976292a172a19781a251a92121a0a980a1875187a08792769076a2857285607387a175a182a19781a871a2519041)) = box17503_11_gram469_run16 := by decide +kernel

private def box17503_11_gram469_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram469_run16.bind (run row17503Orientation.signs 8 0x976292a172a19781a251a92121a0a980a1875187a08792769076a2857285))).map Grid.toRows)
private def box17503_11_gram469_run24 : Option (Grid 11) := box17503_11_gram469_run24Rows.map Grid.ofRows
private theorem box17503_11_gram469_run24_eq : (box17503_11_gram469_run16.bind (run row17503Orientation.signs 8 0x976292a172a19781a251a92121a0a980a1875187a08792769076a2857285)) = box17503_11_gram469_run24 := by decide +kernel

private def box17503_11_gram469_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram469_run24.bind (run row17503Orientation.signs 7 0x976292a172a19781a251a92121a0))).map Grid.toRows)
private def box17503_11_gram469_run32 : Option (Grid 11) := box17503_11_gram469_run32Rows.map Grid.ofRows
private theorem box17503_11_gram469_run32_eq : (box17503_11_gram469_run24.bind (run row17503Orientation.signs 7 0x976292a172a19781a251a92121a0)) = box17503_11_gram469_run32 := by decide +kernel

private theorem box17503_11_gram469_run : box17503_11_gram468_left.bind (run row17503Orientation.signs 39 0x976292a172a19781a251a92121a0a980a1875187a08792769076a2857285607387a175a182a19781a871a2519041873180317031403171a851a870a881a787a391835183a083a38193814381a081) = box17503_11_gram469_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x976292a172a19781a251a92121a0a980a1875187a08792769076a2857285607387a175a182a19781a871a2519041873180317031403171a851a870a881a787a391835183a083a38193814381a081 box17503_11_gram469_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x976292a172a19781a251a92121a0a980a1875187a08792769076a2857285607387a175a182a19781a871a2519041873180317031403171a851a870a881a7 box17503_11_gram469_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x976292a172a19781a251a92121a0a980a1875187a08792769076a2857285607387a175a182a19781a871a2519041 box17503_11_gram469_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x976292a172a19781a251a92121a0a980a1875187a08792769076a2857285 box17503_11_gram469_run24_eq (box17503_11_gram469_run32_eq))))

def box17503_11_gram469 : Tree 11 := .close 39 0x976292a172a19781a251a92121a0a980a1875187a08792769076a2857285607387a175a182a19781a871a2519041873180317031403171a851a870a881a787a391835183a083a38193814381a081
private theorem box17503_11_gram469_checked : box17503_11_gram469.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram468_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram469_run (by decide +kernel)

private def box17503_11_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram468_right.bind (run row17503Orientation.signs 8 0x927697629781924191a242a1a25121a0a9809276a25172514251904121a05187918375a154a1a25121a0518775a140a1a25151a85187a087708387a1a08175a887a3a083a3818031))).map Grid.toRows)
private def box17503_11_gram470_run0 : Option (Grid 11) := box17503_11_gram470_run0Rows.map Grid.ofRows
private theorem box17503_11_gram470_run0_eq : (box17503_11_gram468_right.bind (run row17503Orientation.signs 8 0x927697629781924191a242a1a25121a0a9809276a25172514251904121a05187918375a154a1a25121a0518775a140a1a25151a85187a087708387a1a08175a887a3a083a3818031)) = box17503_11_gram470_run0 := by decide +kernel

private def box17503_11_gram470_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram470_run0.bind (run row17503Orientation.signs 8 0x927697629781924191a242a1a25121a0a9809276a25172514251904121a05187918375a154a1a25121a0518775a140a1a25151a85187a087))).map Grid.toRows)
private def box17503_11_gram470_run8 : Option (Grid 11) := box17503_11_gram470_run8Rows.map Grid.ofRows
private theorem box17503_11_gram470_run8_eq : (box17503_11_gram470_run0.bind (run row17503Orientation.signs 8 0x927697629781924191a242a1a25121a0a9809276a25172514251904121a05187918375a154a1a25121a0518775a140a1a25151a85187a087)) = box17503_11_gram470_run8 := by decide +kernel

private def box17503_11_gram470_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram470_run8.bind (run row17503Orientation.signs 8 0x927697629781924191a242a1a25121a0a9809276a25172514251904121a05187918375a154a1a251))).map Grid.toRows)
private def box17503_11_gram470_run16 : Option (Grid 11) := box17503_11_gram470_run16Rows.map Grid.ofRows
private theorem box17503_11_gram470_run16_eq : (box17503_11_gram470_run8.bind (run row17503Orientation.signs 8 0x927697629781924191a242a1a25121a0a9809276a25172514251904121a05187918375a154a1a251)) = box17503_11_gram470_run16 := by decide +kernel

private def box17503_11_gram470_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram470_run16.bind (run row17503Orientation.signs 8 0x927697629781924191a242a1a25121a0a9809276a2517251))).map Grid.toRows)
private def box17503_11_gram470_run24 : Option (Grid 11) := box17503_11_gram470_run24Rows.map Grid.ofRows
private theorem box17503_11_gram470_run24_eq : (box17503_11_gram470_run16.bind (run row17503Orientation.signs 8 0x927697629781924191a242a1a25121a0a9809276a2517251)) = box17503_11_gram470_run24 := by decide +kernel

private def box17503_11_gram470_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram470_run24.bind (run row17503Orientation.signs 4 0x9276976297819241))).map Grid.toRows)
private def box17503_11_gram470_run32 : Option (Grid 11) := box17503_11_gram470_run32Rows.map Grid.ofRows
private theorem box17503_11_gram470_run32_eq : (box17503_11_gram470_run24.bind (run row17503Orientation.signs 4 0x9276976297819241)) = box17503_11_gram470_run32 := by decide +kernel

private theorem box17503_11_gram470_run : box17503_11_gram468_right.bind (run row17503Orientation.signs 36 0x927697629781924191a242a1a25121a0a9809276a25172514251904121a05187918375a154a1a25121a0518775a140a1a25151a85187a087708387a1a08175a887a3a083a3818031) = box17503_11_gram470_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x927697629781924191a242a1a25121a0a9809276a25172514251904121a05187918375a154a1a25121a0518775a140a1a25151a85187a087708387a1a08175a887a3a083a3818031 box17503_11_gram470_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x927697629781924191a242a1a25121a0a9809276a25172514251904121a05187918375a154a1a25121a0518775a140a1a25151a85187a087 box17503_11_gram470_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x927697629781924191a242a1a25121a0a9809276a25172514251904121a05187918375a154a1a251 box17503_11_gram470_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x927697629781924191a242a1a25121a0a9809276a2517251 box17503_11_gram470_run24_eq (box17503_11_gram470_run32_eq))))

def box17503_11_gram470 : Tree 11 := .close 36 0x927697629781924191a242a1a25121a0a9809276a25172514251904121a05187918375a154a1a25121a0518775a140a1a25151a85187a087708387a1a08175a887a3a083a3818031
private theorem box17503_11_gram470_checked : box17503_11_gram470.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram468_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram470_run (by decide +kernel)

def box17503_11_gram468 : Tree 11 := .split 2 0x53a8a381 1 8 (175158244879040) box17503_11_gram469 box17503_11_gram470
private theorem box17503_11_gram468_checked : box17503_11_gram468.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram467_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram468_run box17503_11_gram468_left_eq box17503_11_gram468_right_eq box17503_11_gram469_checked box17503_11_gram470_checked

private def box17503_11_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram467_right.bind (run row17503Orientation.signs 8 0x9276978592857285957475a174a154a1978174518270723071a851a881a7a187518791837083817387a175a151a881a7518787a575a154a1518353a851a8a381))).map Grid.toRows)
private def box17503_11_gram471_run0 : Option (Grid 11) := box17503_11_gram471_run0Rows.map Grid.ofRows
private theorem box17503_11_gram471_run0_eq : (box17503_11_gram467_right.bind (run row17503Orientation.signs 8 0x9276978592857285957475a174a154a1978174518270723071a851a881a7a187518791837083817387a175a151a881a7518787a575a154a1518353a851a8a381)) = box17503_11_gram471_run0 := by decide +kernel

private def box17503_11_gram471_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram471_run0.bind (run row17503Orientation.signs 8 0x9276978592857285957475a174a154a1978174518270723071a851a881a7a187518791837083817387a175a151a881a7))).map Grid.toRows)
private def box17503_11_gram471_run8 : Option (Grid 11) := box17503_11_gram471_run8Rows.map Grid.ofRows
private theorem box17503_11_gram471_run8_eq : (box17503_11_gram471_run0.bind (run row17503Orientation.signs 8 0x9276978592857285957475a174a154a1978174518270723071a851a881a7a187518791837083817387a175a151a881a7)) = box17503_11_gram471_run8 := by decide +kernel

private def box17503_11_gram471_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram471_run8.bind (run row17503Orientation.signs 8 0x9276978592857285957475a174a154a1978174518270723071a851a881a7a187))).map Grid.toRows)
private def box17503_11_gram471_run16 : Option (Grid 11) := box17503_11_gram471_run16Rows.map Grid.ofRows
private theorem box17503_11_gram471_run16_eq : (box17503_11_gram471_run8.bind (run row17503Orientation.signs 8 0x9276978592857285957475a174a154a1978174518270723071a851a881a7a187)) = box17503_11_gram471_run16 := by decide +kernel

private def box17503_11_gram471_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram471_run16.bind (run row17503Orientation.signs 8 0x9276978592857285957475a174a154a1))).map Grid.toRows)
private def box17503_11_gram471_run24 : Option (Grid 11) := box17503_11_gram471_run24Rows.map Grid.ofRows
private theorem box17503_11_gram471_run24_eq : (box17503_11_gram471_run16.bind (run row17503Orientation.signs 8 0x9276978592857285957475a174a154a1)) = box17503_11_gram471_run24 := by decide +kernel

private theorem box17503_11_gram471_run : box17503_11_gram467_right.bind (run row17503Orientation.signs 32 0x9276978592857285957475a174a154a1978174518270723071a851a881a7a187518791837083817387a175a151a881a7518787a575a154a1518353a851a8a381) = box17503_11_gram471_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x9276978592857285957475a174a154a1978174518270723071a851a881a7a187518791837083817387a175a151a881a7518787a575a154a1518353a851a8a381 box17503_11_gram471_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x9276978592857285957475a174a154a1978174518270723071a851a881a7a187518791837083817387a175a151a881a7 box17503_11_gram471_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x9276978592857285957475a174a154a1978174518270723071a851a881a7a187 box17503_11_gram471_run16_eq (box17503_11_gram471_run24_eq)))

def box17503_11_gram471 : Tree 11 := .close 32 0x9276978592857285957475a174a154a1978174518270723071a851a881a7a187518791837083817387a175a151a881a7518787a575a154a1518353a851a8a381
private theorem box17503_11_gram471_checked : box17503_11_gram471.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram467_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram471_run (by decide +kernel)

def box17503_11_gram467 : Tree 11 := .split 0 0x0 8 10 (-74612961007905) box17503_11_gram468 box17503_11_gram471
private theorem box17503_11_gram467_checked : box17503_11_gram467.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram463_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram467_run box17503_11_gram467_left_eq box17503_11_gram467_right_eq box17503_11_gram468_checked box17503_11_gram471_checked

def box17503_11_gram463 : Tree 11 := .split 0 0x0 1 10 (24707699522148) box17503_11_gram464 box17503_11_gram467
private theorem box17503_11_gram463_checked : box17503_11_gram463.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram461_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram463_run box17503_11_gram463_left_eq box17503_11_gram463_right_eq box17503_11_gram464_checked box17503_11_gram467_checked

def box17503_11_gram461 : Tree 11 := .split 0 0x0 1 8 (150940375035785) box17503_11_gram462 box17503_11_gram463
private theorem box17503_11_gram461_checked : box17503_11_gram461.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram460_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram461_run box17503_11_gram461_left_eq box17503_11_gram461_right_eq box17503_11_gram462_checked box17503_11_gram463_checked

private def box17503_11_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram460_right.bind (run row17503Orientation.signs 7 0xa873a381a831a38787a3a38787a1))).map Grid.toRows)
private def box17503_11_gram472_run0 : Option (Grid 11) := box17503_11_gram472_run0Rows.map Grid.ofRows
private theorem box17503_11_gram472_run0_eq : (box17503_11_gram460_right.bind (run row17503Orientation.signs 7 0xa873a381a831a38787a3a38787a1)) = box17503_11_gram472_run0 := by decide +kernel

private theorem box17503_11_gram472_run : box17503_11_gram460_right.bind (run row17503Orientation.signs 7 0xa873a381a831a38787a3a38787a1) = box17503_11_gram472_run0 :=
  box17503_11_gram472_run0_eq

def box17503_11_gram472 : Tree 11 := .close 7 0xa873a381a831a38787a3a38787a1
private theorem box17503_11_gram472_checked : box17503_11_gram472.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram460_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram472_run (by decide +kernel)

def box17503_11_gram460 : Tree 11 := .split 0 0x0 8 10 (-49660330265027) box17503_11_gram461 box17503_11_gram472
theorem box17503_11_gram460_checked : box17503_11_gram460.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram459_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram460_run box17503_11_gram460_left_eq box17503_11_gram460_right_eq box17503_11_gram461_checked box17503_11_gram472_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
