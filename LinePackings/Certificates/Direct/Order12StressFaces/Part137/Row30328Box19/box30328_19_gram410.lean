module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

/-! # Gram checks for row 30328 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_19_gram410_run : box30328_19_gram409_left.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram409_left :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram409_left

private def box30328_19_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram409_left 0 0 0 7 (138624396537688) false).map Grid.toRows)
private def box30328_19_gram410_left : Option (Grid 12) := box30328_19_gram410_leftRows.map Grid.ofRows
private theorem box30328_19_gram410_left_eq : splitChild? row30328Orientation.signs box30328_19_gram409_left 0 0 0 7 (138624396537688) false = box30328_19_gram410_left := by decide +kernel

private def box30328_19_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram409_left 0 0 0 7 (138624396537688) true).map Grid.toRows)
private def box30328_19_gram410_right : Option (Grid 12) := box30328_19_gram410_rightRows.map Grid.ofRows
private theorem box30328_19_gram410_right_eq : splitChild? row30328Orientation.signs box30328_19_gram409_left 0 0 0 7 (138624396537688) true = box30328_19_gram410_right := by decide +kernel

private theorem box30328_19_gram411_run : box30328_19_gram410_left.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram410_left :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram410_left

private def box30328_19_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram410_left 0 0 5 7 (-143714477694947) false).map Grid.toRows)
private def box30328_19_gram411_left : Option (Grid 12) := box30328_19_gram411_leftRows.map Grid.ofRows
private theorem box30328_19_gram411_left_eq : splitChild? row30328Orientation.signs box30328_19_gram410_left 0 0 5 7 (-143714477694947) false = box30328_19_gram411_left := by decide +kernel

private def box30328_19_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram410_left 0 0 5 7 (-143714477694947) true).map Grid.toRows)
private def box30328_19_gram411_right : Option (Grid 12) := box30328_19_gram411_rightRows.map Grid.ofRows
private theorem box30328_19_gram411_right_eq : splitChild? row30328Orientation.signs box30328_19_gram410_left 0 0 5 7 (-143714477694947) true = box30328_19_gram411_right := by decide +kernel

private def box30328_19_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram411_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_19_gram412_run0 : Option (Grid 12) := box30328_19_gram412_run0Rows.map Grid.ofRows
private theorem box30328_19_gram412_run0_eq : (box30328_19_gram411_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75)) = box30328_19_gram412_run0 := by decide +kernel

private theorem box30328_19_gram412_run : box30328_19_gram411_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75) = box30328_19_gram412_run0 :=
  box30328_19_gram412_run0_eq

private def box30328_19_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram412_run0 0 0 0 5 (127148088925996) false).map Grid.toRows)
private def box30328_19_gram412_left : Option (Grid 12) := box30328_19_gram412_leftRows.map Grid.ofRows
private theorem box30328_19_gram412_left_eq : splitChild? row30328Orientation.signs box30328_19_gram412_run0 0 0 0 5 (127148088925996) false = box30328_19_gram412_left := by decide +kernel

private def box30328_19_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram412_run0 0 0 0 5 (127148088925996) true).map Grid.toRows)
private def box30328_19_gram412_right : Option (Grid 12) := box30328_19_gram412_rightRows.map Grid.ofRows
private theorem box30328_19_gram412_right_eq : splitChild? row30328Orientation.signs box30328_19_gram412_run0 0 0 0 5 (127148088925996) true = box30328_19_gram412_right := by decide +kernel

private def box30328_19_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram412_left.bind (run row30328Orientation.signs 5 0x72a03120a0b5b0522150))).map Grid.toRows)
private def box30328_19_gram413_run0 : Option (Grid 12) := box30328_19_gram413_run0Rows.map Grid.ofRows
private theorem box30328_19_gram413_run0_eq : (box30328_19_gram412_left.bind (run row30328Orientation.signs 5 0x72a03120a0b5b0522150)) = box30328_19_gram413_run0 := by decide +kernel

private theorem box30328_19_gram413_run : box30328_19_gram412_left.bind (run row30328Orientation.signs 5 0x72a03120a0b5b0522150) = box30328_19_gram413_run0 :=
  box30328_19_gram413_run0_eq

private def box30328_19_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram413_run0 0 0 0 7 (127148088925996) false).map Grid.toRows)
private def box30328_19_gram413_left : Option (Grid 12) := box30328_19_gram413_leftRows.map Grid.ofRows
private theorem box30328_19_gram413_left_eq : splitChild? row30328Orientation.signs box30328_19_gram413_run0 0 0 0 7 (127148088925996) false = box30328_19_gram413_left := by decide +kernel

private def box30328_19_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram413_run0 0 0 0 7 (127148088925996) true).map Grid.toRows)
private def box30328_19_gram413_right : Option (Grid 12) := box30328_19_gram413_rightRows.map Grid.ofRows
private theorem box30328_19_gram413_right_eq : splitChild? row30328Orientation.signs box30328_19_gram413_run0 0 0 0 7 (127148088925996) true = box30328_19_gram413_right := by decide +kernel

private def box30328_19_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram413_left.bind (run row30328Orientation.signs 31 0x327676b572b56385b26565838653637265b05320b210321063b853b7b07331708650b310657231726072b052b271b07132707210b0a771a5a17272a07120))).map Grid.toRows)
private def box30328_19_gram414_run0 : Option (Grid 12) := box30328_19_gram414_run0Rows.map Grid.ofRows
private theorem box30328_19_gram414_run0_eq : (box30328_19_gram413_left.bind (run row30328Orientation.signs 31 0x327676b572b56385b26565838653637265b05320b210321063b853b7b07331708650b310657231726072b052b271b07132707210b0a771a5a17272a07120)) = box30328_19_gram414_run0 := by decide +kernel

private theorem box30328_19_gram414_run : box30328_19_gram413_left.bind (run row30328Orientation.signs 31 0x327676b572b56385b26565838653637265b05320b210321063b853b7b07331708650b310657231726072b052b271b07132707210b0a771a5a17272a07120) = box30328_19_gram414_run0 :=
  box30328_19_gram414_run0_eq

def box30328_19_gram414 : Tree 12 := .close 31 0x327676b572b56385b26565838653637265b05320b210321063b853b7b07331708650b310657231726072b052b271b07132707210b0a771a5a17272a07120
private theorem box30328_19_gram414_checked : box30328_19_gram414.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram413_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram414_run (by decide +kernel)

private def box30328_19_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram413_right.bind (run row30328Orientation.signs 32 0x82b6b265658386538253637265b082305320b210321063b853b7b07331726072b052b271b3a072a032a08650b1a571a5a175b0736572a372a172a0726072b052b271b3a072a0a3707120b0a5a073a07232707230))).map Grid.toRows)
private def box30328_19_gram415_run0 : Option (Grid 12) := box30328_19_gram415_run0Rows.map Grid.ofRows
private theorem box30328_19_gram415_run0_eq : (box30328_19_gram413_right.bind (run row30328Orientation.signs 32 0x82b6b265658386538253637265b082305320b210321063b853b7b07331726072b052b271b3a072a032a08650b1a571a5a175b0736572a372a172a0726072b052b271b3a072a0a3707120b0a5a073a07232707230)) = box30328_19_gram415_run0 := by decide +kernel

private def box30328_19_gram415_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram415_run0.bind (run row30328Orientation.signs 10 0x82b6b265658386538253637265b082305320b210))).map Grid.toRows)
private def box30328_19_gram415_run32 : Option (Grid 12) := box30328_19_gram415_run32Rows.map Grid.ofRows
private theorem box30328_19_gram415_run32_eq : (box30328_19_gram415_run0.bind (run row30328Orientation.signs 10 0x82b6b265658386538253637265b082305320b210)) = box30328_19_gram415_run32 := by decide +kernel

private theorem box30328_19_gram415_run : box30328_19_gram413_right.bind (run row30328Orientation.signs 42 0x82b6b265658386538253637265b082305320b210321063b853b7b07331726072b052b271b3a072a032a08650b1a571a5a175b0736572a372a172a0726072b052b271b3a072a0a3707120b0a5a073a07232707230) = box30328_19_gram415_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x82b6b265658386538253637265b082305320b210321063b853b7b07331726072b052b271b3a072a032a08650b1a571a5a175b0736572a372a172a0726072b052b271b3a072a0a3707120b0a5a073a07232707230 box30328_19_gram415_run0_eq (box30328_19_gram415_run32_eq)

def box30328_19_gram415 : Tree 12 := .close 42 0x82b6b265658386538253637265b082305320b210321063b853b7b07331726072b052b271b3a072a032a08650b1a571a5a175b0736572a372a172a0726072b052b271b3a072a0a3707120b0a5a073a07232707230
private theorem box30328_19_gram415_checked : box30328_19_gram415.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram413_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram415_run (by decide +kernel)

def box30328_19_gram413 : Tree 12 := .split 5 0x72a03120a0b5b0522150 0 7 (127148088925996) box30328_19_gram414 box30328_19_gram415
private theorem box30328_19_gram413_checked : box30328_19_gram413.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram412_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram413_run box30328_19_gram413_left_eq box30328_19_gram413_right_eq box30328_19_gram414_checked box30328_19_gram415_checked

private def box30328_19_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram412_right.bind (run row30328Orientation.signs 4 0x3120a0b5b0522150))).map Grid.toRows)
private def box30328_19_gram416_run0 : Option (Grid 12) := box30328_19_gram416_run0Rows.map Grid.ofRows
private theorem box30328_19_gram416_run0_eq : (box30328_19_gram412_right.bind (run row30328Orientation.signs 4 0x3120a0b5b0522150)) = box30328_19_gram416_run0 := by decide +kernel

private theorem box30328_19_gram416_run : box30328_19_gram412_right.bind (run row30328Orientation.signs 4 0x3120a0b5b0522150) = box30328_19_gram416_run0 :=
  box30328_19_gram416_run0_eq

private def box30328_19_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram416_run0 0 0 0 7 (127148088925996) false).map Grid.toRows)
private def box30328_19_gram416_left : Option (Grid 12) := box30328_19_gram416_leftRows.map Grid.ofRows
private theorem box30328_19_gram416_left_eq : splitChild? row30328Orientation.signs box30328_19_gram416_run0 0 0 0 7 (127148088925996) false = box30328_19_gram416_left := by decide +kernel

private def box30328_19_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram416_run0 0 0 0 7 (127148088925996) true).map Grid.toRows)
private def box30328_19_gram416_right : Option (Grid 12) := box30328_19_gram416_rightRows.map Grid.ofRows
private theorem box30328_19_gram416_right_eq : splitChild? row30328Orientation.signs box30328_19_gram416_run0 0 0 0 7 (127148088925996) true = box30328_19_gram416_right := by decide +kernel

private def box30328_19_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram416_left.bind (run row30328Orientation.signs 32 0x76838762873286a072a063b882b687a3b273a853a3726372a07272a08650a8b780738753a25382536572a37282305310321053b76072a051b3a072a0317071a5b073a372a1723172a072b052b271a05172a032707210b3a771a5a372a172a07272a032707120))).map Grid.toRows)
private def box30328_19_gram417_run0 : Option (Grid 12) := box30328_19_gram417_run0Rows.map Grid.ofRows
private theorem box30328_19_gram417_run0_eq : (box30328_19_gram416_left.bind (run row30328Orientation.signs 32 0x76838762873286a072a063b882b687a3b273a853a3726372a07272a08650a8b780738753a25382536572a37282305310321053b76072a051b3a072a0317071a5b073a372a1723172a072b052b271a05172a032707210b3a771a5a372a172a07272a032707120)) = box30328_19_gram417_run0 := by decide +kernel

private def box30328_19_gram417_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram417_run0.bind (run row30328Orientation.signs 19 0x76838762873286a072a063b882b687a3b273a853a3726372a07272a08650a8b780738753a253))).map Grid.toRows)
private def box30328_19_gram417_run32 : Option (Grid 12) := box30328_19_gram417_run32Rows.map Grid.ofRows
private theorem box30328_19_gram417_run32_eq : (box30328_19_gram417_run0.bind (run row30328Orientation.signs 19 0x76838762873286a072a063b882b687a3b273a853a3726372a07272a08650a8b780738753a253)) = box30328_19_gram417_run32 := by decide +kernel

private theorem box30328_19_gram417_run : box30328_19_gram416_left.bind (run row30328Orientation.signs 51 0x76838762873286a072a063b882b687a3b273a853a3726372a07272a08650a8b780738753a25382536572a37282305310321053b76072a051b3a072a0317071a5b073a372a1723172a072b052b271a05172a032707210b3a771a5a372a172a07272a032707120) = box30328_19_gram417_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x76838762873286a072a063b882b687a3b273a853a3726372a07272a08650a8b780738753a25382536572a37282305310321053b76072a051b3a072a0317071a5b073a372a1723172a072b052b271a05172a032707210b3a771a5a372a172a07272a032707120 box30328_19_gram417_run0_eq (box30328_19_gram417_run32_eq)

def box30328_19_gram417 : Tree 12 := .close 51 0x76838762873286a072a063b882b687a3b273a853a3726372a07272a08650a8b780738753a25382536572a37282305310321053b76072a051b3a072a0317071a5b073a372a1723172a072b052b271a05172a032707210b3a771a5a372a172a07272a032707120
private theorem box30328_19_gram417_checked : box30328_19_gram417.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram416_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram417_run (by decide +kernel)

private def box30328_19_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram416_right.bind (run row30328Orientation.signs 32 0x6532321063b865838653637265b065a031705310321063b853b7b07331726052b3a072a032a0865071a56572a372a172a0726072b05272a0a1207120b210b2a7b0a5a073807332707230))).map Grid.toRows)
private def box30328_19_gram418_run0 : Option (Grid 12) := box30328_19_gram418_run0Rows.map Grid.ofRows
private theorem box30328_19_gram418_run0_eq : (box30328_19_gram416_right.bind (run row30328Orientation.signs 32 0x6532321063b865838653637265b065a031705310321063b853b7b07331726052b3a072a032a0865071a56572a372a172a0726072b05272a0a1207120b210b2a7b0a5a073807332707230)) = box30328_19_gram418_run0 := by decide +kernel

private def box30328_19_gram418_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram418_run0.bind (run row30328Orientation.signs 5 0x6532321063b865838653))).map Grid.toRows)
private def box30328_19_gram418_run32 : Option (Grid 12) := box30328_19_gram418_run32Rows.map Grid.ofRows
private theorem box30328_19_gram418_run32_eq : (box30328_19_gram418_run0.bind (run row30328Orientation.signs 5 0x6532321063b865838653)) = box30328_19_gram418_run32 := by decide +kernel

private theorem box30328_19_gram418_run : box30328_19_gram416_right.bind (run row30328Orientation.signs 37 0x6532321063b865838653637265b065a031705310321063b853b7b07331726052b3a072a032a0865071a56572a372a172a0726072b05272a0a1207120b210b2a7b0a5a073807332707230) = box30328_19_gram418_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x6532321063b865838653637265b065a031705310321063b853b7b07331726052b3a072a032a0865071a56572a372a172a0726072b05272a0a1207120b210b2a7b0a5a073807332707230 box30328_19_gram418_run0_eq (box30328_19_gram418_run32_eq)

def box30328_19_gram418 : Tree 12 := .close 37 0x6532321063b865838653637265b065a031705310321063b853b7b07331726052b3a072a032a0865071a56572a372a172a0726072b05272a0a1207120b210b2a7b0a5a073807332707230
private theorem box30328_19_gram418_checked : box30328_19_gram418.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram416_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram418_run (by decide +kernel)

def box30328_19_gram416 : Tree 12 := .split 4 0x3120a0b5b0522150 0 7 (127148088925996) box30328_19_gram417 box30328_19_gram418
private theorem box30328_19_gram416_checked : box30328_19_gram416.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram412_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram416_run box30328_19_gram416_left_eq box30328_19_gram416_right_eq box30328_19_gram417_checked box30328_19_gram418_checked

def box30328_19_gram412 : Tree 12 := .split 4 0x71a5a1b5b2a5ba75 0 5 (127148088925996) box30328_19_gram413 box30328_19_gram416
private theorem box30328_19_gram412_checked : box30328_19_gram412.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram411_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram412_run box30328_19_gram412_left_eq box30328_19_gram412_right_eq box30328_19_gram413_checked box30328_19_gram416_checked

private def box30328_19_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram411_right.bind (run row30328Orientation.signs 5 0x807365a7b3a787b5ba75))).map Grid.toRows)
private def box30328_19_gram419_run0 : Option (Grid 12) := box30328_19_gram419_run0Rows.map Grid.ofRows
private theorem box30328_19_gram419_run0_eq : (box30328_19_gram411_right.bind (run row30328Orientation.signs 5 0x807365a7b3a787b5ba75)) = box30328_19_gram419_run0 := by decide +kernel

private theorem box30328_19_gram419_run : box30328_19_gram411_right.bind (run row30328Orientation.signs 5 0x807365a7b3a787b5ba75) = box30328_19_gram419_run0 :=
  box30328_19_gram419_run0_eq

private def box30328_19_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram419_run0 0 0 0 5 (127148088925996) false).map Grid.toRows)
private def box30328_19_gram419_left : Option (Grid 12) := box30328_19_gram419_leftRows.map Grid.ofRows
private theorem box30328_19_gram419_left_eq : splitChild? row30328Orientation.signs box30328_19_gram419_run0 0 0 0 5 (127148088925996) false = box30328_19_gram419_left := by decide +kernel

private def box30328_19_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram419_run0 0 0 0 5 (127148088925996) true).map Grid.toRows)
private def box30328_19_gram419_right : Option (Grid 12) := box30328_19_gram419_rightRows.map Grid.ofRows
private theorem box30328_19_gram419_right_eq : splitChild? row30328Orientation.signs box30328_19_gram419_run0 0 0 0 5 (127148088925996) true = box30328_19_gram419_right := by decide +kernel

private def box30328_19_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram419_left.bind (run row30328Orientation.signs 32 0x20b5b075b2656583b0735073865370536372653253705320321063b853b731b7b3a5a3726372865053107210321053a7b1a571a5a1756572a372317260723270721071a5a1b7712031202150))).map Grid.toRows)
private def box30328_19_gram420_run0 : Option (Grid 12) := box30328_19_gram420_run0Rows.map Grid.ofRows
private theorem box30328_19_gram420_run0_eq : (box30328_19_gram419_left.bind (run row30328Orientation.signs 32 0x20b5b075b2656583b0735073865370536372653253705320321063b853b731b7b3a5a3726372865053107210321053a7b1a571a5a1756572a372317260723270721071a5a1b7712031202150)) = box30328_19_gram420_run0 := by decide +kernel

private def box30328_19_gram420_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram420_run0.bind (run row30328Orientation.signs 6 0x20b5b075b2656583b0735073))).map Grid.toRows)
private def box30328_19_gram420_run32 : Option (Grid 12) := box30328_19_gram420_run32Rows.map Grid.ofRows
private theorem box30328_19_gram420_run32_eq : (box30328_19_gram420_run0.bind (run row30328Orientation.signs 6 0x20b5b075b2656583b0735073)) = box30328_19_gram420_run32 := by decide +kernel

private theorem box30328_19_gram420_run : box30328_19_gram419_left.bind (run row30328Orientation.signs 38 0x20b5b075b2656583b0735073865370536372653253705320321063b853b731b7b3a5a3726372865053107210321053a7b1a571a5a1756572a372317260723270721071a5a1b7712031202150) = box30328_19_gram420_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x20b5b075b2656583b0735073865370536372653253705320321063b853b731b7b3a5a3726372865053107210321053a7b1a571a5a1756572a372317260723270721071a5a1b7712031202150 box30328_19_gram420_run0_eq (box30328_19_gram420_run32_eq)

def box30328_19_gram420 : Tree 12 := .close 38 0x20b5b075b2656583b0735073865370536372653253705320321063b853b731b7b3a5a3726372865053107210321053a7b1a571a5a1756572a372317260723270721071a5a1b7712031202150
private theorem box30328_19_gram420_checked : box30328_19_gram420.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram419_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram420_run (by decide +kernel)

private def box30328_19_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram419_right.bind (run row30328Orientation.signs 9 0x72a0a0b571a5b052a1b7b2a6712031202150))).map Grid.toRows)
private def box30328_19_gram421_run0 : Option (Grid 12) := box30328_19_gram421_run0Rows.map Grid.ofRows
private theorem box30328_19_gram421_run0_eq : (box30328_19_gram419_right.bind (run row30328Orientation.signs 9 0x72a0a0b571a5b052a1b7b2a6712031202150)) = box30328_19_gram421_run0 := by decide +kernel

private theorem box30328_19_gram421_run : box30328_19_gram419_right.bind (run row30328Orientation.signs 9 0x72a0a0b571a5b052a1b7b2a6712031202150) = box30328_19_gram421_run0 :=
  box30328_19_gram421_run0_eq

private def box30328_19_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram421_run0 0 0 0 7 (127148088925996) false).map Grid.toRows)
private def box30328_19_gram421_left : Option (Grid 12) := box30328_19_gram421_leftRows.map Grid.ofRows
private theorem box30328_19_gram421_left_eq : splitChild? row30328Orientation.signs box30328_19_gram421_run0 0 0 0 7 (127148088925996) false = box30328_19_gram421_left := by decide +kernel

private def box30328_19_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram421_run0 0 0 0 7 (127148088925996) true).map Grid.toRows)
private def box30328_19_gram421_right : Option (Grid 12) := box30328_19_gram421_rightRows.map Grid.ofRows
private theorem box30328_19_gram421_right_eq : splitChild? row30328Orientation.signs box30328_19_gram421_run0 0 0 0 7 (127148088925996) true = box30328_19_gram421_right := by decide +kernel

private def box30328_19_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram421_left.bind (run row30328Orientation.signs 11 0x51707150713031723270721071a5a175a17272a07120))).map Grid.toRows)
private def box30328_19_gram422_run0 : Option (Grid 12) := box30328_19_gram422_run0Rows.map Grid.ofRows
private theorem box30328_19_gram422_run0_eq : (box30328_19_gram421_left.bind (run row30328Orientation.signs 11 0x51707150713031723270721071a5a175a17272a07120)) = box30328_19_gram422_run0 := by decide +kernel

private theorem box30328_19_gram422_run : box30328_19_gram421_left.bind (run row30328Orientation.signs 11 0x51707150713031723270721071a5a175a17272a07120) = box30328_19_gram422_run0 :=
  box30328_19_gram422_run0_eq

def box30328_19_gram422 : Tree 12 := .close 11 0x51707150713031723270721071a5a175a17272a07120
private theorem box30328_19_gram422_checked : box30328_19_gram422.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram421_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram422_run (by decide +kernel)

private def box30328_19_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram421_right.bind (run row30328Orientation.signs 32 0x653063b853b765836073865365726372607272a032a0b370b310531063b831b753a7a2b5b3a5b1a571a5a175a372a172a072b05272a0865053207120b21053a7b0a7a07380736572a372a072607232707230))).map Grid.toRows)
private def box30328_19_gram423_run0 : Option (Grid 12) := box30328_19_gram423_run0Rows.map Grid.ofRows
private theorem box30328_19_gram423_run0_eq : (box30328_19_gram421_right.bind (run row30328Orientation.signs 32 0x653063b853b765836073865365726372607272a032a0b370b310531063b831b753a7a2b5b3a5b1a571a5a175a372a172a072b05272a0865053207120b21053a7b0a7a07380736572a372a072607232707230)) = box30328_19_gram423_run0 := by decide +kernel

private def box30328_19_gram423_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram423_run0.bind (run row30328Orientation.signs 9 0x653063b853b7658360738653657263726072))).map Grid.toRows)
private def box30328_19_gram423_run32 : Option (Grid 12) := box30328_19_gram423_run32Rows.map Grid.ofRows
private theorem box30328_19_gram423_run32_eq : (box30328_19_gram423_run0.bind (run row30328Orientation.signs 9 0x653063b853b7658360738653657263726072)) = box30328_19_gram423_run32 := by decide +kernel

private theorem box30328_19_gram423_run : box30328_19_gram421_right.bind (run row30328Orientation.signs 41 0x653063b853b765836073865365726372607272a032a0b370b310531063b831b753a7a2b5b3a5b1a571a5a175a372a172a072b05272a0865053207120b21053a7b0a7a07380736572a372a072607232707230) = box30328_19_gram423_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x653063b853b765836073865365726372607272a032a0b370b310531063b831b753a7a2b5b3a5b1a571a5a175a372a172a072b05272a0865053207120b21053a7b0a7a07380736572a372a072607232707230 box30328_19_gram423_run0_eq (box30328_19_gram423_run32_eq)

def box30328_19_gram423 : Tree 12 := .close 41 0x653063b853b765836073865365726372607272a032a0b370b310531063b831b753a7a2b5b3a5b1a571a5a175a372a172a072b05272a0865053207120b21053a7b0a7a07380736572a372a072607232707230
private theorem box30328_19_gram423_checked : box30328_19_gram423.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram421_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram423_run (by decide +kernel)

def box30328_19_gram421 : Tree 12 := .split 9 0x72a0a0b571a5b052a1b7b2a6712031202150 0 7 (127148088925996) box30328_19_gram422 box30328_19_gram423
private theorem box30328_19_gram421_checked : box30328_19_gram421.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram419_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram421_run box30328_19_gram421_left_eq box30328_19_gram421_right_eq box30328_19_gram422_checked box30328_19_gram423_checked

def box30328_19_gram419 : Tree 12 := .split 5 0x807365a7b3a787b5ba75 0 5 (127148088925996) box30328_19_gram420 box30328_19_gram421
private theorem box30328_19_gram419_checked : box30328_19_gram419.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram411_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram419_run box30328_19_gram419_left_eq box30328_19_gram419_right_eq box30328_19_gram420_checked box30328_19_gram421_checked

def box30328_19_gram411 : Tree 12 := .split 0 0x0 5 7 (-143714477694947) box30328_19_gram412 box30328_19_gram419
private theorem box30328_19_gram411_checked : box30328_19_gram411.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram410_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram411_run box30328_19_gram411_left_eq box30328_19_gram411_right_eq box30328_19_gram412_checked box30328_19_gram419_checked

private def box30328_19_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram410_right.bind (run row30328Orientation.signs 12 0xa07272a0a07272a0a07272a0a07380736372a07232707230))).map Grid.toRows)
private def box30328_19_gram424_run0 : Option (Grid 12) := box30328_19_gram424_run0Rows.map Grid.ofRows
private theorem box30328_19_gram424_run0_eq : (box30328_19_gram410_right.bind (run row30328Orientation.signs 12 0xa07272a0a07272a0a07272a0a07380736372a07232707230)) = box30328_19_gram424_run0 := by decide +kernel

private theorem box30328_19_gram424_run : box30328_19_gram410_right.bind (run row30328Orientation.signs 12 0xa07272a0a07272a0a07272a0a07380736372a07232707230) = box30328_19_gram424_run0 :=
  box30328_19_gram424_run0_eq

private def box30328_19_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram424_run0 0 0 5 7 (-143714477694947) false).map Grid.toRows)
private def box30328_19_gram424_left : Option (Grid 12) := box30328_19_gram424_leftRows.map Grid.ofRows
private theorem box30328_19_gram424_left_eq : splitChild? row30328Orientation.signs box30328_19_gram424_run0 0 0 5 7 (-143714477694947) false = box30328_19_gram424_left := by decide +kernel

private def box30328_19_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram424_run0 0 0 5 7 (-143714477694947) true).map Grid.toRows)
private def box30328_19_gram424_right : Option (Grid 12) := box30328_19_gram424_rightRows.map Grid.ofRows
private theorem box30328_19_gram424_right_eq : splitChild? row30328Orientation.signs box30328_19_gram424_run0 0 0 5 7 (-143714477694947) true = box30328_19_gram424_right := by decide +kernel

private def box30328_19_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram424_left.bind (run row30328Orientation.signs 32 0x763063b8b38786756073876363708730652063b880b66073b0526052b3a0b2a08650652063b8a0b560736572a372b05280526052b3a0b2a072a03270823063b882b6a0b56572a372b052b3a0b2a072a032708650a0b5a372b052605272a0b2a7b2a5b0a5ba756572a07272a03270))).map Grid.toRows)
private def box30328_19_gram425_run0 : Option (Grid 12) := box30328_19_gram425_run0Rows.map Grid.ofRows
private theorem box30328_19_gram425_run0_eq : (box30328_19_gram424_left.bind (run row30328Orientation.signs 32 0x763063b8b38786756073876363708730652063b880b66073b0526052b3a0b2a08650652063b8a0b560736572a372b05280526052b3a0b2a072a03270823063b882b6a0b56572a372b052b3a0b2a072a032708650a0b5a372b052605272a0b2a7b2a5b0a5ba756572a07272a03270)) = box30328_19_gram425_run0 := by decide +kernel

private def box30328_19_gram425_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram425_run0.bind (run row30328Orientation.signs 23 0x763063b8b38786756073876363708730652063b880b66073b0526052b3a0b2a08650652063b8a0b560736572a372))).map Grid.toRows)
private def box30328_19_gram425_run32 : Option (Grid 12) := box30328_19_gram425_run32Rows.map Grid.ofRows
private theorem box30328_19_gram425_run32_eq : (box30328_19_gram425_run0.bind (run row30328Orientation.signs 23 0x763063b8b38786756073876363708730652063b880b66073b0526052b3a0b2a08650652063b8a0b560736572a372)) = box30328_19_gram425_run32 := by decide +kernel

private theorem box30328_19_gram425_run : box30328_19_gram424_left.bind (run row30328Orientation.signs 55 0x763063b8b38786756073876363708730652063b880b66073b0526052b3a0b2a08650652063b8a0b560736572a372b05280526052b3a0b2a072a03270823063b882b6a0b56572a372b052b3a0b2a072a032708650a0b5a372b052605272a0b2a7b2a5b0a5ba756572a07272a03270) = box30328_19_gram425_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x763063b8b38786756073876363708730652063b880b66073b0526052b3a0b2a08650652063b8a0b560736572a372b05280526052b3a0b2a072a03270823063b882b6a0b56572a372b052b3a0b2a072a032708650a0b5a372b052605272a0b2a7b2a5b0a5ba756572a07272a03270 box30328_19_gram425_run0_eq (box30328_19_gram425_run32_eq)

def box30328_19_gram425 : Tree 12 := .close 55 0x763063b8b38786756073876363708730652063b880b66073b0526052b3a0b2a08650652063b8a0b560736572a372b05280526052b3a0b2a072a03270823063b882b6a0b56572a372b052b3a0b2a072a032708650a0b5a372b052605272a0b2a7b2a5b0a5ba756572a07272a03270
private theorem box30328_19_gram425_checked : box30328_19_gram425.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram424_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram425_run (by decide +kernel)

private def box30328_19_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram424_right.bind (run row30328Orientation.signs 32 0x763063b8b387867587658730652060738052605263b882b66572b3a072a063708650825082308073a372a072b052605265a7b3a7b2a7b0a7b2a687b5ba75a672657272a03270))).map Grid.toRows)
private def box30328_19_gram426_run0 : Option (Grid 12) := box30328_19_gram426_run0Rows.map Grid.ofRows
private theorem box30328_19_gram426_run0_eq : (box30328_19_gram424_right.bind (run row30328Orientation.signs 32 0x763063b8b387867587658730652060738052605263b882b66572b3a072a063708650825082308073a372a072b052605265a7b3a7b2a7b0a7b2a687b5ba75a672657272a03270)) = box30328_19_gram426_run0 := by decide +kernel

private def box30328_19_gram426_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram426_run0.bind (run row30328Orientation.signs 3 0x763063b8b387))).map Grid.toRows)
private def box30328_19_gram426_run32 : Option (Grid 12) := box30328_19_gram426_run32Rows.map Grid.ofRows
private theorem box30328_19_gram426_run32_eq : (box30328_19_gram426_run0.bind (run row30328Orientation.signs 3 0x763063b8b387)) = box30328_19_gram426_run32 := by decide +kernel

private theorem box30328_19_gram426_run : box30328_19_gram424_right.bind (run row30328Orientation.signs 35 0x763063b8b387867587658730652060738052605263b882b66572b3a072a063708650825082308073a372a072b052605265a7b3a7b2a7b0a7b2a687b5ba75a672657272a03270) = box30328_19_gram426_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x763063b8b387867587658730652060738052605263b882b66572b3a072a063708650825082308073a372a072b052605265a7b3a7b2a7b0a7b2a687b5ba75a672657272a03270 box30328_19_gram426_run0_eq (box30328_19_gram426_run32_eq)

def box30328_19_gram426 : Tree 12 := .close 35 0x763063b8b387867587658730652060738052605263b882b66572b3a072a063708650825082308073a372a072b052605265a7b3a7b2a7b0a7b2a687b5ba75a672657272a03270
private theorem box30328_19_gram426_checked : box30328_19_gram426.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram424_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram426_run (by decide +kernel)

def box30328_19_gram424 : Tree 12 := .split 12 0xa07272a0a07272a0a07272a0a07380736372a07232707230 5 7 (-143714477694947) box30328_19_gram425 box30328_19_gram426
private theorem box30328_19_gram424_checked : box30328_19_gram424.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram410_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram424_run box30328_19_gram424_left_eq box30328_19_gram424_right_eq box30328_19_gram425_checked box30328_19_gram426_checked

def box30328_19_gram410 : Tree 12 := .split 0 0x0 0 7 (138624396537688) box30328_19_gram411 box30328_19_gram424
theorem box30328_19_gram410_checked : box30328_19_gram410.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram409_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram410_run box30328_19_gram410_left_eq box30328_19_gram410_right_eq box30328_19_gram411_checked box30328_19_gram424_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
