module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.Bounds

/-! # Gram checks for row 30328 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_21_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram459_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_21_gram460_run0 : Option (Grid 12) := box30328_21_gram460_run0Rows.map Grid.ofRows
private theorem box30328_21_gram460_run0_eq : (box30328_21_gram459_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_21_gram460_run0 := by decide +kernel

private theorem box30328_21_gram460_run : box30328_21_gram459_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_21_gram460_run0 :=
  box30328_21_gram460_run0_eq

private def box30328_21_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram460_run0 0 0 0 7 (139263774643868) false).map Grid.toRows)
private def box30328_21_gram460_left : Option (Grid 12) := box30328_21_gram460_leftRows.map Grid.ofRows
private theorem box30328_21_gram460_left_eq : splitChild? row30328Orientation.signs box30328_21_gram460_run0 0 0 0 7 (139263774643868) false = box30328_21_gram460_left := by decide +kernel

private def box30328_21_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram460_run0 0 0 0 7 (139263774643868) true).map Grid.toRows)
private def box30328_21_gram460_right : Option (Grid 12) := box30328_21_gram460_rightRows.map Grid.ofRows
private theorem box30328_21_gram460_right_eq : splitChild? row30328Orientation.signs box30328_21_gram460_run0 0 0 0 7 (139263774643868) true = box30328_21_gram460_right := by decide +kernel

private theorem box30328_21_gram461_run : box30328_21_gram460_left.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram460_left :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram460_left

private def box30328_21_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram460_left 0 0 5 7 (-144809477712410) false).map Grid.toRows)
private def box30328_21_gram461_left : Option (Grid 12) := box30328_21_gram461_leftRows.map Grid.ofRows
private theorem box30328_21_gram461_left_eq : splitChild? row30328Orientation.signs box30328_21_gram460_left 0 0 5 7 (-144809477712410) false = box30328_21_gram461_left := by decide +kernel

private def box30328_21_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram460_left 0 0 5 7 (-144809477712410) true).map Grid.toRows)
private def box30328_21_gram461_right : Option (Grid 12) := box30328_21_gram461_rightRows.map Grid.ofRows
private theorem box30328_21_gram461_right_eq : splitChild? row30328Orientation.signs box30328_21_gram460_left 0 0 5 7 (-144809477712410) true = box30328_21_gram461_right := by decide +kernel

private def box30328_21_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram461_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_21_gram462_run0 : Option (Grid 12) := box30328_21_gram462_run0Rows.map Grid.ofRows
private theorem box30328_21_gram462_run0_eq : (box30328_21_gram461_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75)) = box30328_21_gram462_run0 := by decide +kernel

private theorem box30328_21_gram462_run : box30328_21_gram461_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75) = box30328_21_gram462_run0 :=
  box30328_21_gram462_run0_eq

private def box30328_21_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram462_run0 0 0 0 5 (127832457398717) false).map Grid.toRows)
private def box30328_21_gram462_left : Option (Grid 12) := box30328_21_gram462_leftRows.map Grid.ofRows
private theorem box30328_21_gram462_left_eq : splitChild? row30328Orientation.signs box30328_21_gram462_run0 0 0 0 5 (127832457398717) false = box30328_21_gram462_left := by decide +kernel

private def box30328_21_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram462_run0 0 0 0 5 (127832457398717) true).map Grid.toRows)
private def box30328_21_gram462_right : Option (Grid 12) := box30328_21_gram462_rightRows.map Grid.ofRows
private theorem box30328_21_gram462_right_eq : splitChild? row30328Orientation.signs box30328_21_gram462_run0 0 0 0 5 (127832457398717) true = box30328_21_gram462_right := by decide +kernel

private def box30328_21_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram462_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150))).map Grid.toRows)
private def box30328_21_gram463_run0 : Option (Grid 12) := box30328_21_gram463_run0Rows.map Grid.ofRows
private theorem box30328_21_gram463_run0_eq : (box30328_21_gram462_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150)) = box30328_21_gram463_run0 := by decide +kernel

private theorem box30328_21_gram463_run : box30328_21_gram462_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150) = box30328_21_gram463_run0 :=
  box30328_21_gram463_run0_eq

private def box30328_21_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram463_run0 0 0 0 7 (127832457398717) false).map Grid.toRows)
private def box30328_21_gram463_left : Option (Grid 12) := box30328_21_gram463_leftRows.map Grid.ofRows
private theorem box30328_21_gram463_left_eq : splitChild? row30328Orientation.signs box30328_21_gram463_run0 0 0 0 7 (127832457398717) false = box30328_21_gram463_left := by decide +kernel

private def box30328_21_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram463_run0 0 0 0 7 (127832457398717) true).map Grid.toRows)
private def box30328_21_gram463_right : Option (Grid 12) := box30328_21_gram463_rightRows.map Grid.ofRows
private theorem box30328_21_gram463_right_eq : splitChild? row30328Orientation.signs box30328_21_gram463_run0 0 0 0 7 (127832457398717) true = box30328_21_gram463_right := by decide +kernel

private def box30328_21_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram463_left.bind (run row30328Orientation.signs 31 0x82b6b265658386538253637265b082305320321063b853b7b073b3a0317086506572a3723172a0726072b052b271327031207210b0a771a5a17272a07120))).map Grid.toRows)
private def box30328_21_gram464_run0 : Option (Grid 12) := box30328_21_gram464_run0Rows.map Grid.ofRows
private theorem box30328_21_gram464_run0_eq : (box30328_21_gram463_left.bind (run row30328Orientation.signs 31 0x82b6b265658386538253637265b082305320321063b853b7b073b3a0317086506572a3723172a0726072b052b271327031207210b0a771a5a17272a07120)) = box30328_21_gram464_run0 := by decide +kernel

private theorem box30328_21_gram464_run : box30328_21_gram463_left.bind (run row30328Orientation.signs 31 0x82b6b265658386538253637265b082305320321063b853b7b073b3a0317086506572a3723172a0726072b052b271327031207210b0a771a5a17272a07120) = box30328_21_gram464_run0 :=
  box30328_21_gram464_run0_eq

def box30328_21_gram464 : Tree 12 := .close 31 0x82b6b265658386538253637265b082305320321063b853b7b073b3a0317086506572a3723172a0726072b052b271327031207210b0a771a5a17272a07120
private theorem box30328_21_gram464_checked : box30328_21_gram464.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram463_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram464_run (by decide +kernel)

private def box30328_21_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram463_right.bind (run row30328Orientation.signs 32 0x852082b680b6b26565838653825380536372b05265b072a05320b210321063b853b7b0733172a0726072b052b271b3a072a032a0865071a5a372a172a0726072b05272a082307120b210b2a7b0a5a0738073a072327072507230))).map Grid.toRows)
private def box30328_21_gram465_run0 : Option (Grid 12) := box30328_21_gram465_run0Rows.map Grid.ofRows
private theorem box30328_21_gram465_run0_eq : (box30328_21_gram463_right.bind (run row30328Orientation.signs 32 0x852082b680b6b26565838653825380536372b05265b072a05320b210321063b853b7b0733172a0726072b052b271b3a072a032a0865071a5a372a172a0726072b05272a082307120b210b2a7b0a5a0738073a072327072507230)) = box30328_21_gram465_run0 := by decide +kernel

private def box30328_21_gram465_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram465_run0.bind (run row30328Orientation.signs 13 0x852082b680b6b26565838653825380536372b05265b072a05320))).map Grid.toRows)
private def box30328_21_gram465_run32 : Option (Grid 12) := box30328_21_gram465_run32Rows.map Grid.ofRows
private theorem box30328_21_gram465_run32_eq : (box30328_21_gram465_run0.bind (run row30328Orientation.signs 13 0x852082b680b6b26565838653825380536372b05265b072a05320)) = box30328_21_gram465_run32 := by decide +kernel

private theorem box30328_21_gram465_run : box30328_21_gram463_right.bind (run row30328Orientation.signs 45 0x852082b680b6b26565838653825380536372b05265b072a05320b210321063b853b7b0733172a0726072b052b271b3a072a032a0865071a5a372a172a0726072b05272a082307120b210b2a7b0a5a0738073a072327072507230) = box30328_21_gram465_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x852082b680b6b26565838653825380536372b05265b072a05320b210321063b853b7b0733172a0726072b052b271b3a072a032a0865071a5a372a172a0726072b05272a082307120b210b2a7b0a5a0738073a072327072507230 box30328_21_gram465_run0_eq (box30328_21_gram465_run32_eq)

def box30328_21_gram465 : Tree 12 := .close 45 0x852082b680b6b26565838653825380536372b05265b072a05320b210321063b853b7b0733172a0726072b052b271b3a072a032a0865071a5a372a172a0726072b05272a082307120b210b2a7b0a5a0738073a072327072507230
private theorem box30328_21_gram465_checked : box30328_21_gram465.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram463_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram465_run (by decide +kernel)

def box30328_21_gram463 : Tree 12 := .split 3 0xa0b5b0522150 0 7 (127832457398717) box30328_21_gram464 box30328_21_gram465
private theorem box30328_21_gram463_checked : box30328_21_gram463.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram462_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram463_run box30328_21_gram463_left_eq box30328_21_gram463_right_eq box30328_21_gram464_checked box30328_21_gram465_checked

private def box30328_21_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram462_right.bind (run row30328Orientation.signs 5 0x72a03120a0b5b0522150))).map Grid.toRows)
private def box30328_21_gram466_run0 : Option (Grid 12) := box30328_21_gram466_run0Rows.map Grid.ofRows
private theorem box30328_21_gram466_run0_eq : (box30328_21_gram462_right.bind (run row30328Orientation.signs 5 0x72a03120a0b5b0522150)) = box30328_21_gram466_run0 := by decide +kernel

private theorem box30328_21_gram466_run : box30328_21_gram462_right.bind (run row30328Orientation.signs 5 0x72a03120a0b5b0522150) = box30328_21_gram466_run0 :=
  box30328_21_gram466_run0_eq

private def box30328_21_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram466_run0 0 0 0 7 (127832457398717) false).map Grid.toRows)
private def box30328_21_gram466_left : Option (Grid 12) := box30328_21_gram466_leftRows.map Grid.ofRows
private theorem box30328_21_gram466_left_eq : splitChild? row30328Orientation.signs box30328_21_gram466_run0 0 0 0 7 (127832457398717) false = box30328_21_gram466_left := by decide +kernel

private def box30328_21_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram466_run0 0 0 0 7 (127832457398717) true).map Grid.toRows)
private def box30328_21_gram466_right : Option (Grid 12) := box30328_21_gram466_rightRows.map Grid.ofRows
private theorem box30328_21_gram466_right_eq : splitChild? row30328Orientation.signs box30328_21_gram466_run0 0 0 0 7 (127832457398717) true = box30328_21_gram466_right := by decide +kernel

private def box30328_21_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram466_left.bind (run row30328Orientation.signs 32 0x80b6608565838073865360728762653286a072a063b882b6a853a25365a2a672a3726372a07272a08650a8b780738753a25382538230b3105310b210321053b7b073a051b3a03170b0736572a372a1723172a0726072b052b271a051b3a072a032a0b3a771a5a372a172a07272a032707120))).map Grid.toRows)
private def box30328_21_gram467_run0 : Option (Grid 12) := box30328_21_gram467_run0Rows.map Grid.ofRows
private theorem box30328_21_gram467_run0_eq : (box30328_21_gram466_left.bind (run row30328Orientation.signs 32 0x80b6608565838073865360728762653286a072a063b882b6a853a25365a2a672a3726372a07272a08650a8b780738753a25382538230b3105310b210321053b7b073a051b3a03170b0736572a372a1723172a0726072b052b271a051b3a072a032a0b3a771a5a372a172a07272a032707120)) = box30328_21_gram467_run0 := by decide +kernel

private def box30328_21_gram467_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram467_run0.bind (run row30328Orientation.signs 25 0x80b6608565838073865360728762653286a072a063b882b6a853a25365a2a672a3726372a07272a08650a8b780738753a253))).map Grid.toRows)
private def box30328_21_gram467_run32 : Option (Grid 12) := box30328_21_gram467_run32Rows.map Grid.ofRows
private theorem box30328_21_gram467_run32_eq : (box30328_21_gram467_run0.bind (run row30328Orientation.signs 25 0x80b6608565838073865360728762653286a072a063b882b6a853a25365a2a672a3726372a07272a08650a8b780738753a253)) = box30328_21_gram467_run32 := by decide +kernel

private theorem box30328_21_gram467_run : box30328_21_gram466_left.bind (run row30328Orientation.signs 57 0x80b6608565838073865360728762653286a072a063b882b6a853a25365a2a672a3726372a07272a08650a8b780738753a25382538230b3105310b210321053b7b073a051b3a03170b0736572a372a1723172a0726072b052b271a051b3a072a032a0b3a771a5a372a172a07272a032707120) = box30328_21_gram467_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x80b6608565838073865360728762653286a072a063b882b6a853a25365a2a672a3726372a07272a08650a8b780738753a25382538230b3105310b210321053b7b073a051b3a03170b0736572a372a1723172a0726072b052b271a051b3a072a032a0b3a771a5a372a172a07272a032707120 box30328_21_gram467_run0_eq (box30328_21_gram467_run32_eq)

def box30328_21_gram467 : Tree 12 := .close 57 0x80b6608565838073865360728762653286a072a063b882b6a853a25365a2a672a3726372a07272a08650a8b780738753a25382538230b3105310b210321053b7b073a051b3a03170b0736572a372a1723172a0726072b052b271a051b3a072a032a0b3a771a5a372a172a07272a032707120
private theorem box30328_21_gram467_checked : box30328_21_gram467.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram466_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram467_run (by decide +kernel)

private def box30328_21_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram466_right.bind (run row30328Orientation.signs 32 0x7632321063b88653637265b0317086505310321063b853b7b0733172b052b27165a0b3a072a032a0865071a5a372a172a072b0526052b2a072a0a1207120b2a7b0a5a0738073657232707230))).map Grid.toRows)
private def box30328_21_gram468_run0 : Option (Grid 12) := box30328_21_gram468_run0Rows.map Grid.ofRows
private theorem box30328_21_gram468_run0_eq : (box30328_21_gram466_right.bind (run row30328Orientation.signs 32 0x7632321063b88653637265b0317086505310321063b853b7b0733172b052b27165a0b3a072a032a0865071a5a372a172a072b0526052b2a072a0a1207120b2a7b0a5a0738073657232707230)) = box30328_21_gram468_run0 := by decide +kernel

private def box30328_21_gram468_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram468_run0.bind (run row30328Orientation.signs 6 0x7632321063b88653637265b0))).map Grid.toRows)
private def box30328_21_gram468_run32 : Option (Grid 12) := box30328_21_gram468_run32Rows.map Grid.ofRows
private theorem box30328_21_gram468_run32_eq : (box30328_21_gram468_run0.bind (run row30328Orientation.signs 6 0x7632321063b88653637265b0)) = box30328_21_gram468_run32 := by decide +kernel

private theorem box30328_21_gram468_run : box30328_21_gram466_right.bind (run row30328Orientation.signs 38 0x7632321063b88653637265b0317086505310321063b853b7b0733172b052b27165a0b3a072a032a0865071a5a372a172a072b0526052b2a072a0a1207120b2a7b0a5a0738073657232707230) = box30328_21_gram468_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x7632321063b88653637265b0317086505310321063b853b7b0733172b052b27165a0b3a072a032a0865071a5a372a172a072b0526052b2a072a0a1207120b2a7b0a5a0738073657232707230 box30328_21_gram468_run0_eq (box30328_21_gram468_run32_eq)

def box30328_21_gram468 : Tree 12 := .close 38 0x7632321063b88653637265b0317086505310321063b853b7b0733172b052b27165a0b3a072a032a0865071a5a372a172a072b0526052b2a072a0a1207120b2a7b0a5a0738073657232707230
private theorem box30328_21_gram468_checked : box30328_21_gram468.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram466_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram468_run (by decide +kernel)

def box30328_21_gram466 : Tree 12 := .split 5 0x72a03120a0b5b0522150 0 7 (127832457398717) box30328_21_gram467 box30328_21_gram468
private theorem box30328_21_gram466_checked : box30328_21_gram466.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram462_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram466_run box30328_21_gram466_left_eq box30328_21_gram466_right_eq box30328_21_gram467_checked box30328_21_gram468_checked

def box30328_21_gram462 : Tree 12 := .split 4 0x71a5a1b5b2a5ba75 0 5 (127832457398717) box30328_21_gram463 box30328_21_gram466
private theorem box30328_21_gram462_checked : box30328_21_gram462.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram461_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram462_run box30328_21_gram462_left_eq box30328_21_gram462_right_eq box30328_21_gram463_checked box30328_21_gram466_checked

private def box30328_21_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram461_right.bind (run row30328Orientation.signs 4 0x65a7b3a787b5ba75))).map Grid.toRows)
private def box30328_21_gram469_run0 : Option (Grid 12) := box30328_21_gram469_run0Rows.map Grid.ofRows
private theorem box30328_21_gram469_run0_eq : (box30328_21_gram461_right.bind (run row30328Orientation.signs 4 0x65a7b3a787b5ba75)) = box30328_21_gram469_run0 := by decide +kernel

private theorem box30328_21_gram469_run : box30328_21_gram461_right.bind (run row30328Orientation.signs 4 0x65a7b3a787b5ba75) = box30328_21_gram469_run0 :=
  box30328_21_gram469_run0_eq

private def box30328_21_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram469_run0 0 0 0 5 (127832457398717) false).map Grid.toRows)
private def box30328_21_gram469_left : Option (Grid 12) := box30328_21_gram469_leftRows.map Grid.ofRows
private theorem box30328_21_gram469_left_eq : splitChild? row30328Orientation.signs box30328_21_gram469_run0 0 0 0 5 (127832457398717) false = box30328_21_gram469_left := by decide +kernel

private def box30328_21_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram469_run0 0 0 0 5 (127832457398717) true).map Grid.toRows)
private def box30328_21_gram469_right : Option (Grid 12) := box30328_21_gram469_rightRows.map Grid.ofRows
private theorem box30328_21_gram469_right_eq : splitChild? row30328Orientation.signs box30328_21_gram469_run0 0 0 0 5 (127832457398717) true = box30328_21_gram469_right := by decide +kernel

private def box30328_21_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram469_left.bind (run row30328Orientation.signs 32 0x652060b8658780b68675b073875380537053b310531053b731b7b3a5b1a571a5a175b073b05271305310b210a3b7b3a5b073a3723172607253103210b3a5b1a5a372317253107210321053a7b0a771a53172a07272103210a1b7b1a571a5317272103210a1b7b1a571a5a372317232707210a1b7b1a571a5a1b7712031202150))).map Grid.toRows)
private def box30328_21_gram470_run0 : Option (Grid 12) := box30328_21_gram470_run0Rows.map Grid.ofRows
private theorem box30328_21_gram470_run0_eq : (box30328_21_gram469_left.bind (run row30328Orientation.signs 32 0x652060b8658780b68675b073875380537053b310531053b731b7b3a5b1a571a5a175b073b05271305310b210a3b7b3a5b073a3723172607253103210b3a5b1a5a372317253107210321053a7b0a771a53172a07272103210a1b7b1a571a5317272103210a1b7b1a571a5a372317232707210a1b7b1a571a5a1b7712031202150)) = box30328_21_gram470_run0 := by decide +kernel

private def box30328_21_gram470_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram470_run0.bind (run row30328Orientation.signs 32 0x652060b8658780b68675b073875380537053b310531053b731b7b3a5b1a571a5a175b073b05271305310b210a3b7b3a5b073a3723172607253103210b3a5b1a5))).map Grid.toRows)
private def box30328_21_gram470_run32 : Option (Grid 12) := box30328_21_gram470_run32Rows.map Grid.ofRows
private theorem box30328_21_gram470_run32_eq : (box30328_21_gram470_run0.bind (run row30328Orientation.signs 32 0x652060b8658780b68675b073875380537053b310531053b731b7b3a5b1a571a5a175b073b05271305310b210a3b7b3a5b073a3723172607253103210b3a5b1a5)) = box30328_21_gram470_run32 := by decide +kernel

private theorem box30328_21_gram470_run : box30328_21_gram469_left.bind (run row30328Orientation.signs 64 0x652060b8658780b68675b073875380537053b310531053b731b7b3a5b1a571a5a175b073b05271305310b210a3b7b3a5b073a3723172607253103210b3a5b1a5a372317253107210321053a7b0a771a53172a07272103210a1b7b1a571a5317272103210a1b7b1a571a5a372317232707210a1b7b1a571a5a1b7712031202150) = box30328_21_gram470_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x652060b8658780b68675b073875380537053b310531053b731b7b3a5b1a571a5a175b073b05271305310b210a3b7b3a5b073a3723172607253103210b3a5b1a5a372317253107210321053a7b0a771a53172a07272103210a1b7b1a571a5317272103210a1b7b1a571a5a372317232707210a1b7b1a571a5a1b7712031202150 box30328_21_gram470_run0_eq (box30328_21_gram470_run32_eq)

def box30328_21_gram470 : Tree 12 := .close 64 0x652060b8658780b68675b073875380537053b310531053b731b7b3a5b1a571a5a175b073b05271305310b210a3b7b3a5b073a3723172607253103210b3a5b1a5a372317253107210321053a7b0a771a53172a07272103210a1b7b1a571a5317272103210a1b7b1a571a5a372317232707210a1b7b1a571a5a1b7712031202150
private theorem box30328_21_gram470_checked : box30328_21_gram470.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram469_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram470_run (by decide +kernel)

private def box30328_21_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram469_right.bind (run row30328Orientation.signs 11 0xa0b571a5b052a1b7b2a672a071203120a0b5b0522150))).map Grid.toRows)
private def box30328_21_gram471_run0 : Option (Grid 12) := box30328_21_gram471_run0Rows.map Grid.ofRows
private theorem box30328_21_gram471_run0_eq : (box30328_21_gram469_right.bind (run row30328Orientation.signs 11 0xa0b571a5b052a1b7b2a672a071203120a0b5b0522150)) = box30328_21_gram471_run0 := by decide +kernel

private theorem box30328_21_gram471_run : box30328_21_gram469_right.bind (run row30328Orientation.signs 11 0xa0b571a5b052a1b7b2a672a071203120a0b5b0522150) = box30328_21_gram471_run0 :=
  box30328_21_gram471_run0_eq

private def box30328_21_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram471_run0 0 0 0 7 (127832457398717) false).map Grid.toRows)
private def box30328_21_gram471_left : Option (Grid 12) := box30328_21_gram471_leftRows.map Grid.ofRows
private theorem box30328_21_gram471_left_eq : splitChild? row30328Orientation.signs box30328_21_gram471_run0 0 0 0 7 (127832457398717) false = box30328_21_gram471_left := by decide +kernel

private def box30328_21_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram471_run0 0 0 0 7 (127832457398717) true).map Grid.toRows)
private def box30328_21_gram471_right : Option (Grid 12) := box30328_21_gram471_rightRows.map Grid.ofRows
private theorem box30328_21_gram471_right_eq : splitChild? row30328Orientation.signs box30328_21_gram471_run0 0 0 0 7 (127832457398717) true = box30328_21_gram471_right := by decide +kernel

private def box30328_21_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram471_left.bind (run row30328Orientation.signs 32 0x653265707630321063b86583865365726372607272a032a03170b310531063b8a0b753a7a2b586756572a3723172b052a051b3a03270b2107210b0a7b1a571a5a175a372a172a072b052b27172a032707120))).map Grid.toRows)
private def box30328_21_gram472_run0 : Option (Grid 12) := box30328_21_gram472_run0Rows.map Grid.ofRows
private theorem box30328_21_gram472_run0_eq : (box30328_21_gram471_left.bind (run row30328Orientation.signs 32 0x653265707630321063b86583865365726372607272a032a03170b310531063b8a0b753a7a2b586756572a3723172b052a051b3a03270b2107210b0a7b1a571a5a175a372a172a072b052b27172a032707120)) = box30328_21_gram472_run0 := by decide +kernel

private def box30328_21_gram472_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram472_run0.bind (run row30328Orientation.signs 9 0x653265707630321063b86583865365726372))).map Grid.toRows)
private def box30328_21_gram472_run32 : Option (Grid 12) := box30328_21_gram472_run32Rows.map Grid.ofRows
private theorem box30328_21_gram472_run32_eq : (box30328_21_gram472_run0.bind (run row30328Orientation.signs 9 0x653265707630321063b86583865365726372)) = box30328_21_gram472_run32 := by decide +kernel

private theorem box30328_21_gram472_run : box30328_21_gram471_left.bind (run row30328Orientation.signs 41 0x653265707630321063b86583865365726372607272a032a03170b310531063b8a0b753a7a2b586756572a3723172b052a051b3a03270b2107210b0a7b1a571a5a175a372a172a072b052b27172a032707120) = box30328_21_gram472_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x653265707630321063b86583865365726372607272a032a03170b310531063b8a0b753a7a2b586756572a3723172b052a051b3a03270b2107210b0a7b1a571a5a175a372a172a072b052b27172a032707120 box30328_21_gram472_run0_eq (box30328_21_gram472_run32_eq)

def box30328_21_gram472 : Tree 12 := .close 41 0x653265707630321063b86583865365726372607272a032a03170b310531063b8a0b753a7a2b586756572a3723172b052a051b3a03270b2107210b0a7b1a571a5a175a372a172a072b052b27172a032707120
private theorem box30328_21_gram472_checked : box30328_21_gram472.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram471_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram472_run (by decide +kernel)

private def box30328_21_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram471_right.bind (run row30328Orientation.signs 32 0x763063b8b3a586536572a372637272a032a0531063b831b753a7a2b5b3a5b1a571a5a175a372a172a072607272a086505320a1207120b21053a7b0a7a07380736572a372a072607232707230))).map Grid.toRows)
private def box30328_21_gram473_run0 : Option (Grid 12) := box30328_21_gram473_run0Rows.map Grid.ofRows
private theorem box30328_21_gram473_run0_eq : (box30328_21_gram471_right.bind (run row30328Orientation.signs 32 0x763063b8b3a586536572a372637272a032a0531063b831b753a7a2b5b3a5b1a571a5a175a372a172a072607272a086505320a1207120b21053a7b0a7a07380736572a372a072607232707230)) = box30328_21_gram473_run0 := by decide +kernel

private def box30328_21_gram473_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram473_run0.bind (run row30328Orientation.signs 6 0x763063b8b3a586536572a372))).map Grid.toRows)
private def box30328_21_gram473_run32 : Option (Grid 12) := box30328_21_gram473_run32Rows.map Grid.ofRows
private theorem box30328_21_gram473_run32_eq : (box30328_21_gram473_run0.bind (run row30328Orientation.signs 6 0x763063b8b3a586536572a372)) = box30328_21_gram473_run32 := by decide +kernel

private theorem box30328_21_gram473_run : box30328_21_gram471_right.bind (run row30328Orientation.signs 38 0x763063b8b3a586536572a372637272a032a0531063b831b753a7a2b5b3a5b1a571a5a175a372a172a072607272a086505320a1207120b21053a7b0a7a07380736572a372a072607232707230) = box30328_21_gram473_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x763063b8b3a586536572a372637272a032a0531063b831b753a7a2b5b3a5b1a571a5a175a372a172a072607272a086505320a1207120b21053a7b0a7a07380736572a372a072607232707230 box30328_21_gram473_run0_eq (box30328_21_gram473_run32_eq)

def box30328_21_gram473 : Tree 12 := .close 38 0x763063b8b3a586536572a372637272a032a0531063b831b753a7a2b5b3a5b1a571a5a175a372a172a072607272a086505320a1207120b21053a7b0a7a07380736572a372a072607232707230
private theorem box30328_21_gram473_checked : box30328_21_gram473.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram471_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram473_run (by decide +kernel)

def box30328_21_gram471 : Tree 12 := .split 11 0xa0b571a5b052a1b7b2a672a071203120a0b5b0522150 0 7 (127832457398717) box30328_21_gram472 box30328_21_gram473
private theorem box30328_21_gram471_checked : box30328_21_gram471.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram469_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram471_run box30328_21_gram471_left_eq box30328_21_gram471_right_eq box30328_21_gram472_checked box30328_21_gram473_checked

def box30328_21_gram469 : Tree 12 := .split 4 0x65a7b3a787b5ba75 0 5 (127832457398717) box30328_21_gram470 box30328_21_gram471
private theorem box30328_21_gram469_checked : box30328_21_gram469.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram461_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram469_run box30328_21_gram469_left_eq box30328_21_gram469_right_eq box30328_21_gram470_checked box30328_21_gram471_checked

def box30328_21_gram461 : Tree 12 := .split 0 0x0 5 7 (-144809477712410) box30328_21_gram462 box30328_21_gram469
private theorem box30328_21_gram461_checked : box30328_21_gram461.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram460_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram461_run box30328_21_gram461_left_eq box30328_21_gram461_right_eq box30328_21_gram462_checked box30328_21_gram469_checked

private def box30328_21_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram460_right.bind (run row30328Orientation.signs 14 0xa07272a0a07272a0a07272a06372a07272a03270a0738073a0727230))).map Grid.toRows)
private def box30328_21_gram474_run0 : Option (Grid 12) := box30328_21_gram474_run0Rows.map Grid.ofRows
private theorem box30328_21_gram474_run0_eq : (box30328_21_gram460_right.bind (run row30328Orientation.signs 14 0xa07272a0a07272a0a07272a06372a07272a03270a0738073a0727230)) = box30328_21_gram474_run0 := by decide +kernel

private theorem box30328_21_gram474_run : box30328_21_gram460_right.bind (run row30328Orientation.signs 14 0xa07272a0a07272a0a07272a06372a07272a03270a0738073a0727230) = box30328_21_gram474_run0 :=
  box30328_21_gram474_run0_eq

private def box30328_21_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram474_run0 0 0 5 7 (-144809477712410) false).map Grid.toRows)
private def box30328_21_gram474_left : Option (Grid 12) := box30328_21_gram474_leftRows.map Grid.ofRows
private theorem box30328_21_gram474_left_eq : splitChild? row30328Orientation.signs box30328_21_gram474_run0 0 0 5 7 (-144809477712410) false = box30328_21_gram474_left := by decide +kernel

private def box30328_21_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram474_run0 0 0 5 7 (-144809477712410) true).map Grid.toRows)
private def box30328_21_gram474_right : Option (Grid 12) := box30328_21_gram474_rightRows.map Grid.ofRows
private theorem box30328_21_gram474_right_eq : splitChild? row30328Orientation.signs box30328_21_gram474_run0 0 0 5 7 (-144809477712410) true = box30328_21_gram474_right := by decide +kernel

private def box30328_21_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram474_left.bind (run row30328Orientation.signs 32 0x60b8b08780b6b0768765b0738073607387637063637087307630652063b8876560738653b3a0637086506520532063b853b780b6a0b56073a372b0526052b3a0b2a072a03270865063b880b6a0b56572a372b052b3a0b2a072a08650a0b5a372b052605272a03270b210b2a7b0a7b0a5ba756572a07272a0))).map Grid.toRows)
private def box30328_21_gram475_run0 : Option (Grid 12) := box30328_21_gram475_run0Rows.map Grid.ofRows
private theorem box30328_21_gram475_run0_eq : (box30328_21_gram474_left.bind (run row30328Orientation.signs 32 0x60b8b08780b6b0768765b0738073607387637063637087307630652063b8876560738653b3a0637086506520532063b853b780b6a0b56073a372b0526052b3a0b2a072a03270865063b880b6a0b56572a372b052b3a0b2a072a08650a0b5a372b052605272a03270b210b2a7b0a7b0a5ba756572a07272a0)) = box30328_21_gram475_run0 := by decide +kernel

private def box30328_21_gram475_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram475_run0.bind (run row30328Orientation.signs 28 0x60b8b08780b6b0768765b0738073607387637063637087307630652063b8876560738653b3a0637086506520532063b853b780b6a0b56073))).map Grid.toRows)
private def box30328_21_gram475_run32 : Option (Grid 12) := box30328_21_gram475_run32Rows.map Grid.ofRows
private theorem box30328_21_gram475_run32_eq : (box30328_21_gram475_run0.bind (run row30328Orientation.signs 28 0x60b8b08780b6b0768765b0738073607387637063637087307630652063b8876560738653b3a0637086506520532063b853b780b6a0b56073)) = box30328_21_gram475_run32 := by decide +kernel

private theorem box30328_21_gram475_run : box30328_21_gram474_left.bind (run row30328Orientation.signs 60 0x60b8b08780b6b0768765b0738073607387637063637087307630652063b8876560738653b3a0637086506520532063b853b780b6a0b56073a372b0526052b3a0b2a072a03270865063b880b6a0b56572a372b052b3a0b2a072a08650a0b5a372b052605272a03270b210b2a7b0a7b0a5ba756572a07272a0) = box30328_21_gram475_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0x60b8b08780b6b0768765b0738073607387637063637087307630652063b8876560738653b3a0637086506520532063b853b780b6a0b56073a372b0526052b3a0b2a072a03270865063b880b6a0b56572a372b052b3a0b2a072a08650a0b5a372b052605272a03270b210b2a7b0a7b0a5ba756572a07272a0 box30328_21_gram475_run0_eq (box30328_21_gram475_run32_eq)

def box30328_21_gram475 : Tree 12 := .close 60 0x60b8b08780b6b0768765b0738073607387637063637087307630652063b8876560738653b3a0637086506520532063b853b780b6a0b56073a372b0526052b3a0b2a072a03270865063b880b6a0b56572a372b052b3a0b2a072a08650a0b5a372b052605272a03270b210b2a7b0a7b0a5ba756572a07272a0
private theorem box30328_21_gram475_checked : box30328_21_gram475.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram474_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram475_run (by decide +kernel)

private def box30328_21_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram474_right.bind (run row30328Orientation.signs 28 0x763063b8b3878675873065206073805263b882b6b3a08650825082308073a372b0526052327065a7b3a7b2a7b0a7b2a687b5ba75a6726572))).map Grid.toRows)
private def box30328_21_gram476_run0 : Option (Grid 12) := box30328_21_gram476_run0Rows.map Grid.ofRows
private theorem box30328_21_gram476_run0_eq : (box30328_21_gram474_right.bind (run row30328Orientation.signs 28 0x763063b8b3878675873065206073805263b882b6b3a08650825082308073a372b0526052327065a7b3a7b2a7b0a7b2a687b5ba75a6726572)) = box30328_21_gram476_run0 := by decide +kernel

private theorem box30328_21_gram476_run : box30328_21_gram474_right.bind (run row30328Orientation.signs 28 0x763063b8b3878675873065206073805263b882b6b3a08650825082308073a372b0526052327065a7b3a7b2a7b0a7b2a687b5ba75a6726572) = box30328_21_gram476_run0 :=
  box30328_21_gram476_run0_eq

def box30328_21_gram476 : Tree 12 := .close 28 0x763063b8b3878675873065206073805263b882b6b3a08650825082308073a372b0526052327065a7b3a7b2a7b0a7b2a687b5ba75a6726572
private theorem box30328_21_gram476_checked : box30328_21_gram476.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram474_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram476_run (by decide +kernel)

def box30328_21_gram474 : Tree 12 := .split 14 0xa07272a0a07272a0a07272a06372a07272a03270a0738073a0727230 5 7 (-144809477712410) box30328_21_gram475 box30328_21_gram476
private theorem box30328_21_gram474_checked : box30328_21_gram474.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram460_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram474_run box30328_21_gram474_left_eq box30328_21_gram474_right_eq box30328_21_gram475_checked box30328_21_gram476_checked

def box30328_21_gram460 : Tree 12 := .split 1 0x2150 0 7 (139263774643868) box30328_21_gram461 box30328_21_gram474
theorem box30328_21_gram460_checked : box30328_21_gram460.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram459_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram460_run box30328_21_gram460_left_eq box30328_21_gram460_right_eq box30328_21_gram461_checked box30328_21_gram474_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
