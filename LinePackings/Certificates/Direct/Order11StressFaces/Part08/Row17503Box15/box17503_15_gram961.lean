module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_15_gram961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram960_left.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_15_gram961_run0 : Option (Grid 11) := box17503_15_gram961_run0Rows.map Grid.ofRows
private theorem box17503_15_gram961_run0_eq : (box17503_15_gram960_left.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_15_gram961_run0 := by decide +kernel

private theorem box17503_15_gram961_run : box17503_15_gram960_left.bind (run row17503Orientation.signs 1 0x91a4) = box17503_15_gram961_run0 :=
  box17503_15_gram961_run0_eq

private def box17503_15_gram961_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram961_run0 0 0 8 10 (-127423732327198) false).map Grid.toRows)
private def box17503_15_gram961_left : Option (Grid 11) := box17503_15_gram961_leftRows.map Grid.ofRows
private theorem box17503_15_gram961_left_eq : splitChild? row17503Orientation.signs box17503_15_gram961_run0 0 0 8 10 (-127423732327198) false = box17503_15_gram961_left := by decide +kernel

private def box17503_15_gram961_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram961_run0 0 0 8 10 (-127423732327198) true).map Grid.toRows)
private def box17503_15_gram961_right : Option (Grid 11) := box17503_15_gram961_rightRows.map Grid.ofRows
private theorem box17503_15_gram961_right_eq : splitChild? row17503Orientation.signs box17503_15_gram961_run0 0 0 8 10 (-127423732327198) true = box17503_15_gram961_right := by decide +kernel

private def box17503_15_gram962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram961_left.bind (run row17503Orientation.signs 5 0x9041408182a5a28584a1))).map Grid.toRows)
private def box17503_15_gram962_run0 : Option (Grid 11) := box17503_15_gram962_run0Rows.map Grid.ofRows
private theorem box17503_15_gram962_run0_eq : (box17503_15_gram961_left.bind (run row17503Orientation.signs 5 0x9041408182a5a28584a1)) = box17503_15_gram962_run0 := by decide +kernel

private theorem box17503_15_gram962_run : box17503_15_gram961_left.bind (run row17503Orientation.signs 5 0x9041408182a5a28584a1) = box17503_15_gram962_run0 :=
  box17503_15_gram962_run0_eq

private def box17503_15_gram962_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram962_run0 0 0 1 8 (81750876334516) false).map Grid.toRows)
private def box17503_15_gram962_left : Option (Grid 11) := box17503_15_gram962_leftRows.map Grid.ofRows
private theorem box17503_15_gram962_left_eq : splitChild? row17503Orientation.signs box17503_15_gram962_run0 0 0 1 8 (81750876334516) false = box17503_15_gram962_left := by decide +kernel

private def box17503_15_gram962_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram962_run0 0 0 1 8 (81750876334516) true).map Grid.toRows)
private def box17503_15_gram962_right : Option (Grid 11) := box17503_15_gram962_rightRows.map Grid.ofRows
private theorem box17503_15_gram962_right_eq : splitChild? row17503Orientation.signs box17503_15_gram962_run0 0 0 1 8 (81750876334516) true = box17503_15_gram962_right := by decide +kernel

private def box17503_15_gram963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram962_left.bind (run row17503Orientation.signs 8 0x849091a4a9809081408191a4a9818031))).map Grid.toRows)
private def box17503_15_gram963_run0 : Option (Grid 11) := box17503_15_gram963_run0Rows.map Grid.ofRows
private theorem box17503_15_gram963_run0_eq : (box17503_15_gram962_left.bind (run row17503Orientation.signs 8 0x849091a4a9809081408191a4a9818031)) = box17503_15_gram963_run0 := by decide +kernel

private theorem box17503_15_gram963_run : box17503_15_gram962_left.bind (run row17503Orientation.signs 8 0x849091a4a9809081408191a4a9818031) = box17503_15_gram963_run0 :=
  box17503_15_gram963_run0_eq

private def box17503_15_gram963_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram963_run0 0 0 1 10 (164259653656738) false).map Grid.toRows)
private def box17503_15_gram963_left : Option (Grid 11) := box17503_15_gram963_leftRows.map Grid.ofRows
private theorem box17503_15_gram963_left_eq : splitChild? row17503Orientation.signs box17503_15_gram963_run0 0 0 1 10 (164259653656738) false = box17503_15_gram963_left := by decide +kernel

private def box17503_15_gram963_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram963_run0 0 0 1 10 (164259653656738) true).map Grid.toRows)
private def box17503_15_gram963_right : Option (Grid 11) := box17503_15_gram963_rightRows.map Grid.ofRows
private theorem box17503_15_gram963_right_eq : splitChild? row17503Orientation.signs box17503_15_gram963_run0 0 0 1 10 (164259653656738) true = box17503_15_gram963_right := by decide +kernel

private def box17503_15_gram964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram963_left.bind (run row17503Orientation.signs 8 0x842082a9429682a5a2854081a941a84192a042a084906480918090a28692905292a182a02180a28582a021a0a2856052408184a082a0958050a8a081a041))).map Grid.toRows)
private def box17503_15_gram964_run0 : Option (Grid 11) := box17503_15_gram964_run0Rows.map Grid.ofRows
private theorem box17503_15_gram964_run0_eq : (box17503_15_gram963_left.bind (run row17503Orientation.signs 8 0x842082a9429682a5a2854081a941a84192a042a084906480918090a28692905292a182a02180a28582a021a0a2856052408184a082a0958050a8a081a041)) = box17503_15_gram964_run0 := by decide +kernel

private def box17503_15_gram964_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram964_run0.bind (run row17503Orientation.signs 8 0x842082a9429682a5a2854081a941a84192a042a084906480918090a28692905292a182a02180a28582a021a0a285))).map Grid.toRows)
private def box17503_15_gram964_run8 : Option (Grid 11) := box17503_15_gram964_run8Rows.map Grid.ofRows
private theorem box17503_15_gram964_run8_eq : (box17503_15_gram964_run0.bind (run row17503Orientation.signs 8 0x842082a9429682a5a2854081a941a84192a042a084906480918090a28692905292a182a02180a28582a021a0a285)) = box17503_15_gram964_run8 := by decide +kernel

private def box17503_15_gram964_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram964_run8.bind (run row17503Orientation.signs 8 0x842082a9429682a5a2854081a941a84192a042a084906480918090a28692))).map Grid.toRows)
private def box17503_15_gram964_run16 : Option (Grid 11) := box17503_15_gram964_run16Rows.map Grid.ofRows
private theorem box17503_15_gram964_run16_eq : (box17503_15_gram964_run8.bind (run row17503Orientation.signs 8 0x842082a9429682a5a2854081a941a84192a042a084906480918090a28692)) = box17503_15_gram964_run16 := by decide +kernel

private def box17503_15_gram964_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram964_run16.bind (run row17503Orientation.signs 7 0x842082a9429682a5a2854081a941))).map Grid.toRows)
private def box17503_15_gram964_run24 : Option (Grid 11) := box17503_15_gram964_run24Rows.map Grid.ofRows
private theorem box17503_15_gram964_run24_eq : (box17503_15_gram964_run16.bind (run row17503Orientation.signs 7 0x842082a9429682a5a2854081a941)) = box17503_15_gram964_run24 := by decide +kernel

private theorem box17503_15_gram964_run : box17503_15_gram963_left.bind (run row17503Orientation.signs 31 0x842082a9429682a5a2854081a941a84192a042a084906480918090a28692905292a182a02180a28582a021a0a2856052408184a082a0958050a8a081a041) = box17503_15_gram964_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x842082a9429682a5a2854081a941a84192a042a084906480918090a28692905292a182a02180a28582a021a0a2856052408184a082a0958050a8a081a041 box17503_15_gram964_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x842082a9429682a5a2854081a941a84192a042a084906480918090a28692905292a182a02180a28582a021a0a285 box17503_15_gram964_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x842082a9429682a5a2854081a941a84192a042a084906480918090a28692 box17503_15_gram964_run16_eq (box17503_15_gram964_run24_eq)))

def box17503_15_gram964 : Tree 11 := .close 31 0x842082a9429682a5a2854081a941a84192a042a084906480918090a28692905292a182a02180a28582a021a0a2856052408184a082a0958050a8a081a041
private theorem box17503_15_gram964_checked : box17503_15_gram964.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram963_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram964_run (by decide +kernel)

private def box17503_15_gram965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram963_right.bind (run row17503Orientation.signs 8 0x6052867150a86194a081a041408187a184a1))).map Grid.toRows)
private def box17503_15_gram965_run0 : Option (Grid 11) := box17503_15_gram965_run0Rows.map Grid.ofRows
private theorem box17503_15_gram965_run0_eq : (box17503_15_gram963_right.bind (run row17503Orientation.signs 8 0x6052867150a86194a081a041408187a184a1)) = box17503_15_gram965_run0 := by decide +kernel

private def box17503_15_gram965_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram965_run0.bind (run row17503Orientation.signs 1 0x6052))).map Grid.toRows)
private def box17503_15_gram965_run8 : Option (Grid 11) := box17503_15_gram965_run8Rows.map Grid.ofRows
private theorem box17503_15_gram965_run8_eq : (box17503_15_gram965_run0.bind (run row17503Orientation.signs 1 0x6052)) = box17503_15_gram965_run8 := by decide +kernel

private theorem box17503_15_gram965_run : box17503_15_gram963_right.bind (run row17503Orientation.signs 9 0x6052867150a86194a081a041408187a184a1) = box17503_15_gram965_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x6052867150a86194a081a041408187a184a1 box17503_15_gram965_run0_eq (box17503_15_gram965_run8_eq)

private def box17503_15_gram965_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram965_run8 0 0 8 10 (-139702372770378) false).map Grid.toRows)
private def box17503_15_gram965_left : Option (Grid 11) := box17503_15_gram965_leftRows.map Grid.ofRows
private theorem box17503_15_gram965_left_eq : splitChild? row17503Orientation.signs box17503_15_gram965_run8 0 0 8 10 (-139702372770378) false = box17503_15_gram965_left := by decide +kernel

private def box17503_15_gram965_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram965_run8 0 0 8 10 (-139702372770378) true).map Grid.toRows)
private def box17503_15_gram965_right : Option (Grid 11) := box17503_15_gram965_rightRows.map Grid.ofRows
private theorem box17503_15_gram965_right_eq : splitChild? row17503Orientation.signs box17503_15_gram965_run8 0 0 8 10 (-139702372770378) true = box17503_15_gram965_right := by decide +kernel

private def box17503_15_gram966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram965_left.bind (run row17503Orientation.signs 8 0xa285a24121808240842042969281428182a042a06480218091a886a782a5a28591a487a1408184a0))).map Grid.toRows)
private def box17503_15_gram966_run0 : Option (Grid 11) := box17503_15_gram966_run0Rows.map Grid.ofRows
private theorem box17503_15_gram966_run0_eq : (box17503_15_gram965_left.bind (run row17503Orientation.signs 8 0xa285a24121808240842042969281428182a042a06480218091a886a782a5a28591a487a1408184a0)) = box17503_15_gram966_run0 := by decide +kernel

private def box17503_15_gram966_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram966_run0.bind (run row17503Orientation.signs 8 0xa285a24121808240842042969281428182a042a064802180))).map Grid.toRows)
private def box17503_15_gram966_run8 : Option (Grid 11) := box17503_15_gram966_run8Rows.map Grid.ofRows
private theorem box17503_15_gram966_run8_eq : (box17503_15_gram966_run0.bind (run row17503Orientation.signs 8 0xa285a24121808240842042969281428182a042a064802180)) = box17503_15_gram966_run8 := by decide +kernel

private def box17503_15_gram966_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram966_run8.bind (run row17503Orientation.signs 4 0xa285a24121808240))).map Grid.toRows)
private def box17503_15_gram966_run16 : Option (Grid 11) := box17503_15_gram966_run16Rows.map Grid.ofRows
private theorem box17503_15_gram966_run16_eq : (box17503_15_gram966_run8.bind (run row17503Orientation.signs 4 0xa285a24121808240)) = box17503_15_gram966_run16 := by decide +kernel

private theorem box17503_15_gram966_run : box17503_15_gram965_left.bind (run row17503Orientation.signs 20 0xa285a24121808240842042969281428182a042a06480218091a886a782a5a28591a487a1408184a0) = box17503_15_gram966_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa285a24121808240842042969281428182a042a06480218091a886a782a5a28591a487a1408184a0 box17503_15_gram966_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa285a24121808240842042969281428182a042a064802180 box17503_15_gram966_run8_eq (box17503_15_gram966_run16_eq))

def box17503_15_gram966 : Tree 11 := .close 20 0xa285a24121808240842042969281428182a042a06480218091a886a782a5a28591a487a1408184a0
private theorem box17503_15_gram966_checked : box17503_15_gram966.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram965_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram966_run (by decide +kernel)

private def box17503_15_gram967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram965_right.bind (run row17503Orientation.signs 8 0xa042408184204296a28592a1408184a082a042a021a06480a2856052408184a082a050a8a081))).map Grid.toRows)
private def box17503_15_gram967_run0 : Option (Grid 11) := box17503_15_gram967_run0Rows.map Grid.ofRows
private theorem box17503_15_gram967_run0_eq : (box17503_15_gram965_right.bind (run row17503Orientation.signs 8 0xa042408184204296a28592a1408184a082a042a021a06480a2856052408184a082a050a8a081)) = box17503_15_gram967_run0 := by decide +kernel

private def box17503_15_gram967_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram967_run0.bind (run row17503Orientation.signs 8 0xa042408184204296a28592a1408184a082a042a021a0))).map Grid.toRows)
private def box17503_15_gram967_run8 : Option (Grid 11) := box17503_15_gram967_run8Rows.map Grid.ofRows
private theorem box17503_15_gram967_run8_eq : (box17503_15_gram967_run0.bind (run row17503Orientation.signs 8 0xa042408184204296a28592a1408184a082a042a021a0)) = box17503_15_gram967_run8 := by decide +kernel

private def box17503_15_gram967_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram967_run8.bind (run row17503Orientation.signs 3 0xa04240818420))).map Grid.toRows)
private def box17503_15_gram967_run16 : Option (Grid 11) := box17503_15_gram967_run16Rows.map Grid.ofRows
private theorem box17503_15_gram967_run16_eq : (box17503_15_gram967_run8.bind (run row17503Orientation.signs 3 0xa04240818420)) = box17503_15_gram967_run16 := by decide +kernel

private theorem box17503_15_gram967_run : box17503_15_gram965_right.bind (run row17503Orientation.signs 19 0xa042408184204296a28592a1408184a082a042a021a06480a2856052408184a082a050a8a081) = box17503_15_gram967_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa042408184204296a28592a1408184a082a042a021a06480a2856052408184a082a050a8a081 box17503_15_gram967_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa042408184204296a28592a1408184a082a042a021a0 box17503_15_gram967_run8_eq (box17503_15_gram967_run16_eq))

def box17503_15_gram967 : Tree 11 := .close 19 0xa042408184204296a28592a1408184a082a042a021a06480a2856052408184a082a050a8a081
private theorem box17503_15_gram967_checked : box17503_15_gram967.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram965_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram967_run (by decide +kernel)

def box17503_15_gram965 : Tree 11 := .split 9 0x6052867150a86194a081a041408187a184a1 8 10 (-139702372770378) box17503_15_gram966 box17503_15_gram967
private theorem box17503_15_gram965_checked : box17503_15_gram965.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram963_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram965_run box17503_15_gram965_left_eq box17503_15_gram965_right_eq box17503_15_gram966_checked box17503_15_gram967_checked

def box17503_15_gram963 : Tree 11 := .split 8 0x849091a4a9809081408191a4a9818031 1 10 (164259653656738) box17503_15_gram964 box17503_15_gram965
private theorem box17503_15_gram963_checked : box17503_15_gram963.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram962_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram963_run box17503_15_gram963_left_eq box17503_15_gram963_right_eq box17503_15_gram964_checked box17503_15_gram965_checked

private def box17503_15_gram968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram962_right.bind (run row17503Orientation.signs 8 0x8490908191a4a980908191a8a0818031))).map Grid.toRows)
private def box17503_15_gram968_run0 : Option (Grid 11) := box17503_15_gram968_run0Rows.map Grid.ofRows
private theorem box17503_15_gram968_run0_eq : (box17503_15_gram962_right.bind (run row17503Orientation.signs 8 0x8490908191a4a980908191a8a0818031)) = box17503_15_gram968_run0 := by decide +kernel

private theorem box17503_15_gram968_run : box17503_15_gram962_right.bind (run row17503Orientation.signs 8 0x8490908191a4a980908191a8a0818031) = box17503_15_gram968_run0 :=
  box17503_15_gram968_run0_eq

private def box17503_15_gram968_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram968_run0 0 0 1 10 (164259653656738) false).map Grid.toRows)
private def box17503_15_gram968_left : Option (Grid 11) := box17503_15_gram968_leftRows.map Grid.ofRows
private theorem box17503_15_gram968_left_eq : splitChild? row17503Orientation.signs box17503_15_gram968_run0 0 0 1 10 (164259653656738) false = box17503_15_gram968_left := by decide +kernel

private def box17503_15_gram968_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram968_run0 0 0 1 10 (164259653656738) true).map Grid.toRows)
private def box17503_15_gram968_right : Option (Grid 11) := box17503_15_gram968_rightRows.map Grid.ofRows
private theorem box17503_15_gram968_right_eq : splitChild? row17503Orientation.signs box17503_15_gram968_run0 0 0 1 10 (164259653656738) true = box17503_15_gram968_right := by decide +kernel

private def box17503_15_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram968_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_15_gram969_run0 : Option (Grid 11) := box17503_15_gram969_run0Rows.map Grid.ofRows
private theorem box17503_15_gram969_run0_eq : (box17503_15_gram968_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_15_gram969_run0 := by decide +kernel

private theorem box17503_15_gram969_run : box17503_15_gram968_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_15_gram969_run0 :=
  box17503_15_gram969_run0_eq

private def box17503_15_gram969_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram969_run0 0 0 8 10 (-139702372770378) false).map Grid.toRows)
private def box17503_15_gram969_left : Option (Grid 11) := box17503_15_gram969_leftRows.map Grid.ofRows
private theorem box17503_15_gram969_left_eq : splitChild? row17503Orientation.signs box17503_15_gram969_run0 0 0 8 10 (-139702372770378) false = box17503_15_gram969_left := by decide +kernel

private def box17503_15_gram969_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram969_run0 0 0 8 10 (-139702372770378) true).map Grid.toRows)
private def box17503_15_gram969_right : Option (Grid 11) := box17503_15_gram969_rightRows.map Grid.ofRows
private theorem box17503_15_gram969_right_eq : splitChild? row17503Orientation.signs box17503_15_gram969_run0 0 0 8 10 (-139702372770378) true = box17503_15_gram969_right := by decide +kernel

private def box17503_15_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram969_left.bind (run row17503Orientation.signs 8 0xa421218082404296a285648286716480428082404296619492a14281867164806120421061946052218064a991a850a886a782a5718387a184a1a081a980))).map Grid.toRows)
private def box17503_15_gram970_run0 : Option (Grid 11) := box17503_15_gram970_run0Rows.map Grid.ofRows
private theorem box17503_15_gram970_run0_eq : (box17503_15_gram969_left.bind (run row17503Orientation.signs 8 0xa421218082404296a285648286716480428082404296619492a14281867164806120421061946052218064a991a850a886a782a5718387a184a1a081a980)) = box17503_15_gram970_run0 := by decide +kernel

private def box17503_15_gram970_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram970_run0.bind (run row17503Orientation.signs 8 0xa421218082404296a285648286716480428082404296619492a14281867164806120421061946052218064a991a8))).map Grid.toRows)
private def box17503_15_gram970_run8 : Option (Grid 11) := box17503_15_gram970_run8Rows.map Grid.ofRows
private theorem box17503_15_gram970_run8_eq : (box17503_15_gram970_run0.bind (run row17503Orientation.signs 8 0xa421218082404296a285648286716480428082404296619492a14281867164806120421061946052218064a991a8)) = box17503_15_gram970_run8 := by decide +kernel

private def box17503_15_gram970_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram970_run8.bind (run row17503Orientation.signs 8 0xa421218082404296a285648286716480428082404296619492a142818671))).map Grid.toRows)
private def box17503_15_gram970_run16 : Option (Grid 11) := box17503_15_gram970_run16Rows.map Grid.ofRows
private theorem box17503_15_gram970_run16_eq : (box17503_15_gram970_run8.bind (run row17503Orientation.signs 8 0xa421218082404296a285648286716480428082404296619492a142818671)) = box17503_15_gram970_run16 := by decide +kernel

private def box17503_15_gram970_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram970_run16.bind (run row17503Orientation.signs 7 0xa421218082404296a28564828671))).map Grid.toRows)
private def box17503_15_gram970_run24 : Option (Grid 11) := box17503_15_gram970_run24Rows.map Grid.ofRows
private theorem box17503_15_gram970_run24_eq : (box17503_15_gram970_run16.bind (run row17503Orientation.signs 7 0xa421218082404296a28564828671)) = box17503_15_gram970_run24 := by decide +kernel

private theorem box17503_15_gram970_run : box17503_15_gram969_left.bind (run row17503Orientation.signs 31 0xa421218082404296a285648286716480428082404296619492a14281867164806120421061946052218064a991a850a886a782a5718387a184a1a081a980) = box17503_15_gram970_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa421218082404296a285648286716480428082404296619492a14281867164806120421061946052218064a991a850a886a782a5718387a184a1a081a980 box17503_15_gram970_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa421218082404296a285648286716480428082404296619492a14281867164806120421061946052218064a991a8 box17503_15_gram970_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa421218082404296a285648286716480428082404296619492a142818671 box17503_15_gram970_run16_eq (box17503_15_gram970_run24_eq)))

def box17503_15_gram970 : Tree 11 := .close 31 0xa421218082404296a285648286716480428082404296619492a14281867164806120421061946052218064a991a850a886a782a5718387a184a1a081a980
private theorem box17503_15_gram970_checked : box17503_15_gram970.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram969_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram970_run (by decide +kernel)

private def box17503_15_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram969_right.bind (run row17503Orientation.signs 3 0x605250a8a081))).map Grid.toRows)
private def box17503_15_gram971_run0 : Option (Grid 11) := box17503_15_gram971_run0Rows.map Grid.ofRows
private theorem box17503_15_gram971_run0_eq : (box17503_15_gram969_right.bind (run row17503Orientation.signs 3 0x605250a8a081)) = box17503_15_gram971_run0 := by decide +kernel

private theorem box17503_15_gram971_run : box17503_15_gram969_right.bind (run row17503Orientation.signs 3 0x605250a8a081) = box17503_15_gram971_run0 :=
  box17503_15_gram971_run0_eq

private def box17503_15_gram971_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram971_run0 0 0 1 8 (93685346199692) false).map Grid.toRows)
private def box17503_15_gram971_left : Option (Grid 11) := box17503_15_gram971_leftRows.map Grid.ofRows
private theorem box17503_15_gram971_left_eq : splitChild? row17503Orientation.signs box17503_15_gram971_run0 0 0 1 8 (93685346199692) false = box17503_15_gram971_left := by decide +kernel

private def box17503_15_gram971_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram971_run0 0 0 1 8 (93685346199692) true).map Grid.toRows)
private def box17503_15_gram971_right : Option (Grid 11) := box17503_15_gram971_rightRows.map Grid.ofRows
private theorem box17503_15_gram971_right_eq : splitChild? row17503Orientation.signs box17503_15_gram971_run0 0 0 1 8 (93685346199692) true = box17503_15_gram971_right := by decide +kernel

private def box17503_15_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram971_left.bind (run row17503Orientation.signs 8 0x109891a490a2905292a1a920a28592a1a25182a0a9809580218051a890a851a4a08190818031))).map Grid.toRows)
private def box17503_15_gram972_run0 : Option (Grid 11) := box17503_15_gram972_run0Rows.map Grid.ofRows
private theorem box17503_15_gram972_run0_eq : (box17503_15_gram971_left.bind (run row17503Orientation.signs 8 0x109891a490a2905292a1a920a28592a1a25182a0a9809580218051a890a851a4a08190818031)) = box17503_15_gram972_run0 := by decide +kernel

private def box17503_15_gram972_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram972_run0.bind (run row17503Orientation.signs 8 0x109891a490a2905292a1a920a28592a1a25182a0a980))).map Grid.toRows)
private def box17503_15_gram972_run8 : Option (Grid 11) := box17503_15_gram972_run8Rows.map Grid.ofRows
private theorem box17503_15_gram972_run8_eq : (box17503_15_gram972_run0.bind (run row17503Orientation.signs 8 0x109891a490a2905292a1a920a28592a1a25182a0a980)) = box17503_15_gram972_run8 := by decide +kernel

private def box17503_15_gram972_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram972_run8.bind (run row17503Orientation.signs 3 0x109891a490a2))).map Grid.toRows)
private def box17503_15_gram972_run16 : Option (Grid 11) := box17503_15_gram972_run16Rows.map Grid.ofRows
private theorem box17503_15_gram972_run16_eq : (box17503_15_gram972_run8.bind (run row17503Orientation.signs 3 0x109891a490a2)) = box17503_15_gram972_run16 := by decide +kernel

private theorem box17503_15_gram972_run : box17503_15_gram971_left.bind (run row17503Orientation.signs 19 0x109891a490a2905292a1a920a28592a1a25182a0a9809580218051a890a851a4a08190818031) = box17503_15_gram972_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x109891a490a2905292a1a920a28592a1a25182a0a9809580218051a890a851a4a08190818031 box17503_15_gram972_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x109891a490a2905292a1a920a28592a1a25182a0a980 box17503_15_gram972_run8_eq (box17503_15_gram972_run16_eq))

def box17503_15_gram972 : Tree 11 := .close 19 0x109891a490a2905292a1a920a28592a1a25182a0a9809580218051a890a851a4a08190818031
private theorem box17503_15_gram972_checked : box17503_15_gram972.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram971_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram972_run (by decide +kernel)

private def box17503_15_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram971_right.bind (run row17503Orientation.signs 8 0x90525042928121808240429654a192a1428190814081a25142a08490958064802180215051a850a886a791a451a487a184a1a981a081908140818031))).map Grid.toRows)
private def box17503_15_gram973_run0 : Option (Grid 11) := box17503_15_gram973_run0Rows.map Grid.ofRows
private theorem box17503_15_gram973_run0_eq : (box17503_15_gram971_right.bind (run row17503Orientation.signs 8 0x90525042928121808240429654a192a1428190814081a25142a08490958064802180215051a850a886a791a451a487a184a1a981a081908140818031)) = box17503_15_gram973_run0 := by decide +kernel

private def box17503_15_gram973_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram973_run0.bind (run row17503Orientation.signs 8 0x90525042928121808240429654a192a1428190814081a25142a08490958064802180215051a850a886a791a4))).map Grid.toRows)
private def box17503_15_gram973_run8 : Option (Grid 11) := box17503_15_gram973_run8Rows.map Grid.ofRows
private theorem box17503_15_gram973_run8_eq : (box17503_15_gram973_run0.bind (run row17503Orientation.signs 8 0x90525042928121808240429654a192a1428190814081a25142a08490958064802180215051a850a886a791a4)) = box17503_15_gram973_run8 := by decide +kernel

private def box17503_15_gram973_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram973_run8.bind (run row17503Orientation.signs 8 0x90525042928121808240429654a192a1428190814081a25142a08490))).map Grid.toRows)
private def box17503_15_gram973_run16 : Option (Grid 11) := box17503_15_gram973_run16Rows.map Grid.ofRows
private theorem box17503_15_gram973_run16_eq : (box17503_15_gram973_run8.bind (run row17503Orientation.signs 8 0x90525042928121808240429654a192a1428190814081a25142a08490)) = box17503_15_gram973_run16 := by decide +kernel

private def box17503_15_gram973_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram973_run16.bind (run row17503Orientation.signs 6 0x905250429281218082404296))).map Grid.toRows)
private def box17503_15_gram973_run24 : Option (Grid 11) := box17503_15_gram973_run24Rows.map Grid.ofRows
private theorem box17503_15_gram973_run24_eq : (box17503_15_gram973_run16.bind (run row17503Orientation.signs 6 0x905250429281218082404296)) = box17503_15_gram973_run24 := by decide +kernel

private theorem box17503_15_gram973_run : box17503_15_gram971_right.bind (run row17503Orientation.signs 30 0x90525042928121808240429654a192a1428190814081a25142a08490958064802180215051a850a886a791a451a487a184a1a981a081908140818031) = box17503_15_gram973_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x90525042928121808240429654a192a1428190814081a25142a08490958064802180215051a850a886a791a451a487a184a1a981a081908140818031 box17503_15_gram973_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x90525042928121808240429654a192a1428190814081a25142a08490958064802180215051a850a886a791a4 box17503_15_gram973_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x90525042928121808240429654a192a1428190814081a25142a08490 box17503_15_gram973_run16_eq (box17503_15_gram973_run24_eq)))

def box17503_15_gram973 : Tree 11 := .close 30 0x90525042928121808240429654a192a1428190814081a25142a08490958064802180215051a850a886a791a451a487a184a1a981a081908140818031
private theorem box17503_15_gram973_checked : box17503_15_gram973.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram971_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram973_run (by decide +kernel)

def box17503_15_gram971 : Tree 11 := .split 3 0x605250a8a081 1 8 (93685346199692) box17503_15_gram972 box17503_15_gram973
private theorem box17503_15_gram971_checked : box17503_15_gram971.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram969_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram971_run box17503_15_gram971_left_eq box17503_15_gram971_right_eq box17503_15_gram972_checked box17503_15_gram973_checked

def box17503_15_gram969 : Tree 11 := .split 3 0xa041408184a1 8 10 (-139702372770378) box17503_15_gram970 box17503_15_gram971
private theorem box17503_15_gram969_checked : box17503_15_gram969.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram968_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram969_run box17503_15_gram969_left_eq box17503_15_gram969_right_eq box17503_15_gram970_checked box17503_15_gram971_checked

private def box17503_15_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram968_right.bind (run row17503Orientation.signs 8 0x4081867191a46194718387a184a1a041a031))).map Grid.toRows)
private def box17503_15_gram974_run0 : Option (Grid 11) := box17503_15_gram974_run0Rows.map Grid.ofRows
private theorem box17503_15_gram974_run0_eq : (box17503_15_gram968_right.bind (run row17503Orientation.signs 8 0x4081867191a46194718387a184a1a041a031)) = box17503_15_gram974_run0 := by decide +kernel

private def box17503_15_gram974_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram974_run0.bind (run row17503Orientation.signs 1 0x4081))).map Grid.toRows)
private def box17503_15_gram974_run8 : Option (Grid 11) := box17503_15_gram974_run8Rows.map Grid.ofRows
private theorem box17503_15_gram974_run8_eq : (box17503_15_gram974_run0.bind (run row17503Orientation.signs 1 0x4081)) = box17503_15_gram974_run8 := by decide +kernel

private theorem box17503_15_gram974_run : box17503_15_gram968_right.bind (run row17503Orientation.signs 9 0x4081867191a46194718387a184a1a041a031) = box17503_15_gram974_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x4081867191a46194718387a184a1a041a031 box17503_15_gram974_run0_eq (box17503_15_gram974_run8_eq)

private def box17503_15_gram974_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram974_run8 0 0 8 10 (-139702372770378) false).map Grid.toRows)
private def box17503_15_gram974_left : Option (Grid 11) := box17503_15_gram974_leftRows.map Grid.ofRows
private theorem box17503_15_gram974_left_eq : splitChild? row17503Orientation.signs box17503_15_gram974_run8 0 0 8 10 (-139702372770378) false = box17503_15_gram974_left := by decide +kernel

private def box17503_15_gram974_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram974_run8 0 0 8 10 (-139702372770378) true).map Grid.toRows)
private def box17503_15_gram974_right : Option (Grid 11) := box17503_15_gram974_rightRows.map Grid.ofRows
private theorem box17503_15_gram974_right_eq : splitChild? row17503Orientation.signs box17503_15_gram974_run8 0 0 8 10 (-139702372770378) true = box17503_15_gram974_right := by decide +kernel

private def box17503_15_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram974_left.bind (run row17503Orientation.signs 8 0x862161802180824084204296619460846152605292a1428142a06480218091a851a850a8a09886a782a5a28591a451a487a184a1a981a081))).map Grid.toRows)
private def box17503_15_gram975_run0 : Option (Grid 11) := box17503_15_gram975_run0Rows.map Grid.ofRows
private theorem box17503_15_gram975_run0_eq : (box17503_15_gram974_left.bind (run row17503Orientation.signs 8 0x862161802180824084204296619460846152605292a1428142a06480218091a851a850a8a09886a782a5a28591a451a487a184a1a981a081)) = box17503_15_gram975_run0 := by decide +kernel

private def box17503_15_gram975_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram975_run0.bind (run row17503Orientation.signs 8 0x862161802180824084204296619460846152605292a1428142a06480218091a851a850a8a09886a7))).map Grid.toRows)
private def box17503_15_gram975_run8 : Option (Grid 11) := box17503_15_gram975_run8Rows.map Grid.ofRows
private theorem box17503_15_gram975_run8_eq : (box17503_15_gram975_run0.bind (run row17503Orientation.signs 8 0x862161802180824084204296619460846152605292a1428142a06480218091a851a850a8a09886a7)) = box17503_15_gram975_run8 := by decide +kernel

private def box17503_15_gram975_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram975_run8.bind (run row17503Orientation.signs 8 0x862161802180824084204296619460846152605292a14281))).map Grid.toRows)
private def box17503_15_gram975_run16 : Option (Grid 11) := box17503_15_gram975_run16Rows.map Grid.ofRows
private theorem box17503_15_gram975_run16_eq : (box17503_15_gram975_run8.bind (run row17503Orientation.signs 8 0x862161802180824084204296619460846152605292a14281)) = box17503_15_gram975_run16 := by decide +kernel

private def box17503_15_gram975_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram975_run16.bind (run row17503Orientation.signs 4 0x8621618021808240))).map Grid.toRows)
private def box17503_15_gram975_run24 : Option (Grid 11) := box17503_15_gram975_run24Rows.map Grid.ofRows
private theorem box17503_15_gram975_run24_eq : (box17503_15_gram975_run16.bind (run row17503Orientation.signs 4 0x8621618021808240)) = box17503_15_gram975_run24 := by decide +kernel

private theorem box17503_15_gram975_run : box17503_15_gram974_left.bind (run row17503Orientation.signs 28 0x862161802180824084204296619460846152605292a1428142a06480218091a851a850a8a09886a782a5a28591a451a487a184a1a981a081) = box17503_15_gram975_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x862161802180824084204296619460846152605292a1428142a06480218091a851a850a8a09886a782a5a28591a451a487a184a1a981a081 box17503_15_gram975_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x862161802180824084204296619460846152605292a1428142a06480218091a851a850a8a09886a7 box17503_15_gram975_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x862161802180824084204296619460846152605292a14281 box17503_15_gram975_run16_eq (box17503_15_gram975_run24_eq)))

def box17503_15_gram975 : Tree 11 := .close 28 0x862161802180824084204296619460846152605292a1428142a06480218091a851a850a8a09886a782a5a28591a451a487a184a1a981a081
private theorem box17503_15_gram975_checked : box17503_15_gram975.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram974_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram975_run (by decide +kernel)

private def box17503_15_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram974_right.bind (run row17503Orientation.signs 8 0x6194648061206052867153a891a850a86194a3816480))).map Grid.toRows)
private def box17503_15_gram976_run0 : Option (Grid 11) := box17503_15_gram976_run0Rows.map Grid.ofRows
private theorem box17503_15_gram976_run0_eq : (box17503_15_gram974_right.bind (run row17503Orientation.signs 8 0x6194648061206052867153a891a850a86194a3816480)) = box17503_15_gram976_run0 := by decide +kernel

private def box17503_15_gram976_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram976_run0.bind (run row17503Orientation.signs 3 0x619464806120))).map Grid.toRows)
private def box17503_15_gram976_run8 : Option (Grid 11) := box17503_15_gram976_run8Rows.map Grid.ofRows
private theorem box17503_15_gram976_run8_eq : (box17503_15_gram976_run0.bind (run row17503Orientation.signs 3 0x619464806120)) = box17503_15_gram976_run8 := by decide +kernel

private theorem box17503_15_gram976_run : box17503_15_gram974_right.bind (run row17503Orientation.signs 11 0x6194648061206052867153a891a850a86194a3816480) = box17503_15_gram976_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x6194648061206052867153a891a850a86194a3816480 box17503_15_gram976_run0_eq (box17503_15_gram976_run8_eq)

private def box17503_15_gram976_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram976_run8 0 0 1 8 (93685346199692) false).map Grid.toRows)
private def box17503_15_gram976_left : Option (Grid 11) := box17503_15_gram976_leftRows.map Grid.ofRows
private theorem box17503_15_gram976_left_eq : splitChild? row17503Orientation.signs box17503_15_gram976_run8 0 0 1 8 (93685346199692) false = box17503_15_gram976_left := by decide +kernel

private def box17503_15_gram976_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram976_run8 0 0 1 8 (93685346199692) true).map Grid.toRows)
private def box17503_15_gram976_right : Option (Grid 11) := box17503_15_gram976_rightRows.map Grid.ofRows
private theorem box17503_15_gram976_right_eq : splitChild? row17503Orientation.signs box17503_15_gram976_run8 0 0 1 8 (93685346199692) true = box17503_15_gram976_right := by decide +kernel

private def box17503_15_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram976_left.bind (run row17503Orientation.signs 8 0x90626052908192712180652050a891a4608484a1a9819781a081408186718031))).map Grid.toRows)
private def box17503_15_gram977_run0 : Option (Grid 11) := box17503_15_gram977_run0Rows.map Grid.ofRows
private theorem box17503_15_gram977_run0_eq : (box17503_15_gram976_left.bind (run row17503Orientation.signs 8 0x90626052908192712180652050a891a4608484a1a9819781a081408186718031)) = box17503_15_gram977_run0 := by decide +kernel

private def box17503_15_gram977_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram977_run0.bind (run row17503Orientation.signs 8 0x90626052908192712180652050a891a4))).map Grid.toRows)
private def box17503_15_gram977_run8 : Option (Grid 11) := box17503_15_gram977_run8Rows.map Grid.ofRows
private theorem box17503_15_gram977_run8_eq : (box17503_15_gram977_run0.bind (run row17503Orientation.signs 8 0x90626052908192712180652050a891a4)) = box17503_15_gram977_run8 := by decide +kernel

private theorem box17503_15_gram977_run : box17503_15_gram976_left.bind (run row17503Orientation.signs 16 0x90626052908192712180652050a891a4608484a1a9819781a081408186718031) = box17503_15_gram977_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x90626052908192712180652050a891a4608484a1a9819781a081408186718031 box17503_15_gram977_run0_eq (box17503_15_gram977_run8_eq)

def box17503_15_gram977 : Tree 11 := .close 16 0x90626052908192712180652050a891a4608484a1a9819781a081408186718031
private theorem box17503_15_gram977_checked : box17503_15_gram977.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram976_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram977_run (by decide +kernel)

private def box17503_15_gram978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram976_right.bind (run row17503Orientation.signs 8 0x9062605292a19081a25121802150652051a850a85198a09891a4608495a384a1a981a3819381a0819081408186718031))).map Grid.toRows)
private def box17503_15_gram978_run0 : Option (Grid 11) := box17503_15_gram978_run0Rows.map Grid.ofRows
private theorem box17503_15_gram978_run0_eq : (box17503_15_gram976_right.bind (run row17503Orientation.signs 8 0x9062605292a19081a25121802150652051a850a85198a09891a4608495a384a1a981a3819381a0819081408186718031)) = box17503_15_gram978_run0 := by decide +kernel

private def box17503_15_gram978_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram978_run0.bind (run row17503Orientation.signs 8 0x9062605292a19081a25121802150652051a850a85198a09891a4608495a384a1))).map Grid.toRows)
private def box17503_15_gram978_run8 : Option (Grid 11) := box17503_15_gram978_run8Rows.map Grid.ofRows
private theorem box17503_15_gram978_run8_eq : (box17503_15_gram978_run0.bind (run row17503Orientation.signs 8 0x9062605292a19081a25121802150652051a850a85198a09891a4608495a384a1)) = box17503_15_gram978_run8 := by decide +kernel

private def box17503_15_gram978_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram978_run8.bind (run row17503Orientation.signs 8 0x9062605292a19081a251218021506520))).map Grid.toRows)
private def box17503_15_gram978_run16 : Option (Grid 11) := box17503_15_gram978_run16Rows.map Grid.ofRows
private theorem box17503_15_gram978_run16_eq : (box17503_15_gram978_run8.bind (run row17503Orientation.signs 8 0x9062605292a19081a251218021506520)) = box17503_15_gram978_run16 := by decide +kernel

private theorem box17503_15_gram978_run : box17503_15_gram976_right.bind (run row17503Orientation.signs 24 0x9062605292a19081a25121802150652051a850a85198a09891a4608495a384a1a981a3819381a0819081408186718031) = box17503_15_gram978_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x9062605292a19081a25121802150652051a850a85198a09891a4608495a384a1a981a3819381a0819081408186718031 box17503_15_gram978_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x9062605292a19081a25121802150652051a850a85198a09891a4608495a384a1 box17503_15_gram978_run8_eq (box17503_15_gram978_run16_eq))

def box17503_15_gram978 : Tree 11 := .close 24 0x9062605292a19081a25121802150652051a850a85198a09891a4608495a384a1a981a3819381a0819081408186718031
private theorem box17503_15_gram978_checked : box17503_15_gram978.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram976_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram978_run (by decide +kernel)

def box17503_15_gram976 : Tree 11 := .split 11 0x6194648061206052867153a891a850a86194a3816480 1 8 (93685346199692) box17503_15_gram977 box17503_15_gram978
private theorem box17503_15_gram976_checked : box17503_15_gram976.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram974_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram976_run box17503_15_gram976_left_eq box17503_15_gram976_right_eq box17503_15_gram977_checked box17503_15_gram978_checked

def box17503_15_gram974 : Tree 11 := .split 9 0x4081867191a46194718387a184a1a041a031 8 10 (-139702372770378) box17503_15_gram975 box17503_15_gram976
private theorem box17503_15_gram974_checked : box17503_15_gram974.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram968_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram974_run box17503_15_gram974_left_eq box17503_15_gram974_right_eq box17503_15_gram975_checked box17503_15_gram976_checked

def box17503_15_gram968 : Tree 11 := .split 8 0x8490908191a4a980908191a8a0818031 1 10 (164259653656738) box17503_15_gram969 box17503_15_gram974
private theorem box17503_15_gram968_checked : box17503_15_gram968.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram962_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram968_run box17503_15_gram968_left_eq box17503_15_gram968_right_eq box17503_15_gram969_checked box17503_15_gram974_checked

def box17503_15_gram962 : Tree 11 := .split 5 0x9041408182a5a28584a1 1 8 (81750876334516) box17503_15_gram963 box17503_15_gram968
private theorem box17503_15_gram962_checked : box17503_15_gram962.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram961_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram962_run box17503_15_gram962_left_eq box17503_15_gram962_right_eq box17503_15_gram963_checked box17503_15_gram968_checked

private theorem box17503_15_gram979_run : box17503_15_gram961_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram961_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram961_right

private def box17503_15_gram979_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram961_right 0 0 1 8 (81750876334516) false).map Grid.toRows)
private def box17503_15_gram979_left : Option (Grid 11) := box17503_15_gram979_leftRows.map Grid.ofRows
private theorem box17503_15_gram979_left_eq : splitChild? row17503Orientation.signs box17503_15_gram961_right 0 0 1 8 (81750876334516) false = box17503_15_gram979_left := by decide +kernel

private def box17503_15_gram979_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram961_right 0 0 1 8 (81750876334516) true).map Grid.toRows)
private def box17503_15_gram979_right : Option (Grid 11) := box17503_15_gram979_rightRows.map Grid.ofRows
private theorem box17503_15_gram979_right_eq : splitChild? row17503Orientation.signs box17503_15_gram961_right 0 0 1 8 (81750876334516) true = box17503_15_gram979_right := by decide +kernel

private def box17503_15_gram980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram979_left.bind (run row17503Orientation.signs 8 0xa081a071904191a4a981708140818031))).map Grid.toRows)
private def box17503_15_gram980_run0 : Option (Grid 11) := box17503_15_gram980_run0Rows.map Grid.ofRows
private theorem box17503_15_gram980_run0_eq : (box17503_15_gram979_left.bind (run row17503Orientation.signs 8 0xa081a071904191a4a981708140818031)) = box17503_15_gram980_run0 := by decide +kernel

private theorem box17503_15_gram980_run : box17503_15_gram979_left.bind (run row17503Orientation.signs 8 0xa081a071904191a4a981708140818031) = box17503_15_gram980_run0 :=
  box17503_15_gram980_run0_eq

private def box17503_15_gram980_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram980_run0 0 0 1 10 (164259653656738) false).map Grid.toRows)
private def box17503_15_gram980_left : Option (Grid 11) := box17503_15_gram980_leftRows.map Grid.ofRows
private theorem box17503_15_gram980_left_eq : splitChild? row17503Orientation.signs box17503_15_gram980_run0 0 0 1 10 (164259653656738) false = box17503_15_gram980_left := by decide +kernel

private def box17503_15_gram980_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram980_run0 0 0 1 10 (164259653656738) true).map Grid.toRows)
private def box17503_15_gram980_right : Option (Grid 11) := box17503_15_gram980_rightRows.map Grid.ofRows
private theorem box17503_15_gram980_right_eq : splitChild? row17503Orientation.signs box17503_15_gram980_run0 0 0 1 10 (164259653656738) true = box17503_15_gram980_right := by decide +kernel

private def box17503_15_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram980_left.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_15_gram981_run0 : Option (Grid 11) := box17503_15_gram981_run0Rows.map Grid.ofRows
private theorem box17503_15_gram981_run0_eq : (box17503_15_gram980_left.bind (run row17503Orientation.signs 1 0xa081)) = box17503_15_gram981_run0 := by decide +kernel

private theorem box17503_15_gram981_run : box17503_15_gram980_left.bind (run row17503Orientation.signs 1 0xa081) = box17503_15_gram981_run0 :=
  box17503_15_gram981_run0_eq

private def box17503_15_gram981_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram981_run0 0 0 8 10 (-115145091884018) false).map Grid.toRows)
private def box17503_15_gram981_left : Option (Grid 11) := box17503_15_gram981_leftRows.map Grid.ofRows
private theorem box17503_15_gram981_left_eq : splitChild? row17503Orientation.signs box17503_15_gram981_run0 0 0 8 10 (-115145091884018) false = box17503_15_gram981_left := by decide +kernel

private def box17503_15_gram981_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram981_run0 0 0 8 10 (-115145091884018) true).map Grid.toRows)
private def box17503_15_gram981_right : Option (Grid 11) := box17503_15_gram981_rightRows.map Grid.ofRows
private theorem box17503_15_gram981_right_eq : splitChild? row17503Orientation.signs box17503_15_gram981_run0 0 0 8 10 (-115145091884018) true = box17503_15_gram981_right := by decide +kernel

private def box17503_15_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram981_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a285908484a082a050a8a2859184408184a0))).map Grid.toRows)
private def box17503_15_gram982_run0 : Option (Grid 11) := box17503_15_gram982_run0Rows.map Grid.ofRows
private theorem box17503_15_gram982_run0_eq : (box17503_15_gram981_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a285908484a082a050a8a2859184408184a0)) = box17503_15_gram982_run0 := by decide +kernel

private def box17503_15_gram982_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram982_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a285))).map Grid.toRows)
private def box17503_15_gram982_run8 : Option (Grid 11) := box17503_15_gram982_run8Rows.map Grid.ofRows
private theorem box17503_15_gram982_run8_eq : (box17503_15_gram982_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a285)) = box17503_15_gram982_run8 := by decide +kernel

private theorem box17503_15_gram982_run : box17503_15_gram981_left.bind (run row17503Orientation.signs 16 0x809490a2905292a121a0a9809580a285908484a082a050a8a2859184408184a0) = box17503_15_gram982_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x809490a2905292a121a0a9809580a285908484a082a050a8a2859184408184a0 box17503_15_gram982_run0_eq (box17503_15_gram982_run8_eq)

def box17503_15_gram982 : Tree 11 := .close 16 0x809490a2905292a121a0a9809580a285908484a082a050a8a2859184408184a0
private theorem box17503_15_gram982_checked : box17503_15_gram982.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram981_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram982_run (by decide +kernel)

private def box17503_15_gram983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram981_right.bind (run row17503Orientation.signs 8 0xa920a285908490626052603292a184a082a032a021a0a980a31050a8a28591849084a081408184a082a0))).map Grid.toRows)
private def box17503_15_gram983_run0 : Option (Grid 11) := box17503_15_gram983_run0Rows.map Grid.ofRows
private theorem box17503_15_gram983_run0_eq : (box17503_15_gram981_right.bind (run row17503Orientation.signs 8 0xa920a285908490626052603292a184a082a032a021a0a980a31050a8a28591849084a081408184a082a0)) = box17503_15_gram983_run0 := by decide +kernel

private def box17503_15_gram983_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram983_run0.bind (run row17503Orientation.signs 8 0xa920a285908490626052603292a184a082a032a021a0a980a310))).map Grid.toRows)
private def box17503_15_gram983_run8 : Option (Grid 11) := box17503_15_gram983_run8Rows.map Grid.ofRows
private theorem box17503_15_gram983_run8_eq : (box17503_15_gram983_run0.bind (run row17503Orientation.signs 8 0xa920a285908490626052603292a184a082a032a021a0a980a310)) = box17503_15_gram983_run8 := by decide +kernel

private def box17503_15_gram983_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram983_run8.bind (run row17503Orientation.signs 5 0xa920a285908490626052))).map Grid.toRows)
private def box17503_15_gram983_run16 : Option (Grid 11) := box17503_15_gram983_run16Rows.map Grid.ofRows
private theorem box17503_15_gram983_run16_eq : (box17503_15_gram983_run8.bind (run row17503Orientation.signs 5 0xa920a285908490626052)) = box17503_15_gram983_run16 := by decide +kernel

private theorem box17503_15_gram983_run : box17503_15_gram981_right.bind (run row17503Orientation.signs 21 0xa920a285908490626052603292a184a082a032a021a0a980a31050a8a28591849084a081408184a082a0) = box17503_15_gram983_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa920a285908490626052603292a184a082a032a021a0a980a31050a8a28591849084a081408184a082a0 box17503_15_gram983_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa920a285908490626052603292a184a082a032a021a0a980a310 box17503_15_gram983_run8_eq (box17503_15_gram983_run16_eq))

def box17503_15_gram983 : Tree 11 := .close 21 0xa920a285908490626052603292a184a082a032a021a0a980a31050a8a28591849084a081408184a082a0
private theorem box17503_15_gram983_checked : box17503_15_gram983.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram981_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram983_run (by decide +kernel)

def box17503_15_gram981 : Tree 11 := .split 1 0xa081 8 10 (-115145091884018) box17503_15_gram982 box17503_15_gram983
private theorem box17503_15_gram981_checked : box17503_15_gram981.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram980_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram981_run box17503_15_gram981_left_eq box17503_15_gram981_right_eq box17503_15_gram982_checked box17503_15_gram983_checked

private def box17503_15_gram984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram980_right.bind (run row17503Orientation.signs 8 0x809490a2905292a0a940905292a1408184a021a0a9809580a28591a4908182a0a980a28582a050a8a041))).map Grid.toRows)
private def box17503_15_gram984_run0 : Option (Grid 11) := box17503_15_gram984_run0Rows.map Grid.ofRows
private theorem box17503_15_gram984_run0_eq : (box17503_15_gram980_right.bind (run row17503Orientation.signs 8 0x809490a2905292a0a940905292a1408184a021a0a9809580a28591a4908182a0a980a28582a050a8a041)) = box17503_15_gram984_run0 := by decide +kernel

private def box17503_15_gram984_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram984_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a0a940905292a1408184a021a0a9809580a285))).map Grid.toRows)
private def box17503_15_gram984_run8 : Option (Grid 11) := box17503_15_gram984_run8Rows.map Grid.ofRows
private theorem box17503_15_gram984_run8_eq : (box17503_15_gram984_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a0a940905292a1408184a021a0a9809580a285)) = box17503_15_gram984_run8 := by decide +kernel

private def box17503_15_gram984_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram984_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a0a940))).map Grid.toRows)
private def box17503_15_gram984_run16 : Option (Grid 11) := box17503_15_gram984_run16Rows.map Grid.ofRows
private theorem box17503_15_gram984_run16_eq : (box17503_15_gram984_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a0a940)) = box17503_15_gram984_run16 := by decide +kernel

private theorem box17503_15_gram984_run : box17503_15_gram980_right.bind (run row17503Orientation.signs 21 0x809490a2905292a0a940905292a1408184a021a0a9809580a28591a4908182a0a980a28582a050a8a041) = box17503_15_gram984_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x809490a2905292a0a940905292a1408184a021a0a9809580a28591a4908182a0a980a28582a050a8a041 box17503_15_gram984_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a2905292a0a940905292a1408184a021a0a9809580a285 box17503_15_gram984_run8_eq (box17503_15_gram984_run16_eq))

def box17503_15_gram984 : Tree 11 := .close 21 0x809490a2905292a0a940905292a1408184a021a0a9809580a28591a4908182a0a980a28582a050a8a041
private theorem box17503_15_gram984_checked : box17503_15_gram984.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram980_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram984_run (by decide +kernel)

def box17503_15_gram980 : Tree 11 := .split 8 0xa081a071904191a4a981708140818031 1 10 (164259653656738) box17503_15_gram981 box17503_15_gram984
private theorem box17503_15_gram980_checked : box17503_15_gram980.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram979_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram980_run box17503_15_gram980_left_eq box17503_15_gram980_right_eq box17503_15_gram981_checked box17503_15_gram984_checked

private def box17503_15_gram985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram979_right.bind (run row17503Orientation.signs 6 0x9041408191a484a1a9818031))).map Grid.toRows)
private def box17503_15_gram985_run0 : Option (Grid 11) := box17503_15_gram985_run0Rows.map Grid.ofRows
private theorem box17503_15_gram985_run0_eq : (box17503_15_gram979_right.bind (run row17503Orientation.signs 6 0x9041408191a484a1a9818031)) = box17503_15_gram985_run0 := by decide +kernel

private theorem box17503_15_gram985_run : box17503_15_gram979_right.bind (run row17503Orientation.signs 6 0x9041408191a484a1a9818031) = box17503_15_gram985_run0 :=
  box17503_15_gram985_run0_eq

private def box17503_15_gram985_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram985_run0 0 0 1 10 (164259653656738) false).map Grid.toRows)
private def box17503_15_gram985_left : Option (Grid 11) := box17503_15_gram985_leftRows.map Grid.ofRows
private theorem box17503_15_gram985_left_eq : splitChild? row17503Orientation.signs box17503_15_gram985_run0 0 0 1 10 (164259653656738) false = box17503_15_gram985_left := by decide +kernel

private def box17503_15_gram985_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram985_run0 0 0 1 10 (164259653656738) true).map Grid.toRows)
private def box17503_15_gram985_right : Option (Grid 11) := box17503_15_gram985_rightRows.map Grid.ofRows
private theorem box17503_15_gram985_right_eq : splitChild? row17503Orientation.signs box17503_15_gram985_run0 0 0 1 10 (164259653656738) true = box17503_15_gram985_right := by decide +kernel

private def box17503_15_gram986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram985_left.bind (run row17503Orientation.signs 3 0x51a4a081a031))).map Grid.toRows)
private def box17503_15_gram986_run0 : Option (Grid 11) := box17503_15_gram986_run0Rows.map Grid.ofRows
private theorem box17503_15_gram986_run0_eq : (box17503_15_gram985_left.bind (run row17503Orientation.signs 3 0x51a4a081a031)) = box17503_15_gram986_run0 := by decide +kernel

private theorem box17503_15_gram986_run : box17503_15_gram985_left.bind (run row17503Orientation.signs 3 0x51a4a081a031) = box17503_15_gram986_run0 :=
  box17503_15_gram986_run0_eq

private def box17503_15_gram986_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram986_run0 0 0 8 10 (-115145091884018) false).map Grid.toRows)
private def box17503_15_gram986_left : Option (Grid 11) := box17503_15_gram986_leftRows.map Grid.ofRows
private theorem box17503_15_gram986_left_eq : splitChild? row17503Orientation.signs box17503_15_gram986_run0 0 0 8 10 (-115145091884018) false = box17503_15_gram986_left := by decide +kernel

private def box17503_15_gram986_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram986_run0 0 0 8 10 (-115145091884018) true).map Grid.toRows)
private def box17503_15_gram986_right : Option (Grid 11) := box17503_15_gram986_rightRows.map Grid.ofRows
private theorem box17503_15_gram986_right_eq : splitChild? row17503Orientation.signs box17503_15_gram986_run0 0 0 8 10 (-115145091884018) true = box17503_15_gram986_right := by decide +kernel

private def box17503_15_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram986_left.bind (run row17503Orientation.signs 3 0x82a5a28584a0))).map Grid.toRows)
private def box17503_15_gram987_run0 : Option (Grid 11) := box17503_15_gram987_run0Rows.map Grid.ofRows
private theorem box17503_15_gram987_run0_eq : (box17503_15_gram986_left.bind (run row17503Orientation.signs 3 0x82a5a28584a0)) = box17503_15_gram987_run0 := by decide +kernel

private theorem box17503_15_gram987_run : box17503_15_gram986_left.bind (run row17503Orientation.signs 3 0x82a5a28584a0) = box17503_15_gram987_run0 :=
  box17503_15_gram987_run0_eq

private def box17503_15_gram987_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram987_run0 0 0 1 8 (93685346199692) false).map Grid.toRows)
private def box17503_15_gram987_left : Option (Grid 11) := box17503_15_gram987_leftRows.map Grid.ofRows
private theorem box17503_15_gram987_left_eq : splitChild? row17503Orientation.signs box17503_15_gram987_run0 0 0 1 8 (93685346199692) false = box17503_15_gram987_left := by decide +kernel

private def box17503_15_gram987_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram987_run0 0 0 1 8 (93685346199692) true).map Grid.toRows)
private def box17503_15_gram987_right : Option (Grid 11) := box17503_15_gram987_rightRows.map Grid.ofRows
private theorem box17503_15_gram987_right_eq : splitChild? row17503Orientation.signs box17503_15_gram987_run0 0 0 1 8 (93685346199692) true = box17503_15_gram987_right := by decide +kernel

private def box17503_15_gram988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram987_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a28591849084408184a082a050a8a08140818031))).map Grid.toRows)
private def box17503_15_gram988_run0 : Option (Grid 11) := box17503_15_gram988_run0Rows.map Grid.ofRows
private theorem box17503_15_gram988_run0_eq : (box17503_15_gram987_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a28591849084408184a082a050a8a08140818031)) = box17503_15_gram988_run0 := by decide +kernel

private def box17503_15_gram988_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram988_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a2859184))).map Grid.toRows)
private def box17503_15_gram988_run8 : Option (Grid 11) := box17503_15_gram988_run8Rows.map Grid.ofRows
private theorem box17503_15_gram988_run8_eq : (box17503_15_gram988_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a2859184)) = box17503_15_gram988_run8 := by decide +kernel

private def box17503_15_gram988_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram988_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_15_gram988_run16 : Option (Grid 11) := box17503_15_gram988_run16Rows.map Grid.ofRows
private theorem box17503_15_gram988_run16_eq : (box17503_15_gram988_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_15_gram988_run16 := by decide +kernel

private theorem box17503_15_gram988_run : box17503_15_gram987_left.bind (run row17503Orientation.signs 17 0x809490a2905292a121a0a9809580a28591849084408184a082a050a8a08140818031) = box17503_15_gram988_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x809490a2905292a121a0a9809580a28591849084408184a082a050a8a08140818031 box17503_15_gram988_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a2905292a121a0a9809580a2859184 box17503_15_gram988_run8_eq (box17503_15_gram988_run16_eq))

def box17503_15_gram988 : Tree 11 := .close 17 0x809490a2905292a121a0a9809580a28591849084408184a082a050a8a08140818031
private theorem box17503_15_gram988_checked : box17503_15_gram988.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram987_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram988_run (by decide +kernel)

private def box17503_15_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram987_right.bind (run row17503Orientation.signs 8 0xa142218082404296a28592a182a042a021a06480a2856052408182a0a98050a886a787a184a1a08190818031))).map Grid.toRows)
private def box17503_15_gram989_run0 : Option (Grid 11) := box17503_15_gram989_run0Rows.map Grid.ofRows
private theorem box17503_15_gram989_run0_eq : (box17503_15_gram987_right.bind (run row17503Orientation.signs 8 0xa142218082404296a28592a182a042a021a06480a2856052408182a0a98050a886a787a184a1a08190818031)) = box17503_15_gram989_run0 := by decide +kernel

private def box17503_15_gram989_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram989_run0.bind (run row17503Orientation.signs 8 0xa142218082404296a28592a182a042a021a06480a2856052408182a0))).map Grid.toRows)
private def box17503_15_gram989_run8 : Option (Grid 11) := box17503_15_gram989_run8Rows.map Grid.ofRows
private theorem box17503_15_gram989_run8_eq : (box17503_15_gram989_run0.bind (run row17503Orientation.signs 8 0xa142218082404296a28592a182a042a021a06480a2856052408182a0)) = box17503_15_gram989_run8 := by decide +kernel

private def box17503_15_gram989_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram989_run8.bind (run row17503Orientation.signs 6 0xa142218082404296a28592a1))).map Grid.toRows)
private def box17503_15_gram989_run16 : Option (Grid 11) := box17503_15_gram989_run16Rows.map Grid.ofRows
private theorem box17503_15_gram989_run16_eq : (box17503_15_gram989_run8.bind (run row17503Orientation.signs 6 0xa142218082404296a28592a1)) = box17503_15_gram989_run16 := by decide +kernel

private theorem box17503_15_gram989_run : box17503_15_gram987_right.bind (run row17503Orientation.signs 22 0xa142218082404296a28592a182a042a021a06480a2856052408182a0a98050a886a787a184a1a08190818031) = box17503_15_gram989_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa142218082404296a28592a182a042a021a06480a2856052408182a0a98050a886a787a184a1a08190818031 box17503_15_gram989_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa142218082404296a28592a182a042a021a06480a2856052408182a0 box17503_15_gram989_run8_eq (box17503_15_gram989_run16_eq))

def box17503_15_gram989 : Tree 11 := .close 22 0xa142218082404296a28592a182a042a021a06480a2856052408182a0a98050a886a787a184a1a08190818031
private theorem box17503_15_gram989_checked : box17503_15_gram989.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram987_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram989_run (by decide +kernel)

def box17503_15_gram987 : Tree 11 := .split 3 0x82a5a28584a0 1 8 (93685346199692) box17503_15_gram988 box17503_15_gram989
private theorem box17503_15_gram987_checked : box17503_15_gram987.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram986_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram987_run box17503_15_gram987_left_eq box17503_15_gram987_right_eq box17503_15_gram988_checked box17503_15_gram989_checked

private def box17503_15_gram990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram986_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a285918484a082a0a2859081408184a082a0a25151a850a8a081))).map Grid.toRows)
private def box17503_15_gram990_run0 : Option (Grid 11) := box17503_15_gram990_run0Rows.map Grid.ofRows
private theorem box17503_15_gram990_run0_eq : (box17503_15_gram986_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a285918484a082a0a2859081408184a082a0a25151a850a8a081)) = box17503_15_gram990_run0 := by decide +kernel

private def box17503_15_gram990_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram990_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a285918484a082a0a285))).map Grid.toRows)
private def box17503_15_gram990_run8 : Option (Grid 11) := box17503_15_gram990_run8Rows.map Grid.ofRows
private theorem box17503_15_gram990_run8_eq : (box17503_15_gram990_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a285918484a082a0a285)) = box17503_15_gram990_run8 := by decide +kernel

private def box17503_15_gram990_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram990_run8.bind (run row17503Orientation.signs 4 0x809490a2905292a1))).map Grid.toRows)
private def box17503_15_gram990_run16 : Option (Grid 11) := box17503_15_gram990_run16Rows.map Grid.ofRows
private theorem box17503_15_gram990_run16_eq : (box17503_15_gram990_run8.bind (run row17503Orientation.signs 4 0x809490a2905292a1)) = box17503_15_gram990_run16 := by decide +kernel

private theorem box17503_15_gram990_run : box17503_15_gram986_right.bind (run row17503Orientation.signs 20 0x809490a2905292a121a0a9809580a285918484a082a0a2859081408184a082a0a25151a850a8a081) = box17503_15_gram990_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x809490a2905292a121a0a9809580a285918484a082a0a2859081408184a082a0a25151a850a8a081 box17503_15_gram990_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a2905292a121a0a9809580a285918484a082a0a285 box17503_15_gram990_run8_eq (box17503_15_gram990_run16_eq))

def box17503_15_gram990 : Tree 11 := .close 20 0x809490a2905292a121a0a9809580a285918484a082a0a2859081408184a082a0a25151a850a8a081
private theorem box17503_15_gram990_checked : box17503_15_gram990.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram986_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram990_run (by decide +kernel)

def box17503_15_gram986 : Tree 11 := .split 3 0x51a4a081a031 8 10 (-115145091884018) box17503_15_gram987 box17503_15_gram990
private theorem box17503_15_gram986_checked : box17503_15_gram986.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram985_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram986_run box17503_15_gram986_left_eq box17503_15_gram986_right_eq box17503_15_gram987_checked box17503_15_gram990_checked

private def box17503_15_gram991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram985_right.bind (run row17503Orientation.signs 4 0x51a4a081a041a031))).map Grid.toRows)
private def box17503_15_gram991_run0 : Option (Grid 11) := box17503_15_gram991_run0Rows.map Grid.ofRows
private theorem box17503_15_gram991_run0_eq : (box17503_15_gram985_right.bind (run row17503Orientation.signs 4 0x51a4a081a041a031)) = box17503_15_gram991_run0 := by decide +kernel

private theorem box17503_15_gram991_run : box17503_15_gram985_right.bind (run row17503Orientation.signs 4 0x51a4a081a041a031) = box17503_15_gram991_run0 :=
  box17503_15_gram991_run0_eq

private def box17503_15_gram991_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram991_run0 0 0 8 10 (-115145091884018) false).map Grid.toRows)
private def box17503_15_gram991_left : Option (Grid 11) := box17503_15_gram991_leftRows.map Grid.ofRows
private theorem box17503_15_gram991_left_eq : splitChild? row17503Orientation.signs box17503_15_gram991_run0 0 0 8 10 (-115145091884018) false = box17503_15_gram991_left := by decide +kernel

private def box17503_15_gram991_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram991_run0 0 0 8 10 (-115145091884018) true).map Grid.toRows)
private def box17503_15_gram991_right : Option (Grid 11) := box17503_15_gram991_rightRows.map Grid.ofRows
private theorem box17503_15_gram991_right_eq : splitChild? row17503Orientation.signs box17503_15_gram991_run0 0 0 8 10 (-115145091884018) true = box17503_15_gram991_right := by decide +kernel

private def box17503_15_gram992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram991_left.bind (run row17503Orientation.signs 8 0x6194648091a4a980605254a1908191a851a850a886a782a587a184a1))).map Grid.toRows)
private def box17503_15_gram992_run0 : Option (Grid 11) := box17503_15_gram992_run0Rows.map Grid.ofRows
private theorem box17503_15_gram992_run0_eq : (box17503_15_gram991_left.bind (run row17503Orientation.signs 8 0x6194648091a4a980605254a1908191a851a850a886a782a587a184a1)) = box17503_15_gram992_run0 := by decide +kernel

private def box17503_15_gram992_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram992_run0.bind (run row17503Orientation.signs 6 0x6194648091a4a980605254a1))).map Grid.toRows)
private def box17503_15_gram992_run8 : Option (Grid 11) := box17503_15_gram992_run8Rows.map Grid.ofRows
private theorem box17503_15_gram992_run8_eq : (box17503_15_gram992_run0.bind (run row17503Orientation.signs 6 0x6194648091a4a980605254a1)) = box17503_15_gram992_run8 := by decide +kernel

private theorem box17503_15_gram992_run : box17503_15_gram991_left.bind (run row17503Orientation.signs 14 0x6194648091a4a980605254a1908191a851a850a886a782a587a184a1) = box17503_15_gram992_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x6194648091a4a980605254a1908191a851a850a886a782a587a184a1 box17503_15_gram992_run0_eq (box17503_15_gram992_run8_eq)

private def box17503_15_gram992_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram992_run8 0 0 1 8 (93685346199692) false).map Grid.toRows)
private def box17503_15_gram992_left : Option (Grid 11) := box17503_15_gram992_leftRows.map Grid.ofRows
private theorem box17503_15_gram992_left_eq : splitChild? row17503Orientation.signs box17503_15_gram992_run8 0 0 1 8 (93685346199692) false = box17503_15_gram992_left := by decide +kernel

private def box17503_15_gram992_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram992_run8 0 0 1 8 (93685346199692) true).map Grid.toRows)
private def box17503_15_gram992_right : Option (Grid 11) := box17503_15_gram992_rightRows.map Grid.ofRows
private theorem box17503_15_gram992_right_eq : splitChild? row17503Orientation.signs box17503_15_gram992_run8 0 0 1 8 (93685346199692) true = box17503_15_gram992_right := by decide +kernel

private def box17503_15_gram993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram992_left.bind (run row17503Orientation.signs 8 0x8410409660949062605292a14081a25184a0a980648021802150652051a850a8608484a1a08190814081867180316120))).map Grid.toRows)
private def box17503_15_gram993_run0 : Option (Grid 11) := box17503_15_gram993_run0Rows.map Grid.ofRows
private theorem box17503_15_gram993_run0_eq : (box17503_15_gram992_left.bind (run row17503Orientation.signs 8 0x8410409660949062605292a14081a25184a0a980648021802150652051a850a8608484a1a08190814081867180316120)) = box17503_15_gram993_run0 := by decide +kernel

private def box17503_15_gram993_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram993_run0.bind (run row17503Orientation.signs 8 0x8410409660949062605292a14081a25184a0a980648021802150652051a850a8))).map Grid.toRows)
private def box17503_15_gram993_run8 : Option (Grid 11) := box17503_15_gram993_run8Rows.map Grid.ofRows
private theorem box17503_15_gram993_run8_eq : (box17503_15_gram993_run0.bind (run row17503Orientation.signs 8 0x8410409660949062605292a14081a25184a0a980648021802150652051a850a8)) = box17503_15_gram993_run8 := by decide +kernel

private def box17503_15_gram993_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram993_run8.bind (run row17503Orientation.signs 8 0x8410409660949062605292a14081a251))).map Grid.toRows)
private def box17503_15_gram993_run16 : Option (Grid 11) := box17503_15_gram993_run16Rows.map Grid.ofRows
private theorem box17503_15_gram993_run16_eq : (box17503_15_gram993_run8.bind (run row17503Orientation.signs 8 0x8410409660949062605292a14081a251)) = box17503_15_gram993_run16 := by decide +kernel

private theorem box17503_15_gram993_run : box17503_15_gram992_left.bind (run row17503Orientation.signs 24 0x8410409660949062605292a14081a25184a0a980648021802150652051a850a8608484a1a08190814081867180316120) = box17503_15_gram993_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x8410409660949062605292a14081a25184a0a980648021802150652051a850a8608484a1a08190814081867180316120 box17503_15_gram993_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x8410409660949062605292a14081a25184a0a980648021802150652051a850a8 box17503_15_gram993_run8_eq (box17503_15_gram993_run16_eq))

def box17503_15_gram993 : Tree 11 := .close 24 0x8410409660949062605292a14081a25184a0a980648021802150652051a850a8608484a1a08190814081867180316120
private theorem box17503_15_gram993_checked : box17503_15_gram993.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram992_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram993_run (by decide +kernel)

private def box17503_15_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram992_right.bind (run row17503Orientation.signs 8 0x90629081608186719271976172616180613061946084605297814081867164806380215091a851a850a886a751a4718387a184a1a0818031))).map Grid.toRows)
private def box17503_15_gram994_run0 : Option (Grid 11) := box17503_15_gram994_run0Rows.map Grid.ofRows
private theorem box17503_15_gram994_run0_eq : (box17503_15_gram992_right.bind (run row17503Orientation.signs 8 0x90629081608186719271976172616180613061946084605297814081867164806380215091a851a850a886a751a4718387a184a1a0818031)) = box17503_15_gram994_run0 := by decide +kernel

private def box17503_15_gram994_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram994_run0.bind (run row17503Orientation.signs 8 0x90629081608186719271976172616180613061946084605297814081867164806380215091a851a8))).map Grid.toRows)
private def box17503_15_gram994_run8 : Option (Grid 11) := box17503_15_gram994_run8Rows.map Grid.ofRows
private theorem box17503_15_gram994_run8_eq : (box17503_15_gram994_run0.bind (run row17503Orientation.signs 8 0x90629081608186719271976172616180613061946084605297814081867164806380215091a851a8)) = box17503_15_gram994_run8 := by decide +kernel

private def box17503_15_gram994_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram994_run8.bind (run row17503Orientation.signs 8 0x906290816081867192719761726161806130619460846052))).map Grid.toRows)
private def box17503_15_gram994_run16 : Option (Grid 11) := box17503_15_gram994_run16Rows.map Grid.ofRows
private theorem box17503_15_gram994_run16_eq : (box17503_15_gram994_run8.bind (run row17503Orientation.signs 8 0x906290816081867192719761726161806130619460846052)) = box17503_15_gram994_run16 := by decide +kernel

private def box17503_15_gram994_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram994_run16.bind (run row17503Orientation.signs 4 0x9062908160818671))).map Grid.toRows)
private def box17503_15_gram994_run24 : Option (Grid 11) := box17503_15_gram994_run24Rows.map Grid.ofRows
private theorem box17503_15_gram994_run24_eq : (box17503_15_gram994_run16.bind (run row17503Orientation.signs 4 0x9062908160818671)) = box17503_15_gram994_run24 := by decide +kernel

private theorem box17503_15_gram994_run : box17503_15_gram992_right.bind (run row17503Orientation.signs 28 0x90629081608186719271976172616180613061946084605297814081867164806380215091a851a850a886a751a4718387a184a1a0818031) = box17503_15_gram994_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x90629081608186719271976172616180613061946084605297814081867164806380215091a851a850a886a751a4718387a184a1a0818031 box17503_15_gram994_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x90629081608186719271976172616180613061946084605297814081867164806380215091a851a8 box17503_15_gram994_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x906290816081867192719761726161806130619460846052 box17503_15_gram994_run16_eq (box17503_15_gram994_run24_eq)))

def box17503_15_gram994 : Tree 11 := .close 28 0x90629081608186719271976172616180613061946084605297814081867164806380215091a851a850a886a751a4718387a184a1a0818031
private theorem box17503_15_gram994_checked : box17503_15_gram994.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram992_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram994_run (by decide +kernel)

def box17503_15_gram992 : Tree 11 := .split 14 0x6194648091a4a980605254a1908191a851a850a886a782a587a184a1 1 8 (93685346199692) box17503_15_gram993 box17503_15_gram994
private theorem box17503_15_gram992_checked : box17503_15_gram992.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram991_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram992_run box17503_15_gram992_left_eq box17503_15_gram992_right_eq box17503_15_gram993_checked box17503_15_gram994_checked

private def box17503_15_gram995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram991_right.bind (run row17503Orientation.signs 4 0x605250a8a08184a0))).map Grid.toRows)
private def box17503_15_gram995_run0 : Option (Grid 11) := box17503_15_gram995_run0Rows.map Grid.ofRows
private theorem box17503_15_gram995_run0_eq : (box17503_15_gram991_right.bind (run row17503Orientation.signs 4 0x605250a8a08184a0)) = box17503_15_gram995_run0 := by decide +kernel

private theorem box17503_15_gram995_run : box17503_15_gram991_right.bind (run row17503Orientation.signs 4 0x605250a8a08184a0) = box17503_15_gram995_run0 :=
  box17503_15_gram995_run0_eq

private def box17503_15_gram995_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram995_run0 0 0 1 8 (93685346199692) false).map Grid.toRows)
private def box17503_15_gram995_left : Option (Grid 11) := box17503_15_gram995_leftRows.map Grid.ofRows
private theorem box17503_15_gram995_left_eq : splitChild? row17503Orientation.signs box17503_15_gram995_run0 0 0 1 8 (93685346199692) false = box17503_15_gram995_left := by decide +kernel

private def box17503_15_gram995_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram995_run0 0 0 1 8 (93685346199692) true).map Grid.toRows)
private def box17503_15_gram995_right : Option (Grid 11) := box17503_15_gram995_rightRows.map Grid.ofRows
private theorem box17503_15_gram995_right_eq : splitChild? row17503Orientation.signs box17503_15_gram995_run0 0 0 1 8 (93685346199692) true = box17503_15_gram995_right := by decide +kernel

private def box17503_15_gram996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram995_left.bind (run row17503Orientation.signs 8 0x609490a29062605292a19081408184a021a0a98064806520a2859184908460846052408184a082a06480a25050a886a787a384a1a381a08140818031))).map Grid.toRows)
private def box17503_15_gram996_run0 : Option (Grid 11) := box17503_15_gram996_run0Rows.map Grid.ofRows
private theorem box17503_15_gram996_run0_eq : (box17503_15_gram995_left.bind (run row17503Orientation.signs 8 0x609490a29062605292a19081408184a021a0a98064806520a2859184908460846052408184a082a06480a25050a886a787a384a1a381a08140818031)) = box17503_15_gram996_run0 := by decide +kernel

private def box17503_15_gram996_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram996_run0.bind (run row17503Orientation.signs 8 0x609490a29062605292a19081408184a021a0a98064806520a2859184908460846052408184a082a06480a250))).map Grid.toRows)
private def box17503_15_gram996_run8 : Option (Grid 11) := box17503_15_gram996_run8Rows.map Grid.ofRows
private theorem box17503_15_gram996_run8_eq : (box17503_15_gram996_run0.bind (run row17503Orientation.signs 8 0x609490a29062605292a19081408184a021a0a98064806520a2859184908460846052408184a082a06480a250)) = box17503_15_gram996_run8 := by decide +kernel

private def box17503_15_gram996_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram996_run8.bind (run row17503Orientation.signs 8 0x609490a29062605292a19081408184a021a0a98064806520a2859184))).map Grid.toRows)
private def box17503_15_gram996_run16 : Option (Grid 11) := box17503_15_gram996_run16Rows.map Grid.ofRows
private theorem box17503_15_gram996_run16_eq : (box17503_15_gram996_run8.bind (run row17503Orientation.signs 8 0x609490a29062605292a19081408184a021a0a98064806520a2859184)) = box17503_15_gram996_run16 := by decide +kernel

private def box17503_15_gram996_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram996_run16.bind (run row17503Orientation.signs 6 0x609490a29062605292a19081))).map Grid.toRows)
private def box17503_15_gram996_run24 : Option (Grid 11) := box17503_15_gram996_run24Rows.map Grid.ofRows
private theorem box17503_15_gram996_run24_eq : (box17503_15_gram996_run16.bind (run row17503Orientation.signs 6 0x609490a29062605292a19081)) = box17503_15_gram996_run24 := by decide +kernel

private theorem box17503_15_gram996_run : box17503_15_gram995_left.bind (run row17503Orientation.signs 30 0x609490a29062605292a19081408184a021a0a98064806520a2859184908460846052408184a082a06480a25050a886a787a384a1a381a08140818031) = box17503_15_gram996_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x609490a29062605292a19081408184a021a0a98064806520a2859184908460846052408184a082a06480a25050a886a787a384a1a381a08140818031 box17503_15_gram996_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x609490a29062605292a19081408184a021a0a98064806520a2859184908460846052408184a082a06480a250 box17503_15_gram996_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x609490a29062605292a19081408184a021a0a98064806520a2859184 box17503_15_gram996_run16_eq (box17503_15_gram996_run24_eq)))

def box17503_15_gram996 : Tree 11 := .close 30 0x609490a29062605292a19081408184a021a0a98064806520a2859184908460846052408184a082a06480a25050a886a787a384a1a381a08140818031
private theorem box17503_15_gram996_checked : box17503_15_gram996.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram995_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram996_run (by decide +kernel)

private def box17503_15_gram997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram995_right.bind (run row17503Orientation.signs 8 0x20969285609495439062605292a19381908182a021a0a98064806520a28591a46084605254a143819081408182a0a9806480a25053a891a851a850a886a791a487a184a1a981a381a081908140818031))).map Grid.toRows)
private def box17503_15_gram997_run0 : Option (Grid 11) := box17503_15_gram997_run0Rows.map Grid.ofRows
private theorem box17503_15_gram997_run0_eq : (box17503_15_gram995_right.bind (run row17503Orientation.signs 8 0x20969285609495439062605292a19381908182a021a0a98064806520a28591a46084605254a143819081408182a0a9806480a25053a891a851a850a886a791a487a184a1a981a381a081908140818031)) = box17503_15_gram997_run0 := by decide +kernel

private def box17503_15_gram997_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram997_run0.bind (run row17503Orientation.signs 8 0x20969285609495439062605292a19381908182a021a0a98064806520a28591a46084605254a143819081408182a0a9806480a25053a891a851a850a886a791a4))).map Grid.toRows)
private def box17503_15_gram997_run8 : Option (Grid 11) := box17503_15_gram997_run8Rows.map Grid.ofRows
private theorem box17503_15_gram997_run8_eq : (box17503_15_gram997_run0.bind (run row17503Orientation.signs 8 0x20969285609495439062605292a19381908182a021a0a98064806520a28591a46084605254a143819081408182a0a9806480a25053a891a851a850a886a791a4)) = box17503_15_gram997_run8 := by decide +kernel

private def box17503_15_gram997_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram997_run8.bind (run row17503Orientation.signs 8 0x20969285609495439062605292a19381908182a021a0a98064806520a28591a46084605254a143819081408182a0a980))).map Grid.toRows)
private def box17503_15_gram997_run16 : Option (Grid 11) := box17503_15_gram997_run16Rows.map Grid.ofRows
private theorem box17503_15_gram997_run16_eq : (box17503_15_gram997_run8.bind (run row17503Orientation.signs 8 0x20969285609495439062605292a19381908182a021a0a98064806520a28591a46084605254a143819081408182a0a980)) = box17503_15_gram997_run16 := by decide +kernel

private def box17503_15_gram997_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram997_run16.bind (run row17503Orientation.signs 8 0x20969285609495439062605292a19381908182a021a0a98064806520a28591a4))).map Grid.toRows)
private def box17503_15_gram997_run24 : Option (Grid 11) := box17503_15_gram997_run24Rows.map Grid.ofRows
private theorem box17503_15_gram997_run24_eq : (box17503_15_gram997_run16.bind (run row17503Orientation.signs 8 0x20969285609495439062605292a19381908182a021a0a98064806520a28591a4)) = box17503_15_gram997_run24 := by decide +kernel

private def box17503_15_gram997_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram997_run24.bind (run row17503Orientation.signs 8 0x20969285609495439062605292a19381))).map Grid.toRows)
private def box17503_15_gram997_run32 : Option (Grid 11) := box17503_15_gram997_run32Rows.map Grid.ofRows
private theorem box17503_15_gram997_run32_eq : (box17503_15_gram997_run24.bind (run row17503Orientation.signs 8 0x20969285609495439062605292a19381)) = box17503_15_gram997_run32 := by decide +kernel

private theorem box17503_15_gram997_run : box17503_15_gram995_right.bind (run row17503Orientation.signs 40 0x20969285609495439062605292a19381908182a021a0a98064806520a28591a46084605254a143819081408182a0a9806480a25053a891a851a850a886a791a487a184a1a981a381a081908140818031) = box17503_15_gram997_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x20969285609495439062605292a19381908182a021a0a98064806520a28591a46084605254a143819081408182a0a9806480a25053a891a851a850a886a791a487a184a1a981a381a081908140818031 box17503_15_gram997_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x20969285609495439062605292a19381908182a021a0a98064806520a28591a46084605254a143819081408182a0a9806480a25053a891a851a850a886a791a4 box17503_15_gram997_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x20969285609495439062605292a19381908182a021a0a98064806520a28591a46084605254a143819081408182a0a980 box17503_15_gram997_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x20969285609495439062605292a19381908182a021a0a98064806520a28591a4 box17503_15_gram997_run24_eq (box17503_15_gram997_run32_eq))))

def box17503_15_gram997 : Tree 11 := .close 40 0x20969285609495439062605292a19381908182a021a0a98064806520a28591a46084605254a143819081408182a0a9806480a25053a891a851a850a886a791a487a184a1a981a381a081908140818031
private theorem box17503_15_gram997_checked : box17503_15_gram997.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram995_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram997_run (by decide +kernel)

def box17503_15_gram995 : Tree 11 := .split 4 0x605250a8a08184a0 1 8 (93685346199692) box17503_15_gram996 box17503_15_gram997
private theorem box17503_15_gram995_checked : box17503_15_gram995.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram991_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram995_run box17503_15_gram995_left_eq box17503_15_gram995_right_eq box17503_15_gram996_checked box17503_15_gram997_checked

def box17503_15_gram991 : Tree 11 := .split 4 0x51a4a081a041a031 8 10 (-115145091884018) box17503_15_gram992 box17503_15_gram995
private theorem box17503_15_gram991_checked : box17503_15_gram991.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram985_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram991_run box17503_15_gram991_left_eq box17503_15_gram991_right_eq box17503_15_gram992_checked box17503_15_gram995_checked

def box17503_15_gram985 : Tree 11 := .split 6 0x9041408191a484a1a9818031 1 10 (164259653656738) box17503_15_gram986 box17503_15_gram991
private theorem box17503_15_gram985_checked : box17503_15_gram985.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram979_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram985_run box17503_15_gram985_left_eq box17503_15_gram985_right_eq box17503_15_gram986_checked box17503_15_gram991_checked

def box17503_15_gram979 : Tree 11 := .split 0 0x0 1 8 (81750876334516) box17503_15_gram980 box17503_15_gram985
private theorem box17503_15_gram979_checked : box17503_15_gram979.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram961_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram979_run box17503_15_gram979_left_eq box17503_15_gram979_right_eq box17503_15_gram980_checked box17503_15_gram985_checked

def box17503_15_gram961 : Tree 11 := .split 1 0x91a4 8 10 (-127423732327198) box17503_15_gram962 box17503_15_gram979
theorem box17503_15_gram961_checked : box17503_15_gram961.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram960_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram961_run box17503_15_gram961_left_eq box17503_15_gram961_right_eq box17503_15_gram962_checked box17503_15_gram979_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
