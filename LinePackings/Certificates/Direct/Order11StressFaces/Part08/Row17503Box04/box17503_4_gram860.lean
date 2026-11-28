module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

/-! # Gram checks for row 17503 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_4_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram859_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_4_gram860_run0 : Option (Grid 11) := box17503_4_gram860_run0Rows.map Grid.ofRows
private theorem box17503_4_gram860_run0_eq : (box17503_4_gram859_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_4_gram860_run0 := by decide +kernel

private theorem box17503_4_gram860_run : box17503_4_gram859_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_4_gram860_run0 :=
  box17503_4_gram860_run0_eq

private def box17503_4_gram860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram860_run0 0 0 8 10 (-16944069611683) false).map Grid.toRows)
private def box17503_4_gram860_left : Option (Grid 11) := box17503_4_gram860_leftRows.map Grid.ofRows
private theorem box17503_4_gram860_left_eq : splitChild? row17503Orientation.signs box17503_4_gram860_run0 0 0 8 10 (-16944069611683) false = box17503_4_gram860_left := by decide +kernel

private def box17503_4_gram860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram860_run0 0 0 8 10 (-16944069611683) true).map Grid.toRows)
private def box17503_4_gram860_right : Option (Grid 11) := box17503_4_gram860_rightRows.map Grid.ofRows
private theorem box17503_4_gram860_right_eq : splitChild? row17503Orientation.signs box17503_4_gram860_run0 0 0 8 10 (-16944069611683) true = box17503_4_gram860_right := by decide +kernel

private theorem box17503_4_gram861_run : box17503_4_gram860_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram860_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram860_left

private def box17503_4_gram861_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram860_left 0 0 1 10 (119471492268051) false).map Grid.toRows)
private def box17503_4_gram861_left : Option (Grid 11) := box17503_4_gram861_leftRows.map Grid.ofRows
private theorem box17503_4_gram861_left_eq : splitChild? row17503Orientation.signs box17503_4_gram860_left 0 0 1 10 (119471492268051) false = box17503_4_gram861_left := by decide +kernel

private def box17503_4_gram861_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram860_left 0 0 1 10 (119471492268051) true).map Grid.toRows)
private def box17503_4_gram861_right : Option (Grid 11) := box17503_4_gram861_rightRows.map Grid.ofRows
private theorem box17503_4_gram861_right_eq : splitChild? row17503Orientation.signs box17503_4_gram860_left 0 0 1 10 (119471492268051) true = box17503_4_gram861_right := by decide +kernel

private theorem box17503_4_gram862_run : box17503_4_gram861_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram861_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram861_left

private def box17503_4_gram862_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram861_left 0 0 1 8 (121934801418028) false).map Grid.toRows)
private def box17503_4_gram862_left : Option (Grid 11) := box17503_4_gram862_leftRows.map Grid.ofRows
private theorem box17503_4_gram862_left_eq : splitChild? row17503Orientation.signs box17503_4_gram861_left 0 0 1 8 (121934801418028) false = box17503_4_gram862_left := by decide +kernel

private def box17503_4_gram862_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram861_left 0 0 1 8 (121934801418028) true).map Grid.toRows)
private def box17503_4_gram862_right : Option (Grid 11) := box17503_4_gram862_rightRows.map Grid.ofRows
private theorem box17503_4_gram862_right_eq : splitChild? row17503Orientation.signs box17503_4_gram861_left 0 0 1 8 (121934801418028) true = box17503_4_gram862_right := by decide +kernel

private def box17503_4_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram862_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_4_gram863_run0 : Option (Grid 11) := box17503_4_gram863_run0Rows.map Grid.ofRows
private theorem box17503_4_gram863_run0_eq : (box17503_4_gram862_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_4_gram863_run0 := by decide +kernel

private theorem box17503_4_gram863_run : box17503_4_gram862_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_4_gram863_run0 :=
  box17503_4_gram863_run0_eq

def box17503_4_gram863 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_4_gram863_checked : box17503_4_gram863.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram862_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram863_run (by decide +kernel)

private def box17503_4_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram862_right.bind (run row17503Orientation.signs 5 0x817387a171a887a3a381))).map Grid.toRows)
private def box17503_4_gram864_run0 : Option (Grid 11) := box17503_4_gram864_run0Rows.map Grid.ofRows
private theorem box17503_4_gram864_run0_eq : (box17503_4_gram862_right.bind (run row17503Orientation.signs 5 0x817387a171a887a3a381)) = box17503_4_gram864_run0 := by decide +kernel

private theorem box17503_4_gram864_run : box17503_4_gram862_right.bind (run row17503Orientation.signs 5 0x817387a171a887a3a381) = box17503_4_gram864_run0 :=
  box17503_4_gram864_run0_eq

def box17503_4_gram864 : Tree 11 := .close 5 0x817387a171a887a3a381
private theorem box17503_4_gram864_checked : box17503_4_gram864.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram862_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram864_run (by decide +kernel)

def box17503_4_gram862 : Tree 11 := .split 0 0x0 1 8 (121934801418028) box17503_4_gram863 box17503_4_gram864
private theorem box17503_4_gram862_checked : box17503_4_gram862.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram861_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram862_run box17503_4_gram862_left_eq box17503_4_gram862_right_eq box17503_4_gram863_checked box17503_4_gram864_checked

private def box17503_4_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram861_right.bind (run row17503Orientation.signs 3 0x918484a1a041))).map Grid.toRows)
private def box17503_4_gram865_run0 : Option (Grid 11) := box17503_4_gram865_run0Rows.map Grid.ofRows
private theorem box17503_4_gram865_run0_eq : (box17503_4_gram861_right.bind (run row17503Orientation.signs 3 0x918484a1a041)) = box17503_4_gram865_run0 := by decide +kernel

private theorem box17503_4_gram865_run : box17503_4_gram861_right.bind (run row17503Orientation.signs 3 0x918484a1a041) = box17503_4_gram865_run0 :=
  box17503_4_gram865_run0_eq

private def box17503_4_gram865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram865_run0 0 0 1 8 (121934801418028) false).map Grid.toRows)
private def box17503_4_gram865_left : Option (Grid 11) := box17503_4_gram865_leftRows.map Grid.ofRows
private theorem box17503_4_gram865_left_eq : splitChild? row17503Orientation.signs box17503_4_gram865_run0 0 0 1 8 (121934801418028) false = box17503_4_gram865_left := by decide +kernel

private def box17503_4_gram865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram865_run0 0 0 1 8 (121934801418028) true).map Grid.toRows)
private def box17503_4_gram865_right : Option (Grid 11) := box17503_4_gram865_rightRows.map Grid.ofRows
private theorem box17503_4_gram865_right_eq : splitChild? row17503Orientation.signs box17503_4_gram865_run0 0 0 1 8 (121934801418028) true = box17503_4_gram865_right := by decide +kernel

private def box17503_4_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram865_left.bind (run row17503Orientation.signs 8 0x6073639260929052923195802130321021a870a8a28587a393819081903182a0a25050a891a4a981a3819381a0818031))).map Grid.toRows)
private def box17503_4_gram866_run0 : Option (Grid 11) := box17503_4_gram866_run0Rows.map Grid.ofRows
private theorem box17503_4_gram866_run0_eq : (box17503_4_gram865_left.bind (run row17503Orientation.signs 8 0x6073639260929052923195802130321021a870a8a28587a393819081903182a0a25050a891a4a981a3819381a0818031)) = box17503_4_gram866_run0 := by decide +kernel

private def box17503_4_gram866_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram866_run0.bind (run row17503Orientation.signs 8 0x6073639260929052923195802130321021a870a8a28587a393819081903182a0))).map Grid.toRows)
private def box17503_4_gram866_run8 : Option (Grid 11) := box17503_4_gram866_run8Rows.map Grid.ofRows
private theorem box17503_4_gram866_run8_eq : (box17503_4_gram866_run0.bind (run row17503Orientation.signs 8 0x6073639260929052923195802130321021a870a8a28587a393819081903182a0)) = box17503_4_gram866_run8 := by decide +kernel

private def box17503_4_gram866_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram866_run8.bind (run row17503Orientation.signs 8 0x60736392609290529231958021303210))).map Grid.toRows)
private def box17503_4_gram866_run16 : Option (Grid 11) := box17503_4_gram866_run16Rows.map Grid.ofRows
private theorem box17503_4_gram866_run16_eq : (box17503_4_gram866_run8.bind (run row17503Orientation.signs 8 0x60736392609290529231958021303210)) = box17503_4_gram866_run16 := by decide +kernel

private theorem box17503_4_gram866_run : box17503_4_gram865_left.bind (run row17503Orientation.signs 24 0x6073639260929052923195802130321021a870a8a28587a393819081903182a0a25050a891a4a981a3819381a0818031) = box17503_4_gram866_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x6073639260929052923195802130321021a870a8a28587a393819081903182a0a25050a891a4a981a3819381a0818031 box17503_4_gram866_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x6073639260929052923195802130321021a870a8a28587a393819081903182a0 box17503_4_gram866_run8_eq (box17503_4_gram866_run16_eq))

def box17503_4_gram866 : Tree 11 := .close 24 0x6073639260929052923195802130321021a870a8a28587a393819081903182a0a25050a891a4a981a3819381a0818031
private theorem box17503_4_gram866_checked : box17503_4_gram866.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram865_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram866_run (by decide +kernel)

private def box17503_4_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram865_right.bind (run row17503Orientation.signs 7 0x5183903153a8a3819381a0818031))).map Grid.toRows)
private def box17503_4_gram867_run0 : Option (Grid 11) := box17503_4_gram867_run0Rows.map Grid.ofRows
private theorem box17503_4_gram867_run0_eq : (box17503_4_gram865_right.bind (run row17503Orientation.signs 7 0x5183903153a8a3819381a0818031)) = box17503_4_gram867_run0 := by decide +kernel

private theorem box17503_4_gram867_run : box17503_4_gram865_right.bind (run row17503Orientation.signs 7 0x5183903153a8a3819381a0818031) = box17503_4_gram867_run0 :=
  box17503_4_gram867_run0_eq

private def box17503_4_gram867_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram867_run0 0 0 1 10 (132287420100097) false).map Grid.toRows)
private def box17503_4_gram867_left : Option (Grid 11) := box17503_4_gram867_leftRows.map Grid.ofRows
private theorem box17503_4_gram867_left_eq : splitChild? row17503Orientation.signs box17503_4_gram867_run0 0 0 1 10 (132287420100097) false = box17503_4_gram867_left := by decide +kernel

private def box17503_4_gram867_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram867_run0 0 0 1 10 (132287420100097) true).map Grid.toRows)
private def box17503_4_gram867_right : Option (Grid 11) := box17503_4_gram867_rightRows.map Grid.ofRows
private theorem box17503_4_gram867_right_eq : splitChild? row17503Orientation.signs box17503_4_gram867_run0 0 0 1 10 (132287420100097) true = box17503_4_gram867_right := by decide +kernel

private def box17503_4_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram867_left.bind (run row17503Orientation.signs 8 0x9276928572859781957182a0a087918487a175a1a25184a075a851a887a340a1a381a081))).map Grid.toRows)
private def box17503_4_gram868_run0 : Option (Grid 11) := box17503_4_gram868_run0Rows.map Grid.ofRows
private theorem box17503_4_gram868_run0_eq : (box17503_4_gram867_left.bind (run row17503Orientation.signs 8 0x9276928572859781957182a0a087918487a175a1a25184a075a851a887a340a1a381a081)) = box17503_4_gram868_run0 := by decide +kernel

private def box17503_4_gram868_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram868_run0.bind (run row17503Orientation.signs 8 0x9276928572859781957182a0a087918487a175a1))).map Grid.toRows)
private def box17503_4_gram868_run8 : Option (Grid 11) := box17503_4_gram868_run8Rows.map Grid.ofRows
private theorem box17503_4_gram868_run8_eq : (box17503_4_gram868_run0.bind (run row17503Orientation.signs 8 0x9276928572859781957182a0a087918487a175a1)) = box17503_4_gram868_run8 := by decide +kernel

private def box17503_4_gram868_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram868_run8.bind (run row17503Orientation.signs 2 0x92769285))).map Grid.toRows)
private def box17503_4_gram868_run16 : Option (Grid 11) := box17503_4_gram868_run16Rows.map Grid.ofRows
private theorem box17503_4_gram868_run16_eq : (box17503_4_gram868_run8.bind (run row17503Orientation.signs 2 0x92769285)) = box17503_4_gram868_run16 := by decide +kernel

private theorem box17503_4_gram868_run : box17503_4_gram867_left.bind (run row17503Orientation.signs 18 0x9276928572859781957182a0a087918487a175a1a25184a075a851a887a340a1a381a081) = box17503_4_gram868_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x9276928572859781957182a0a087918487a175a1a25184a075a851a887a340a1a381a081 box17503_4_gram868_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x9276928572859781957182a0a087918487a175a1 box17503_4_gram868_run8_eq (box17503_4_gram868_run16_eq))

def box17503_4_gram868 : Tree 11 := .close 18 0x9276928572859781957182a0a087918487a175a1a25184a075a851a887a340a1a381a081
private theorem box17503_4_gram868_checked : box17503_4_gram868.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram867_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram868_run (by decide +kernel)

private def box17503_4_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram867_right.bind (run row17503Orientation.signs 8 0x321021a432944293923142a021a032404298a285928582a042a0a285938182a09580918490844381a25184a051a850a851a440a1a041))).map Grid.toRows)
private def box17503_4_gram869_run0 : Option (Grid 11) := box17503_4_gram869_run0Rows.map Grid.ofRows
private theorem box17503_4_gram869_run0_eq : (box17503_4_gram867_right.bind (run row17503Orientation.signs 8 0x321021a432944293923142a021a032404298a285928582a042a0a285938182a09580918490844381a25184a051a850a851a440a1a041)) = box17503_4_gram869_run0 := by decide +kernel

private def box17503_4_gram869_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram869_run0.bind (run row17503Orientation.signs 8 0x321021a432944293923142a021a032404298a285928582a042a0a285938182a0958091849084))).map Grid.toRows)
private def box17503_4_gram869_run8 : Option (Grid 11) := box17503_4_gram869_run8Rows.map Grid.ofRows
private theorem box17503_4_gram869_run8_eq : (box17503_4_gram869_run0.bind (run row17503Orientation.signs 8 0x321021a432944293923142a021a032404298a285928582a042a0a285938182a0958091849084)) = box17503_4_gram869_run8 := by decide +kernel

private def box17503_4_gram869_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram869_run8.bind (run row17503Orientation.signs 8 0x321021a432944293923142a021a032404298a2859285))).map Grid.toRows)
private def box17503_4_gram869_run16 : Option (Grid 11) := box17503_4_gram869_run16Rows.map Grid.ofRows
private theorem box17503_4_gram869_run16_eq : (box17503_4_gram869_run8.bind (run row17503Orientation.signs 8 0x321021a432944293923142a021a032404298a2859285)) = box17503_4_gram869_run16 := by decide +kernel

private def box17503_4_gram869_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram869_run16.bind (run row17503Orientation.signs 3 0x321021a43294))).map Grid.toRows)
private def box17503_4_gram869_run24 : Option (Grid 11) := box17503_4_gram869_run24Rows.map Grid.ofRows
private theorem box17503_4_gram869_run24_eq : (box17503_4_gram869_run16.bind (run row17503Orientation.signs 3 0x321021a43294)) = box17503_4_gram869_run24 := by decide +kernel

private theorem box17503_4_gram869_run : box17503_4_gram867_right.bind (run row17503Orientation.signs 27 0x321021a432944293923142a021a032404298a285928582a042a0a285938182a09580918490844381a25184a051a850a851a440a1a041) = box17503_4_gram869_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x321021a432944293923142a021a032404298a285928582a042a0a285938182a09580918490844381a25184a051a850a851a440a1a041 box17503_4_gram869_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x321021a432944293923142a021a032404298a285928582a042a0a285938182a0958091849084 box17503_4_gram869_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x321021a432944293923142a021a032404298a2859285 box17503_4_gram869_run16_eq (box17503_4_gram869_run24_eq)))

def box17503_4_gram869 : Tree 11 := .close 27 0x321021a432944293923142a021a032404298a285928582a042a0a285938182a09580918490844381a25184a051a850a851a440a1a041
private theorem box17503_4_gram869_checked : box17503_4_gram869.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram867_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram869_run (by decide +kernel)

def box17503_4_gram867 : Tree 11 := .split 7 0x5183903153a8a3819381a0818031 1 10 (132287420100097) box17503_4_gram868 box17503_4_gram869
private theorem box17503_4_gram867_checked : box17503_4_gram867.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram865_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram867_run box17503_4_gram867_left_eq box17503_4_gram867_right_eq box17503_4_gram868_checked box17503_4_gram869_checked

def box17503_4_gram865 : Tree 11 := .split 3 0x918484a1a041 1 8 (121934801418028) box17503_4_gram866 box17503_4_gram867
private theorem box17503_4_gram865_checked : box17503_4_gram865.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram861_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram865_run box17503_4_gram865_left_eq box17503_4_gram865_right_eq box17503_4_gram866_checked box17503_4_gram867_checked

def box17503_4_gram861 : Tree 11 := .split 0 0x0 1 10 (119471492268051) box17503_4_gram862 box17503_4_gram865
private theorem box17503_4_gram861_checked : box17503_4_gram861.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram860_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram861_run box17503_4_gram861_left_eq box17503_4_gram861_right_eq box17503_4_gram862_checked box17503_4_gram865_checked

private def box17503_4_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram860_right.bind (run row17503Orientation.signs 3 0xa081a083a381))).map Grid.toRows)
private def box17503_4_gram870_run0 : Option (Grid 11) := box17503_4_gram870_run0Rows.map Grid.ofRows
private theorem box17503_4_gram870_run0_eq : (box17503_4_gram860_right.bind (run row17503Orientation.signs 3 0xa081a083a381)) = box17503_4_gram870_run0 := by decide +kernel

private theorem box17503_4_gram870_run : box17503_4_gram860_right.bind (run row17503Orientation.signs 3 0xa081a083a381) = box17503_4_gram870_run0 :=
  box17503_4_gram870_run0_eq

private def box17503_4_gram870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram870_run0 0 0 1 10 (119471492268051) false).map Grid.toRows)
private def box17503_4_gram870_left : Option (Grid 11) := box17503_4_gram870_leftRows.map Grid.ofRows
private theorem box17503_4_gram870_left_eq : splitChild? row17503Orientation.signs box17503_4_gram870_run0 0 0 1 10 (119471492268051) false = box17503_4_gram870_left := by decide +kernel

private def box17503_4_gram870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram870_run0 0 0 1 10 (119471492268051) true).map Grid.toRows)
private def box17503_4_gram870_right : Option (Grid 11) := box17503_4_gram870_rightRows.map Grid.ofRows
private theorem box17503_4_gram870_right_eq : splitChild? row17503Orientation.signs box17503_4_gram870_run0 0 0 1 10 (119471492268051) true = box17503_4_gram870_right := by decide +kernel

private def box17503_4_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram870_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_4_gram871_run0 : Option (Grid 11) := box17503_4_gram871_run0Rows.map Grid.ofRows
private theorem box17503_4_gram871_run0_eq : (box17503_4_gram870_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_4_gram871_run0 := by decide +kernel

private theorem box17503_4_gram871_run : box17503_4_gram870_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_4_gram871_run0 :=
  box17503_4_gram871_run0_eq

def box17503_4_gram871 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_4_gram871_checked : box17503_4_gram871.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram870_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram871_run (by decide +kernel)

private def box17503_4_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram870_right.bind (run row17503Orientation.signs 8 0x71a887a3a341a8404310439893849184403184a043104398403184a043104398403184a0431040314310439884a0403143104398403184a04398403184a043104031439884a0431040a1a041))).map Grid.toRows)
private def box17503_4_gram872_run0 : Option (Grid 11) := box17503_4_gram872_run0Rows.map Grid.ofRows
private theorem box17503_4_gram872_run0_eq : (box17503_4_gram870_right.bind (run row17503Orientation.signs 8 0x71a887a3a341a8404310439893849184403184a043104398403184a043104398403184a0431040314310439884a0403143104398403184a04398403184a043104031439884a0431040a1a041)) = box17503_4_gram872_run0 := by decide +kernel

private def box17503_4_gram872_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram872_run0.bind (run row17503Orientation.signs 8 0x71a887a3a341a8404310439893849184403184a043104398403184a043104398403184a0431040314310439884a0403143104398403184a043984031))).map Grid.toRows)
private def box17503_4_gram872_run8 : Option (Grid 11) := box17503_4_gram872_run8Rows.map Grid.ofRows
private theorem box17503_4_gram872_run8_eq : (box17503_4_gram872_run0.bind (run row17503Orientation.signs 8 0x71a887a3a341a8404310439893849184403184a043104398403184a043104398403184a0431040314310439884a0403143104398403184a043984031)) = box17503_4_gram872_run8 := by decide +kernel

private def box17503_4_gram872_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram872_run8.bind (run row17503Orientation.signs 8 0x71a887a3a341a8404310439893849184403184a043104398403184a043104398403184a04310403143104398))).map Grid.toRows)
private def box17503_4_gram872_run16 : Option (Grid 11) := box17503_4_gram872_run16Rows.map Grid.ofRows
private theorem box17503_4_gram872_run16_eq : (box17503_4_gram872_run8.bind (run row17503Orientation.signs 8 0x71a887a3a341a8404310439893849184403184a043104398403184a043104398403184a04310403143104398)) = box17503_4_gram872_run16 := by decide +kernel

private def box17503_4_gram872_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram872_run16.bind (run row17503Orientation.signs 8 0x71a887a3a341a8404310439893849184403184a043104398403184a0))).map Grid.toRows)
private def box17503_4_gram872_run24 : Option (Grid 11) := box17503_4_gram872_run24Rows.map Grid.ofRows
private theorem box17503_4_gram872_run24_eq : (box17503_4_gram872_run16.bind (run row17503Orientation.signs 8 0x71a887a3a341a8404310439893849184403184a043104398403184a0)) = box17503_4_gram872_run24 := by decide +kernel

private def box17503_4_gram872_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram872_run24.bind (run row17503Orientation.signs 6 0x71a887a3a341a84043104398))).map Grid.toRows)
private def box17503_4_gram872_run32 : Option (Grid 11) := box17503_4_gram872_run32Rows.map Grid.ofRows
private theorem box17503_4_gram872_run32_eq : (box17503_4_gram872_run24.bind (run row17503Orientation.signs 6 0x71a887a3a341a84043104398)) = box17503_4_gram872_run32 := by decide +kernel

private theorem box17503_4_gram872_run : box17503_4_gram870_right.bind (run row17503Orientation.signs 38 0x71a887a3a341a8404310439893849184403184a043104398403184a043104398403184a0431040314310439884a0403143104398403184a04398403184a043104031439884a0431040a1a041) = box17503_4_gram872_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x71a887a3a341a8404310439893849184403184a043104398403184a043104398403184a0431040314310439884a0403143104398403184a04398403184a043104031439884a0431040a1a041 box17503_4_gram872_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x71a887a3a341a8404310439893849184403184a043104398403184a043104398403184a0431040314310439884a0403143104398403184a043984031 box17503_4_gram872_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x71a887a3a341a8404310439893849184403184a043104398403184a043104398403184a04310403143104398 box17503_4_gram872_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x71a887a3a341a8404310439893849184403184a043104398403184a0 box17503_4_gram872_run24_eq (box17503_4_gram872_run32_eq))))

private def box17503_4_gram872_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram872_run32 0 0 1 8 (121934801418028) false).map Grid.toRows)
private def box17503_4_gram872_left : Option (Grid 11) := box17503_4_gram872_leftRows.map Grid.ofRows
private theorem box17503_4_gram872_left_eq : splitChild? row17503Orientation.signs box17503_4_gram872_run32 0 0 1 8 (121934801418028) false = box17503_4_gram872_left := by decide +kernel

private def box17503_4_gram872_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram872_run32 0 0 1 8 (121934801418028) true).map Grid.toRows)
private def box17503_4_gram872_right : Option (Grid 11) := box17503_4_gram872_rightRows.map Grid.ofRows
private theorem box17503_4_gram872_right_eq : splitChild? row17503Orientation.signs box17503_4_gram872_run32 0 0 1 8 (121934801418028) true = box17503_4_gram872_right := by decide +kernel

private def box17503_4_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram872_left.bind (run row17503Orientation.signs 3 0x87a1a8718731))).map Grid.toRows)
private def box17503_4_gram873_run0 : Option (Grid 11) := box17503_4_gram873_run0Rows.map Grid.ofRows
private theorem box17503_4_gram873_run0_eq : (box17503_4_gram872_left.bind (run row17503Orientation.signs 3 0x87a1a8718731)) = box17503_4_gram873_run0 := by decide +kernel

private theorem box17503_4_gram873_run : box17503_4_gram872_left.bind (run row17503Orientation.signs 3 0x87a1a8718731) = box17503_4_gram873_run0 :=
  box17503_4_gram873_run0_eq

def box17503_4_gram873 : Tree 11 := .close 3 0x87a1a8718731
private theorem box17503_4_gram873_checked : box17503_4_gram873.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram872_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram873_run (by decide +kernel)

private def box17503_4_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram872_right.bind (run row17503Orientation.signs 8 0x90626032923190312130321021877296978387a193819231))).map Grid.toRows)
private def box17503_4_gram874_run0 : Option (Grid 11) := box17503_4_gram874_run0Rows.map Grid.ofRows
private theorem box17503_4_gram874_run0_eq : (box17503_4_gram872_right.bind (run row17503Orientation.signs 8 0x90626032923190312130321021877296978387a193819231)) = box17503_4_gram874_run0 := by decide +kernel

private def box17503_4_gram874_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram874_run0.bind (run row17503Orientation.signs 4 0x9062603292319031))).map Grid.toRows)
private def box17503_4_gram874_run8 : Option (Grid 11) := box17503_4_gram874_run8Rows.map Grid.ofRows
private theorem box17503_4_gram874_run8_eq : (box17503_4_gram874_run0.bind (run row17503Orientation.signs 4 0x9062603292319031)) = box17503_4_gram874_run8 := by decide +kernel

private theorem box17503_4_gram874_run : box17503_4_gram872_right.bind (run row17503Orientation.signs 12 0x90626032923190312130321021877296978387a193819231) = box17503_4_gram874_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x90626032923190312130321021877296978387a193819231 box17503_4_gram874_run0_eq (box17503_4_gram874_run8_eq)

def box17503_4_gram874 : Tree 11 := .close 12 0x90626032923190312130321021877296978387a193819231
private theorem box17503_4_gram874_checked : box17503_4_gram874.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram872_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram874_run (by decide +kernel)

def box17503_4_gram872 : Tree 11 := .split 38 0x71a887a3a341a8404310439893849184403184a043104398403184a043104398403184a0431040314310439884a0403143104398403184a04398403184a043104031439884a0431040a1a041 1 8 (121934801418028) box17503_4_gram873 box17503_4_gram874
private theorem box17503_4_gram872_checked : box17503_4_gram872.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram870_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram872_run box17503_4_gram872_left_eq box17503_4_gram872_right_eq box17503_4_gram873_checked box17503_4_gram874_checked

def box17503_4_gram870 : Tree 11 := .split 3 0xa081a083a381 1 10 (119471492268051) box17503_4_gram871 box17503_4_gram872
private theorem box17503_4_gram870_checked : box17503_4_gram870.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram860_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram870_run box17503_4_gram870_left_eq box17503_4_gram870_right_eq box17503_4_gram871_checked box17503_4_gram872_checked

def box17503_4_gram860 : Tree 11 := .split 1 0x8031 8 10 (-16944069611683) box17503_4_gram861 box17503_4_gram870
theorem box17503_4_gram860_checked : box17503_4_gram860.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram859_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram860_run box17503_4_gram860_left_eq box17503_4_gram860_right_eq box17503_4_gram861_checked box17503_4_gram870_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
