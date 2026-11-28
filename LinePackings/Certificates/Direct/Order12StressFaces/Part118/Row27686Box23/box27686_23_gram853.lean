module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_23_gram853_run : box27686_23_gram852_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram852_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram852_left

private def box27686_23_gram853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram852_left 0 0 3 7 (42514645235178) false).map Grid.toRows)
private def box27686_23_gram853_left : Option (Grid 12) := box27686_23_gram853_leftRows.map Grid.ofRows
private theorem box27686_23_gram853_left_eq : splitChild? row27686Orientation.signs box27686_23_gram852_left 0 0 3 7 (42514645235178) false = box27686_23_gram853_left := by decide +kernel

private def box27686_23_gram853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram852_left 0 0 3 7 (42514645235178) true).map Grid.toRows)
private def box27686_23_gram853_right : Option (Grid 12) := box27686_23_gram853_rightRows.map Grid.ofRows
private theorem box27686_23_gram853_right_eq : splitChild? row27686Orientation.signs box27686_23_gram852_left 0 0 3 7 (42514645235178) true = box27686_23_gram853_right := by decide +kernel

private theorem box27686_23_gram854_run : box27686_23_gram853_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram853_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram853_left

private def box27686_23_gram854_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram853_left 0 0 1 7 (-94359057447180) false).map Grid.toRows)
private def box27686_23_gram854_left : Option (Grid 12) := box27686_23_gram854_leftRows.map Grid.ofRows
private theorem box27686_23_gram854_left_eq : splitChild? row27686Orientation.signs box27686_23_gram853_left 0 0 1 7 (-94359057447180) false = box27686_23_gram854_left := by decide +kernel

private def box27686_23_gram854_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram853_left 0 0 1 7 (-94359057447180) true).map Grid.toRows)
private def box27686_23_gram854_right : Option (Grid 12) := box27686_23_gram854_rightRows.map Grid.ofRows
private theorem box27686_23_gram854_right_eq : splitChild? row27686Orientation.signs box27686_23_gram853_left 0 0 1 7 (-94359057447180) true = box27686_23_gram854_right := by decide +kernel

private def box27686_23_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram854_left.bind (run row27686Orientation.signs 1 0x8471))).map Grid.toRows)
private def box27686_23_gram855_run0 : Option (Grid 12) := box27686_23_gram855_run0Rows.map Grid.ofRows
private theorem box27686_23_gram855_run0_eq : (box27686_23_gram854_left.bind (run row27686Orientation.signs 1 0x8471)) = box27686_23_gram855_run0 := by decide +kernel

private theorem box27686_23_gram855_run : box27686_23_gram854_left.bind (run row27686Orientation.signs 1 0x8471) = box27686_23_gram855_run0 :=
  box27686_23_gram855_run0_eq

private def box27686_23_gram855_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram855_run0 0 0 1 10 (48814234817367) false).map Grid.toRows)
private def box27686_23_gram855_left : Option (Grid 12) := box27686_23_gram855_leftRows.map Grid.ofRows
private theorem box27686_23_gram855_left_eq : splitChild? row27686Orientation.signs box27686_23_gram855_run0 0 0 1 10 (48814234817367) false = box27686_23_gram855_left := by decide +kernel

private def box27686_23_gram855_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram855_run0 0 0 1 10 (48814234817367) true).map Grid.toRows)
private def box27686_23_gram855_right : Option (Grid 12) := box27686_23_gram855_rightRows.map Grid.ofRows
private theorem box27686_23_gram855_right_eq : splitChild? row27686Orientation.signs box27686_23_gram855_run0 0 0 1 10 (48814234817367) true = box27686_23_gram855_right := by decide +kernel

private def box27686_23_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram855_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_23_gram856_run0 : Option (Grid 12) := box27686_23_gram856_run0Rows.map Grid.ofRows
private theorem box27686_23_gram856_run0_eq : (box27686_23_gram855_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_23_gram856_run0 := by decide +kernel

private theorem box27686_23_gram856_run : box27686_23_gram855_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_23_gram856_run0 :=
  box27686_23_gram856_run0_eq

private def box27686_23_gram856_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram856_run0 0 0 3 7 (30678468893283) false).map Grid.toRows)
private def box27686_23_gram856_left : Option (Grid 12) := box27686_23_gram856_leftRows.map Grid.ofRows
private theorem box27686_23_gram856_left_eq : splitChild? row27686Orientation.signs box27686_23_gram856_run0 0 0 3 7 (30678468893283) false = box27686_23_gram856_left := by decide +kernel

private def box27686_23_gram856_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram856_run0 0 0 3 7 (30678468893283) true).map Grid.toRows)
private def box27686_23_gram856_right : Option (Grid 12) := box27686_23_gram856_rightRows.map Grid.ofRows
private theorem box27686_23_gram856_right_eq : splitChild? row27686Orientation.signs box27686_23_gram856_run0 0 0 3 7 (30678468893283) true = box27686_23_gram856_right := by decide +kernel

private def box27686_23_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram856_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_23_gram857_run0 : Option (Grid 12) := box27686_23_gram857_run0Rows.map Grid.ofRows
private theorem box27686_23_gram857_run0_eq : (box27686_23_gram856_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031)) = box27686_23_gram857_run0 := by decide +kernel

private theorem box27686_23_gram857_run : box27686_23_gram856_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031) = box27686_23_gram857_run0 :=
  box27686_23_gram857_run0_eq

def box27686_23_gram857 : Tree 12 := .close 10 0x874184909840983084a7807387a187a3a3717031
private theorem box27686_23_gram857_checked : box27686_23_gram857.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram856_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram857_run (by decide +kernel)

private def box27686_23_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram856_right.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
private def box27686_23_gram858_run0 : Option (Grid 12) := box27686_23_gram858_run0Rows.map Grid.ofRows
private theorem box27686_23_gram858_run0_eq : (box27686_23_gram856_right.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_23_gram858_run0 := by decide +kernel

private theorem box27686_23_gram858_run : box27686_23_gram856_right.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_23_gram858_run0 :=
  box27686_23_gram858_run0_eq

private def box27686_23_gram858_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram858_run0 0 0 1 7 (-105745263104633) false).map Grid.toRows)
private def box27686_23_gram858_left : Option (Grid 12) := box27686_23_gram858_leftRows.map Grid.ofRows
private theorem box27686_23_gram858_left_eq : splitChild? row27686Orientation.signs box27686_23_gram858_run0 0 0 1 7 (-105745263104633) false = box27686_23_gram858_left := by decide +kernel

private def box27686_23_gram858_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram858_run0 0 0 1 7 (-105745263104633) true).map Grid.toRows)
private def box27686_23_gram858_right : Option (Grid 12) := box27686_23_gram858_rightRows.map Grid.ofRows
private theorem box27686_23_gram858_right_eq : splitChild? row27686Orientation.signs box27686_23_gram858_run0 0 0 1 7 (-105745263104633) true = box27686_23_gram858_right := by decide +kernel

private def box27686_23_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram858_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371))).map Grid.toRows)
private def box27686_23_gram859_run0 : Option (Grid 12) := box27686_23_gram859_run0Rows.map Grid.ofRows
private theorem box27686_23_gram859_run0_eq : (box27686_23_gram858_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371)) = box27686_23_gram859_run0 := by decide +kernel

private theorem box27686_23_gram859_run : box27686_23_gram858_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371) = box27686_23_gram859_run0 :=
  box27686_23_gram859_run0_eq

def box27686_23_gram859 : Tree 12 := .close 9 0x987387a19871974187a391739143a3714371
private theorem box27686_23_gram859_checked : box27686_23_gram859.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram858_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram859_run (by decide +kernel)

private def box27686_23_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram858_right.bind (run row27686Orientation.signs 8 0x8741849098108073914387a143717031))).map Grid.toRows)
private def box27686_23_gram860_run0 : Option (Grid 12) := box27686_23_gram860_run0Rows.map Grid.ofRows
private theorem box27686_23_gram860_run0_eq : (box27686_23_gram858_right.bind (run row27686Orientation.signs 8 0x8741849098108073914387a143717031)) = box27686_23_gram860_run0 := by decide +kernel

private theorem box27686_23_gram860_run : box27686_23_gram858_right.bind (run row27686Orientation.signs 8 0x8741849098108073914387a143717031) = box27686_23_gram860_run0 :=
  box27686_23_gram860_run0_eq

def box27686_23_gram860 : Tree 12 := .close 8 0x8741849098108073914387a143717031
private theorem box27686_23_gram860_checked : box27686_23_gram860.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram858_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram860_run (by decide +kernel)

def box27686_23_gram858 : Tree 12 := .split 2 0x87a3a371 1 7 (-105745263104633) box27686_23_gram859 box27686_23_gram860
private theorem box27686_23_gram858_checked : box27686_23_gram858.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram856_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram858_run box27686_23_gram858_left_eq box27686_23_gram858_right_eq box27686_23_gram859_checked box27686_23_gram860_checked

def box27686_23_gram856 : Tree 12 := .split 1 0xa471 3 7 (30678468893283) box27686_23_gram857 box27686_23_gram858
private theorem box27686_23_gram856_checked : box27686_23_gram856.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram855_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram856_run box27686_23_gram856_left_eq box27686_23_gram856_right_eq box27686_23_gram857_checked box27686_23_gram858_checked

private def box27686_23_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram855_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_23_gram861_run0 : Option (Grid 12) := box27686_23_gram861_run0Rows.map Grid.ofRows
private theorem box27686_23_gram861_run0_eq : (box27686_23_gram855_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_23_gram861_run0 := by decide +kernel

private theorem box27686_23_gram861_run : box27686_23_gram855_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_23_gram861_run0 :=
  box27686_23_gram861_run0_eq

private def box27686_23_gram861_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram861_run0 0 0 3 7 (30678468893283) false).map Grid.toRows)
private def box27686_23_gram861_left : Option (Grid 12) := box27686_23_gram861_leftRows.map Grid.ofRows
private theorem box27686_23_gram861_left_eq : splitChild? row27686Orientation.signs box27686_23_gram861_run0 0 0 3 7 (30678468893283) false = box27686_23_gram861_left := by decide +kernel

private def box27686_23_gram861_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram861_run0 0 0 3 7 (30678468893283) true).map Grid.toRows)
private def box27686_23_gram861_right : Option (Grid 12) := box27686_23_gram861_rightRows.map Grid.ofRows
private theorem box27686_23_gram861_right_eq : splitChild? row27686Orientation.signs box27686_23_gram861_run0 0 0 3 7 (30678468893283) true = box27686_23_gram861_right := by decide +kernel

private def box27686_23_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram861_left.bind (run row27686Orientation.signs 11 0x917497839840983084a7807387a187a39173a3717031))).map Grid.toRows)
private def box27686_23_gram862_run0 : Option (Grid 12) := box27686_23_gram862_run0Rows.map Grid.ofRows
private theorem box27686_23_gram862_run0_eq : (box27686_23_gram861_left.bind (run row27686Orientation.signs 11 0x917497839840983084a7807387a187a39173a3717031)) = box27686_23_gram862_run0 := by decide +kernel

private theorem box27686_23_gram862_run : box27686_23_gram861_left.bind (run row27686Orientation.signs 11 0x917497839840983084a7807387a187a39173a3717031) = box27686_23_gram862_run0 :=
  box27686_23_gram862_run0_eq

def box27686_23_gram862 : Tree 12 := .close 11 0x917497839840983084a7807387a187a39173a3717031
private theorem box27686_23_gram862_checked : box27686_23_gram862.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram861_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram862_run (by decide +kernel)

private def box27686_23_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram861_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_23_gram863_run0 : Option (Grid 12) := box27686_23_gram863_run0Rows.map Grid.ofRows
private theorem box27686_23_gram863_run0_eq : (box27686_23_gram861_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031)) = box27686_23_gram863_run0 := by decide +kernel

private theorem box27686_23_gram863_run : box27686_23_gram861_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031) = box27686_23_gram863_run0 :=
  box27686_23_gram863_run0_eq

def box27686_23_gram863 : Tree 12 := .close 9 0x87418490984084a7807387a187a3a3717031
private theorem box27686_23_gram863_checked : box27686_23_gram863.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram861_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram863_run (by decide +kernel)

def box27686_23_gram861 : Tree 12 := .split 1 0xa471 3 7 (30678468893283) box27686_23_gram862 box27686_23_gram863
private theorem box27686_23_gram861_checked : box27686_23_gram861.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram855_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram861_run box27686_23_gram861_left_eq box27686_23_gram861_right_eq box27686_23_gram862_checked box27686_23_gram863_checked

def box27686_23_gram855 : Tree 12 := .split 1 0x8471 1 10 (48814234817367) box27686_23_gram856 box27686_23_gram861
private theorem box27686_23_gram855_checked : box27686_23_gram855.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram854_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram855_run box27686_23_gram855_left_eq box27686_23_gram855_right_eq box27686_23_gram856_checked box27686_23_gram861_checked

private def box27686_23_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram854_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_23_gram864_run0 : Option (Grid 12) := box27686_23_gram864_run0Rows.map Grid.ofRows
private theorem box27686_23_gram864_run0_eq : (box27686_23_gram854_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_23_gram864_run0 := by decide +kernel

private theorem box27686_23_gram864_run : box27686_23_gram854_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_23_gram864_run0 :=
  box27686_23_gram864_run0_eq

private def box27686_23_gram864_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram864_run0 0 0 1 10 (48814234817367) false).map Grid.toRows)
private def box27686_23_gram864_left : Option (Grid 12) := box27686_23_gram864_leftRows.map Grid.ofRows
private theorem box27686_23_gram864_left_eq : splitChild? row27686Orientation.signs box27686_23_gram864_run0 0 0 1 10 (48814234817367) false = box27686_23_gram864_left := by decide +kernel

private def box27686_23_gram864_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram864_run0 0 0 1 10 (48814234817367) true).map Grid.toRows)
private def box27686_23_gram864_right : Option (Grid 12) := box27686_23_gram864_rightRows.map Grid.ofRows
private theorem box27686_23_gram864_right_eq : splitChild? row27686Orientation.signs box27686_23_gram864_run0 0 0 1 10 (48814234817367) true = box27686_23_gram864_right := by decide +kernel

private def box27686_23_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram864_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471))).map Grid.toRows)
private def box27686_23_gram865_run0 : Option (Grid 12) := box27686_23_gram865_run0Rows.map Grid.ofRows
private theorem box27686_23_gram865_run0_eq : (box27686_23_gram864_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471)) = box27686_23_gram865_run0 := by decide +kernel

private theorem box27686_23_gram865_run : box27686_23_gram864_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471) = box27686_23_gram865_run0 :=
  box27686_23_gram865_run0_eq

def box27686_23_gram865 : Tree 12 := .close 7 0x81748490984084a7807387a1a471
private theorem box27686_23_gram865_checked : box27686_23_gram865.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram864_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram865_run (by decide +kernel)

private def box27686_23_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram864_right.bind (run row27686Orientation.signs 17 0x98108094917484939783807387a143818471984084a78173807387a187a3a471a371))).map Grid.toRows)
private def box27686_23_gram866_run0 : Option (Grid 12) := box27686_23_gram866_run0Rows.map Grid.ofRows
private theorem box27686_23_gram866_run0_eq : (box27686_23_gram864_right.bind (run row27686Orientation.signs 17 0x98108094917484939783807387a143818471984084a78173807387a187a3a471a371)) = box27686_23_gram866_run0 := by decide +kernel

private theorem box27686_23_gram866_run : box27686_23_gram864_right.bind (run row27686Orientation.signs 17 0x98108094917484939783807387a143818471984084a78173807387a187a3a471a371) = box27686_23_gram866_run0 :=
  box27686_23_gram866_run0_eq

def box27686_23_gram866 : Tree 12 := .close 17 0x98108094917484939783807387a143818471984084a78173807387a187a3a471a371
private theorem box27686_23_gram866_checked : box27686_23_gram866.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram864_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram866_run (by decide +kernel)

def box27686_23_gram864 : Tree 12 := .split 2 0x84717031 1 10 (48814234817367) box27686_23_gram865 box27686_23_gram866
private theorem box27686_23_gram864_checked : box27686_23_gram864.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram854_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram864_run box27686_23_gram864_left_eq box27686_23_gram864_right_eq box27686_23_gram865_checked box27686_23_gram866_checked

def box27686_23_gram854 : Tree 12 := .split 0 0x0 1 7 (-94359057447180) box27686_23_gram855 box27686_23_gram864
private theorem box27686_23_gram854_checked : box27686_23_gram854.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram853_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram854_run box27686_23_gram854_left_eq box27686_23_gram854_right_eq box27686_23_gram855_checked box27686_23_gram864_checked

private theorem box27686_23_gram867_run : box27686_23_gram853_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram853_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram853_right

private def box27686_23_gram867_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram853_right 0 0 1 7 (-94359057447180) false).map Grid.toRows)
private def box27686_23_gram867_left : Option (Grid 12) := box27686_23_gram867_leftRows.map Grid.ofRows
private theorem box27686_23_gram867_left_eq : splitChild? row27686Orientation.signs box27686_23_gram853_right 0 0 1 7 (-94359057447180) false = box27686_23_gram867_left := by decide +kernel

private def box27686_23_gram867_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram853_right 0 0 1 7 (-94359057447180) true).map Grid.toRows)
private def box27686_23_gram867_right : Option (Grid 12) := box27686_23_gram867_rightRows.map Grid.ofRows
private theorem box27686_23_gram867_right_eq : splitChild? row27686Orientation.signs box27686_23_gram853_right 0 0 1 7 (-94359057447180) true = box27686_23_gram867_right := by decide +kernel

private def box27686_23_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram867_left.bind (run row27686Orientation.signs 1 0x8471))).map Grid.toRows)
private def box27686_23_gram868_run0 : Option (Grid 12) := box27686_23_gram868_run0Rows.map Grid.ofRows
private theorem box27686_23_gram868_run0_eq : (box27686_23_gram867_left.bind (run row27686Orientation.signs 1 0x8471)) = box27686_23_gram868_run0 := by decide +kernel

private theorem box27686_23_gram868_run : box27686_23_gram867_left.bind (run row27686Orientation.signs 1 0x8471) = box27686_23_gram868_run0 :=
  box27686_23_gram868_run0_eq

private def box27686_23_gram868_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram868_run0 0 0 1 10 (48814234817367) false).map Grid.toRows)
private def box27686_23_gram868_left : Option (Grid 12) := box27686_23_gram868_leftRows.map Grid.ofRows
private theorem box27686_23_gram868_left_eq : splitChild? row27686Orientation.signs box27686_23_gram868_run0 0 0 1 10 (48814234817367) false = box27686_23_gram868_left := by decide +kernel

private def box27686_23_gram868_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram868_run0 0 0 1 10 (48814234817367) true).map Grid.toRows)
private def box27686_23_gram868_right : Option (Grid 12) := box27686_23_gram868_rightRows.map Grid.ofRows
private theorem box27686_23_gram868_right_eq : splitChild? row27686Orientation.signs box27686_23_gram868_run0 0 0 1 10 (48814234817367) true = box27686_23_gram868_right := by decide +kernel

private def box27686_23_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram868_left.bind (run row27686Orientation.signs 2 0xa341a471))).map Grid.toRows)
private def box27686_23_gram869_run0 : Option (Grid 12) := box27686_23_gram869_run0Rows.map Grid.ofRows
private theorem box27686_23_gram869_run0_eq : (box27686_23_gram868_left.bind (run row27686Orientation.signs 2 0xa341a471)) = box27686_23_gram869_run0 := by decide +kernel

private theorem box27686_23_gram869_run : box27686_23_gram868_left.bind (run row27686Orientation.signs 2 0xa341a471) = box27686_23_gram869_run0 :=
  box27686_23_gram869_run0_eq

private def box27686_23_gram869_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram869_run0 0 0 3 7 (54350821577073) false).map Grid.toRows)
private def box27686_23_gram869_left : Option (Grid 12) := box27686_23_gram869_leftRows.map Grid.ofRows
private theorem box27686_23_gram869_left_eq : splitChild? row27686Orientation.signs box27686_23_gram869_run0 0 0 3 7 (54350821577073) false = box27686_23_gram869_left := by decide +kernel

private def box27686_23_gram869_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram869_run0 0 0 3 7 (54350821577073) true).map Grid.toRows)
private def box27686_23_gram869_right : Option (Grid 12) := box27686_23_gram869_rightRows.map Grid.ofRows
private theorem box27686_23_gram869_right_eq : splitChild? row27686Orientation.signs box27686_23_gram869_run0 0 0 3 7 (54350821577073) true = box27686_23_gram869_right := by decide +kernel

private theorem box27686_23_gram870_run : box27686_23_gram869_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram869_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram869_left

private def box27686_23_gram870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram869_left 0 0 1 7 (-105745263104633) false).map Grid.toRows)
private def box27686_23_gram870_left : Option (Grid 12) := box27686_23_gram870_leftRows.map Grid.ofRows
private theorem box27686_23_gram870_left_eq : splitChild? row27686Orientation.signs box27686_23_gram869_left 0 0 1 7 (-105745263104633) false = box27686_23_gram870_left := by decide +kernel

private def box27686_23_gram870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram869_left 0 0 1 7 (-105745263104633) true).map Grid.toRows)
private def box27686_23_gram870_right : Option (Grid 12) := box27686_23_gram870_rightRows.map Grid.ofRows
private theorem box27686_23_gram870_right_eq : splitChild? row27686Orientation.signs box27686_23_gram869_left 0 0 1 7 (-105745263104633) true = box27686_23_gram870_right := by decide +kernel

private def box27686_23_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram870_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371))).map Grid.toRows)
private def box27686_23_gram871_run0 : Option (Grid 12) := box27686_23_gram871_run0Rows.map Grid.ofRows
private theorem box27686_23_gram871_run0_eq : (box27686_23_gram870_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371)) = box27686_23_gram871_run0 := by decide +kernel

private theorem box27686_23_gram871_run : box27686_23_gram870_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371) = box27686_23_gram871_run0 :=
  box27686_23_gram871_run0_eq

def box27686_23_gram871 : Tree 12 := .close 9 0x987387a19871974187a391739143a3714371
private theorem box27686_23_gram871_checked : box27686_23_gram871.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram870_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram871_run (by decide +kernel)

private def box27686_23_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram870_right.bind (run row27686Orientation.signs 10 0x849384a19871974184a787a39143a471a3714371))).map Grid.toRows)
private def box27686_23_gram872_run0 : Option (Grid 12) := box27686_23_gram872_run0Rows.map Grid.ofRows
private theorem box27686_23_gram872_run0_eq : (box27686_23_gram870_right.bind (run row27686Orientation.signs 10 0x849384a19871974184a787a39143a471a3714371)) = box27686_23_gram872_run0 := by decide +kernel

private theorem box27686_23_gram872_run : box27686_23_gram870_right.bind (run row27686Orientation.signs 10 0x849384a19871974184a787a39143a471a3714371) = box27686_23_gram872_run0 :=
  box27686_23_gram872_run0_eq

def box27686_23_gram872 : Tree 12 := .close 10 0x849384a19871974184a787a39143a471a3714371
private theorem box27686_23_gram872_checked : box27686_23_gram872.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram870_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram872_run (by decide +kernel)

def box27686_23_gram870 : Tree 12 := .split 0 0x0 1 7 (-105745263104633) box27686_23_gram871 box27686_23_gram872
private theorem box27686_23_gram870_checked : box27686_23_gram870.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram869_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram870_run box27686_23_gram870_left_eq box27686_23_gram870_right_eq box27686_23_gram871_checked box27686_23_gram872_checked

private def box27686_23_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram869_right.bind (run row27686Orientation.signs 3 0xa34191734371))).map Grid.toRows)
private def box27686_23_gram873_run0 : Option (Grid 12) := box27686_23_gram873_run0Rows.map Grid.ofRows
private theorem box27686_23_gram873_run0_eq : (box27686_23_gram869_right.bind (run row27686Orientation.signs 3 0xa34191734371)) = box27686_23_gram873_run0 := by decide +kernel

private theorem box27686_23_gram873_run : box27686_23_gram869_right.bind (run row27686Orientation.signs 3 0xa34191734371) = box27686_23_gram873_run0 :=
  box27686_23_gram873_run0_eq

private def box27686_23_gram873_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram873_run0 0 0 1 7 (-105745263104633) false).map Grid.toRows)
private def box27686_23_gram873_left : Option (Grid 12) := box27686_23_gram873_leftRows.map Grid.ofRows
private theorem box27686_23_gram873_left_eq : splitChild? row27686Orientation.signs box27686_23_gram873_run0 0 0 1 7 (-105745263104633) false = box27686_23_gram873_left := by decide +kernel

private def box27686_23_gram873_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram873_run0 0 0 1 7 (-105745263104633) true).map Grid.toRows)
private def box27686_23_gram873_right : Option (Grid 12) := box27686_23_gram873_rightRows.map Grid.ofRows
private theorem box27686_23_gram873_right_eq : splitChild? row27686Orientation.signs box27686_23_gram873_run0 0 0 1 7 (-105745263104633) true = box27686_23_gram873_right := by decide +kernel

private def box27686_23_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram873_left.bind (run row27686Orientation.signs 18 0x987387a19841843184a09870974084a787a3a083a0738073a471a3714371974187317031))).map Grid.toRows)
private def box27686_23_gram874_run0 : Option (Grid 12) := box27686_23_gram874_run0Rows.map Grid.ofRows
private theorem box27686_23_gram874_run0_eq : (box27686_23_gram873_left.bind (run row27686Orientation.signs 18 0x987387a19841843184a09870974084a787a3a083a0738073a471a3714371974187317031)) = box27686_23_gram874_run0 := by decide +kernel

private theorem box27686_23_gram874_run : box27686_23_gram873_left.bind (run row27686Orientation.signs 18 0x987387a19841843184a09870974084a787a3a083a0738073a471a3714371974187317031) = box27686_23_gram874_run0 :=
  box27686_23_gram874_run0_eq

def box27686_23_gram874 : Tree 12 := .close 18 0x987387a19841843184a09870974084a787a3a083a0738073a471a3714371974187317031
private theorem box27686_23_gram874_checked : box27686_23_gram874.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram873_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram874_run (by decide +kernel)

private def box27686_23_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram873_right.bind (run row27686Orientation.signs 10 0xa9839871a9419741a34187a39143a471a3714371))).map Grid.toRows)
private def box27686_23_gram875_run0 : Option (Grid 12) := box27686_23_gram875_run0Rows.map Grid.ofRows
private theorem box27686_23_gram875_run0_eq : (box27686_23_gram873_right.bind (run row27686Orientation.signs 10 0xa9839871a9419741a34187a39143a471a3714371)) = box27686_23_gram875_run0 := by decide +kernel

private theorem box27686_23_gram875_run : box27686_23_gram873_right.bind (run row27686Orientation.signs 10 0xa9839871a9419741a34187a39143a471a3714371) = box27686_23_gram875_run0 :=
  box27686_23_gram875_run0_eq

def box27686_23_gram875 : Tree 12 := .close 10 0xa9839871a9419741a34187a39143a471a3714371
private theorem box27686_23_gram875_checked : box27686_23_gram875.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram873_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram875_run (by decide +kernel)

def box27686_23_gram873 : Tree 12 := .split 3 0xa34191734371 1 7 (-105745263104633) box27686_23_gram874 box27686_23_gram875
private theorem box27686_23_gram873_checked : box27686_23_gram873.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram869_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram873_run box27686_23_gram873_left_eq box27686_23_gram873_right_eq box27686_23_gram874_checked box27686_23_gram875_checked

def box27686_23_gram869 : Tree 12 := .split 2 0xa341a471 3 7 (54350821577073) box27686_23_gram870 box27686_23_gram873
private theorem box27686_23_gram869_checked : box27686_23_gram869.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram868_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram869_run box27686_23_gram869_left_eq box27686_23_gram869_right_eq box27686_23_gram870_checked box27686_23_gram873_checked

private def box27686_23_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram868_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471))).map Grid.toRows)
private def box27686_23_gram876_run0 : Option (Grid 12) := box27686_23_gram876_run0Rows.map Grid.ofRows
private theorem box27686_23_gram876_run0_eq : (box27686_23_gram868_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471)) = box27686_23_gram876_run0 := by decide +kernel

private theorem box27686_23_gram876_run : box27686_23_gram868_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471) = box27686_23_gram876_run0 :=
  box27686_23_gram876_run0_eq

private def box27686_23_gram876_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram876_run0 0 0 3 7 (54350821577073) false).map Grid.toRows)
private def box27686_23_gram876_left : Option (Grid 12) := box27686_23_gram876_leftRows.map Grid.ofRows
private theorem box27686_23_gram876_left_eq : splitChild? row27686Orientation.signs box27686_23_gram876_run0 0 0 3 7 (54350821577073) false = box27686_23_gram876_left := by decide +kernel

private def box27686_23_gram876_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram876_run0 0 0 3 7 (54350821577073) true).map Grid.toRows)
private def box27686_23_gram876_right : Option (Grid 12) := box27686_23_gram876_rightRows.map Grid.ofRows
private theorem box27686_23_gram876_right_eq : splitChild? row27686Orientation.signs box27686_23_gram876_run0 0 0 3 7 (54350821577073) true = box27686_23_gram876_right := by decide +kernel

private def box27686_23_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram876_left.bind (run row27686Orientation.signs 3 0x87a3a3717031))).map Grid.toRows)
private def box27686_23_gram877_run0 : Option (Grid 12) := box27686_23_gram877_run0Rows.map Grid.ofRows
private theorem box27686_23_gram877_run0_eq : (box27686_23_gram876_left.bind (run row27686Orientation.signs 3 0x87a3a3717031)) = box27686_23_gram877_run0 := by decide +kernel

private theorem box27686_23_gram877_run : box27686_23_gram876_left.bind (run row27686Orientation.signs 3 0x87a3a3717031) = box27686_23_gram877_run0 :=
  box27686_23_gram877_run0_eq

private def box27686_23_gram877_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram877_run0 0 0 1 10 (60200440474820) false).map Grid.toRows)
private def box27686_23_gram877_left : Option (Grid 12) := box27686_23_gram877_leftRows.map Grid.ofRows
private theorem box27686_23_gram877_left_eq : splitChild? row27686Orientation.signs box27686_23_gram877_run0 0 0 1 10 (60200440474820) false = box27686_23_gram877_left := by decide +kernel

private def box27686_23_gram877_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram877_run0 0 0 1 10 (60200440474820) true).map Grid.toRows)
private def box27686_23_gram877_right : Option (Grid 12) := box27686_23_gram877_rightRows.map Grid.ofRows
private theorem box27686_23_gram877_right_eq : splitChild? row27686Orientation.signs box27686_23_gram877_run0 0 0 1 10 (60200440474820) true = box27686_23_gram877_right := by decide +kernel

private def box27686_23_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram877_left.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1))).map Grid.toRows)
private def box27686_23_gram878_run0 : Option (Grid 12) := box27686_23_gram878_run0Rows.map Grid.ofRows
private theorem box27686_23_gram878_run0_eq : (box27686_23_gram877_left.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1)) = box27686_23_gram878_run0 := by decide +kernel

private theorem box27686_23_gram878_run : box27686_23_gram877_left.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1) = box27686_23_gram878_run0 :=
  box27686_23_gram878_run0_eq

def box27686_23_gram878 : Tree 12 := .close 6 0x87418490984084a7807387a1
private theorem box27686_23_gram878_checked : box27686_23_gram878.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram877_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram878_run (by decide +kernel)

private def box27686_23_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram877_right.bind (run row27686Orientation.signs 6 0x87418490983084a7807387a1))).map Grid.toRows)
private def box27686_23_gram879_run0 : Option (Grid 12) := box27686_23_gram879_run0Rows.map Grid.ofRows
private theorem box27686_23_gram879_run0_eq : (box27686_23_gram877_right.bind (run row27686Orientation.signs 6 0x87418490983084a7807387a1)) = box27686_23_gram879_run0 := by decide +kernel

private theorem box27686_23_gram879_run : box27686_23_gram877_right.bind (run row27686Orientation.signs 6 0x87418490983084a7807387a1) = box27686_23_gram879_run0 :=
  box27686_23_gram879_run0_eq

def box27686_23_gram879 : Tree 12 := .close 6 0x87418490983084a7807387a1
private theorem box27686_23_gram879_checked : box27686_23_gram879.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram877_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram879_run (by decide +kernel)

def box27686_23_gram877 : Tree 12 := .split 3 0x87a3a3717031 1 10 (60200440474820) box27686_23_gram878 box27686_23_gram879
private theorem box27686_23_gram877_checked : box27686_23_gram877.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram876_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram877_run box27686_23_gram877_left_eq box27686_23_gram877_right_eq box27686_23_gram878_checked box27686_23_gram879_checked

private def box27686_23_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram876_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_23_gram880_run0 : Option (Grid 12) := box27686_23_gram880_run0Rows.map Grid.ofRows
private theorem box27686_23_gram880_run0_eq : (box27686_23_gram876_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_23_gram880_run0 := by decide +kernel

private theorem box27686_23_gram880_run : box27686_23_gram876_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_23_gram880_run0 :=
  box27686_23_gram880_run0_eq

private def box27686_23_gram880_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram880_run0 0 0 1 10 (60200440474820) false).map Grid.toRows)
private def box27686_23_gram880_left : Option (Grid 12) := box27686_23_gram880_leftRows.map Grid.ofRows
private theorem box27686_23_gram880_left_eq : splitChild? row27686Orientation.signs box27686_23_gram880_run0 0 0 1 10 (60200440474820) false = box27686_23_gram880_left := by decide +kernel

private def box27686_23_gram880_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram880_run0 0 0 1 10 (60200440474820) true).map Grid.toRows)
private def box27686_23_gram880_right : Option (Grid 12) := box27686_23_gram880_rightRows.map Grid.ofRows
private theorem box27686_23_gram880_right_eq : splitChild? row27686Orientation.signs box27686_23_gram880_run0 0 0 1 10 (60200440474820) true = box27686_23_gram880_right := by decide +kernel

private def box27686_23_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram880_left.bind (run row27686Orientation.signs 7 0x874184909830807387a187a3a371))).map Grid.toRows)
private def box27686_23_gram881_run0 : Option (Grid 12) := box27686_23_gram881_run0Rows.map Grid.ofRows
private theorem box27686_23_gram881_run0_eq : (box27686_23_gram880_left.bind (run row27686Orientation.signs 7 0x874184909830807387a187a3a371)) = box27686_23_gram881_run0 := by decide +kernel

private theorem box27686_23_gram881_run : box27686_23_gram880_left.bind (run row27686Orientation.signs 7 0x874184909830807387a187a3a371) = box27686_23_gram881_run0 :=
  box27686_23_gram881_run0_eq

def box27686_23_gram881 : Tree 12 := .close 7 0x874184909830807387a187a3a371
private theorem box27686_23_gram881_checked : box27686_23_gram881.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram880_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram881_run (by decide +kernel)

private def box27686_23_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram880_right.bind (run row27686Orientation.signs 9 0x874184a084909830a073807387a187a3a371))).map Grid.toRows)
private def box27686_23_gram882_run0 : Option (Grid 12) := box27686_23_gram882_run0Rows.map Grid.ofRows
private theorem box27686_23_gram882_run0_eq : (box27686_23_gram880_right.bind (run row27686Orientation.signs 9 0x874184a084909830a073807387a187a3a371)) = box27686_23_gram882_run0 := by decide +kernel

private theorem box27686_23_gram882_run : box27686_23_gram880_right.bind (run row27686Orientation.signs 9 0x874184a084909830a073807387a187a3a371) = box27686_23_gram882_run0 :=
  box27686_23_gram882_run0_eq

def box27686_23_gram882 : Tree 12 := .close 9 0x874184a084909830a073807387a187a3a371
private theorem box27686_23_gram882_checked : box27686_23_gram882.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram880_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram882_run (by decide +kernel)

def box27686_23_gram880 : Tree 12 := .split 1 0x7031 1 10 (60200440474820) box27686_23_gram881 box27686_23_gram882
private theorem box27686_23_gram880_checked : box27686_23_gram880.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram876_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram880_run box27686_23_gram880_left_eq box27686_23_gram880_right_eq box27686_23_gram881_checked box27686_23_gram882_checked

def box27686_23_gram876 : Tree 12 := .split 4 0xa341435154a1a471 3 7 (54350821577073) box27686_23_gram877 box27686_23_gram880
private theorem box27686_23_gram876_checked : box27686_23_gram876.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram868_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram876_run box27686_23_gram876_left_eq box27686_23_gram876_right_eq box27686_23_gram877_checked box27686_23_gram880_checked

def box27686_23_gram868 : Tree 12 := .split 1 0x8471 1 10 (48814234817367) box27686_23_gram869 box27686_23_gram876
private theorem box27686_23_gram868_checked : box27686_23_gram868.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram867_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram868_run box27686_23_gram868_left_eq box27686_23_gram868_right_eq box27686_23_gram869_checked box27686_23_gram876_checked

private def box27686_23_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram867_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_23_gram883_run0 : Option (Grid 12) := box27686_23_gram883_run0Rows.map Grid.ofRows
private theorem box27686_23_gram883_run0_eq : (box27686_23_gram867_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_23_gram883_run0 := by decide +kernel

private theorem box27686_23_gram883_run : box27686_23_gram867_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_23_gram883_run0 :=
  box27686_23_gram883_run0_eq

private def box27686_23_gram883_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram883_run0 0 0 1 10 (48814234817367) false).map Grid.toRows)
private def box27686_23_gram883_left : Option (Grid 12) := box27686_23_gram883_leftRows.map Grid.ofRows
private theorem box27686_23_gram883_left_eq : splitChild? row27686Orientation.signs box27686_23_gram883_run0 0 0 1 10 (48814234817367) false = box27686_23_gram883_left := by decide +kernel

private def box27686_23_gram883_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram883_run0 0 0 1 10 (48814234817367) true).map Grid.toRows)
private def box27686_23_gram883_right : Option (Grid 12) := box27686_23_gram883_rightRows.map Grid.ofRows
private theorem box27686_23_gram883_right_eq : splitChild? row27686Orientation.signs box27686_23_gram883_run0 0 0 1 10 (48814234817367) true = box27686_23_gram883_right := by decide +kernel

private def box27686_23_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram883_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471))).map Grid.toRows)
private def box27686_23_gram884_run0 : Option (Grid 12) := box27686_23_gram884_run0Rows.map Grid.ofRows
private theorem box27686_23_gram884_run0_eq : (box27686_23_gram883_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471)) = box27686_23_gram884_run0 := by decide +kernel

private theorem box27686_23_gram884_run : box27686_23_gram883_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471) = box27686_23_gram884_run0 :=
  box27686_23_gram884_run0_eq

def box27686_23_gram884 : Tree 12 := .close 7 0x81748490984084a7807387a1a471
private theorem box27686_23_gram884_checked : box27686_23_gram884.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram883_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram884_run (by decide +kernel)

private def box27686_23_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram883_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_23_gram885_run0 : Option (Grid 12) := box27686_23_gram885_run0Rows.map Grid.ofRows
private theorem box27686_23_gram885_run0_eq : (box27686_23_gram883_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_23_gram885_run0 := by decide +kernel

private theorem box27686_23_gram885_run : box27686_23_gram883_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_23_gram885_run0 :=
  box27686_23_gram885_run0_eq

private def box27686_23_gram885_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram885_run0 0 0 3 7 (54350821577073) false).map Grid.toRows)
private def box27686_23_gram885_left : Option (Grid 12) := box27686_23_gram885_leftRows.map Grid.ofRows
private theorem box27686_23_gram885_left_eq : splitChild? row27686Orientation.signs box27686_23_gram885_run0 0 0 3 7 (54350821577073) false = box27686_23_gram885_left := by decide +kernel

private def box27686_23_gram885_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram885_run0 0 0 3 7 (54350821577073) true).map Grid.toRows)
private def box27686_23_gram885_right : Option (Grid 12) := box27686_23_gram885_rightRows.map Grid.ofRows
private theorem box27686_23_gram885_right_eq : splitChild? row27686Orientation.signs box27686_23_gram885_run0 0 0 3 7 (54350821577073) true = box27686_23_gram885_right := by decide +kernel

private def box27686_23_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram885_left.bind (run row27686Orientation.signs 8 0x81748490984084a7807387a187a3a371))).map Grid.toRows)
private def box27686_23_gram886_run0 : Option (Grid 12) := box27686_23_gram886_run0Rows.map Grid.ofRows
private theorem box27686_23_gram886_run0_eq : (box27686_23_gram885_left.bind (run row27686Orientation.signs 8 0x81748490984084a7807387a187a3a371)) = box27686_23_gram886_run0 := by decide +kernel

private theorem box27686_23_gram886_run : box27686_23_gram885_left.bind (run row27686Orientation.signs 8 0x81748490984084a7807387a187a3a371) = box27686_23_gram886_run0 :=
  box27686_23_gram886_run0_eq

def box27686_23_gram886 : Tree 12 := .close 8 0x81748490984084a7807387a187a3a371
private theorem box27686_23_gram886_checked : box27686_23_gram886.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram885_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram886_run (by decide +kernel)

private def box27686_23_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram885_right.bind (run row27686Orientation.signs 8 0x81748490983084a7807387a187a3a371))).map Grid.toRows)
private def box27686_23_gram887_run0 : Option (Grid 12) := box27686_23_gram887_run0Rows.map Grid.ofRows
private theorem box27686_23_gram887_run0_eq : (box27686_23_gram885_right.bind (run row27686Orientation.signs 8 0x81748490983084a7807387a187a3a371)) = box27686_23_gram887_run0 := by decide +kernel

private theorem box27686_23_gram887_run : box27686_23_gram885_right.bind (run row27686Orientation.signs 8 0x81748490983084a7807387a187a3a371) = box27686_23_gram887_run0 :=
  box27686_23_gram887_run0_eq

def box27686_23_gram887 : Tree 12 := .close 8 0x81748490983084a7807387a187a3a371
private theorem box27686_23_gram887_checked : box27686_23_gram887.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram885_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram887_run (by decide +kernel)

def box27686_23_gram885 : Tree 12 := .split 1 0xa471 3 7 (54350821577073) box27686_23_gram886 box27686_23_gram887
private theorem box27686_23_gram885_checked : box27686_23_gram885.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram883_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram885_run box27686_23_gram885_left_eq box27686_23_gram885_right_eq box27686_23_gram886_checked box27686_23_gram887_checked

def box27686_23_gram883 : Tree 12 := .split 2 0x84717031 1 10 (48814234817367) box27686_23_gram884 box27686_23_gram885
private theorem box27686_23_gram883_checked : box27686_23_gram883.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram867_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram883_run box27686_23_gram883_left_eq box27686_23_gram883_right_eq box27686_23_gram884_checked box27686_23_gram885_checked

def box27686_23_gram867 : Tree 12 := .split 0 0x0 1 7 (-94359057447180) box27686_23_gram868 box27686_23_gram883
private theorem box27686_23_gram867_checked : box27686_23_gram867.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram853_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram867_run box27686_23_gram867_left_eq box27686_23_gram867_right_eq box27686_23_gram868_checked box27686_23_gram883_checked

def box27686_23_gram853 : Tree 12 := .split 0 0x0 3 7 (42514645235178) box27686_23_gram854 box27686_23_gram867
theorem box27686_23_gram853_checked : box27686_23_gram853.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram852_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram853_run box27686_23_gram853_left_eq box27686_23_gram853_right_eq box27686_23_gram854_checked box27686_23_gram867_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
