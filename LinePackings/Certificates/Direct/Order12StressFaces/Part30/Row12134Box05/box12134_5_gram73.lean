module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box05.Bounds

/-! # Gram checks for row 12134 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_5_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram43_right.bind (run row12134Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12134_5_gram73_run0 : Option (Grid 12) := box12134_5_gram73_run0Rows.map Grid.ofRows
private theorem box12134_5_gram73_run0_eq : (box12134_5_gram43_right.bind (run row12134Orientation.signs 1 0x91a4)) = box12134_5_gram73_run0 := by decide +kernel

private theorem box12134_5_gram73_run : box12134_5_gram43_right.bind (run row12134Orientation.signs 1 0x91a4) = box12134_5_gram73_run0 :=
  box12134_5_gram73_run0_eq

private def box12134_5_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram73_run0 0 0 3 9 (65738790323292) false).map Grid.toRows)
private def box12134_5_gram73_left : Option (Grid 12) := box12134_5_gram73_leftRows.map Grid.ofRows
private theorem box12134_5_gram73_left_eq : splitChild? row12134Orientation.signs box12134_5_gram73_run0 0 0 3 9 (65738790323292) false = box12134_5_gram73_left := by decide +kernel

private def box12134_5_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram73_run0 0 0 3 9 (65738790323292) true).map Grid.toRows)
private def box12134_5_gram73_right : Option (Grid 12) := box12134_5_gram73_rightRows.map Grid.ofRows
private theorem box12134_5_gram73_right_eq : splitChild? row12134Orientation.signs box12134_5_gram73_run0 0 0 3 9 (65738790323292) true = box12134_5_gram73_right := by decide +kernel

private def box12134_5_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram73_left.bind (run row12134Orientation.signs 1 0x5398))).map Grid.toRows)
private def box12134_5_gram74_run0 : Option (Grid 12) := box12134_5_gram74_run0Rows.map Grid.ofRows
private theorem box12134_5_gram74_run0_eq : (box12134_5_gram73_left.bind (run row12134Orientation.signs 1 0x5398)) = box12134_5_gram74_run0 := by decide +kernel

private theorem box12134_5_gram74_run : box12134_5_gram73_left.bind (run row12134Orientation.signs 1 0x5398) = box12134_5_gram74_run0 :=
  box12134_5_gram74_run0_eq

private def box12134_5_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram74_run0 0 0 3 10 (-65738790323292) false).map Grid.toRows)
private def box12134_5_gram74_left : Option (Grid 12) := box12134_5_gram74_leftRows.map Grid.ofRows
private theorem box12134_5_gram74_left_eq : splitChild? row12134Orientation.signs box12134_5_gram74_run0 0 0 3 10 (-65738790323292) false = box12134_5_gram74_left := by decide +kernel

private def box12134_5_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram74_run0 0 0 3 10 (-65738790323292) true).map Grid.toRows)
private def box12134_5_gram74_right : Option (Grid 12) := box12134_5_gram74_rightRows.map Grid.ofRows
private theorem box12134_5_gram74_right_eq : splitChild? row12134Orientation.signs box12134_5_gram74_run0 0 0 3 10 (-65738790323292) true = box12134_5_gram74_right := by decide +kernel

private def box12134_5_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram74_left.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_5_gram75_run0 : Option (Grid 12) := box12134_5_gram75_run0Rows.map Grid.ofRows
private theorem box12134_5_gram75_run0_eq : (box12134_5_gram74_left.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_5_gram75_run0 := by decide +kernel

private theorem box12134_5_gram75_run : box12134_5_gram74_left.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_5_gram75_run0 :=
  box12134_5_gram75_run0_eq

private def box12134_5_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram75_run0 0 0 9 10 (159249262494504) false).map Grid.toRows)
private def box12134_5_gram75_left : Option (Grid 12) := box12134_5_gram75_leftRows.map Grid.ofRows
private theorem box12134_5_gram75_left_eq : splitChild? row12134Orientation.signs box12134_5_gram75_run0 0 0 9 10 (159249262494504) false = box12134_5_gram75_left := by decide +kernel

private def box12134_5_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram75_run0 0 0 9 10 (159249262494504) true).map Grid.toRows)
private def box12134_5_gram75_right : Option (Grid 12) := box12134_5_gram75_rightRows.map Grid.ofRows
private theorem box12134_5_gram75_right_eq : splitChild? row12134Orientation.signs box12134_5_gram75_run0 0 0 9 10 (159249262494504) true = box12134_5_gram75_right := by decide +kernel

private def box12134_5_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram75_left.bind (run row12134Orientation.signs 15 0x43bab39443bab39443bab39443bab39443bab39443bab39497ba43bab4a9))).map Grid.toRows)
private def box12134_5_gram76_run0 : Option (Grid 12) := box12134_5_gram76_run0Rows.map Grid.ofRows
private theorem box12134_5_gram76_run0_eq : (box12134_5_gram75_left.bind (run row12134Orientation.signs 15 0x43bab39443bab39443bab39443bab39443bab39443bab39497ba43bab4a9)) = box12134_5_gram76_run0 := by decide +kernel

private theorem box12134_5_gram76_run : box12134_5_gram75_left.bind (run row12134Orientation.signs 15 0x43bab39443bab39443bab39443bab39443bab39443bab39497ba43bab4a9) = box12134_5_gram76_run0 :=
  box12134_5_gram76_run0_eq

private def box12134_5_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram76_run0 0 0 3 9 (42361172280489) false).map Grid.toRows)
private def box12134_5_gram76_left : Option (Grid 12) := box12134_5_gram76_leftRows.map Grid.ofRows
private theorem box12134_5_gram76_left_eq : splitChild? row12134Orientation.signs box12134_5_gram76_run0 0 0 3 9 (42361172280489) false = box12134_5_gram76_left := by decide +kernel

private def box12134_5_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram76_run0 0 0 3 9 (42361172280489) true).map Grid.toRows)
private def box12134_5_gram76_right : Option (Grid 12) := box12134_5_gram76_rightRows.map Grid.ofRows
private theorem box12134_5_gram76_right_eq : splitChild? row12134Orientation.signs box12134_5_gram76_run0 0 0 3 9 (42361172280489) true = box12134_5_gram76_right := by decide +kernel

private def box12134_5_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram76_left.bind (run row12134Orientation.signs 19 0x807487a3a89384934031431093baa3b943b9b3a7b765b394403143ba43b975a8b39487a3a893))).map Grid.toRows)
private def box12134_5_gram77_run0 : Option (Grid 12) := box12134_5_gram77_run0Rows.map Grid.ofRows
private theorem box12134_5_gram77_run0_eq : (box12134_5_gram76_left.bind (run row12134Orientation.signs 19 0x807487a3a89384934031431093baa3b943b9b3a7b765b394403143ba43b975a8b39487a3a893)) = box12134_5_gram77_run0 := by decide +kernel

private theorem box12134_5_gram77_run : box12134_5_gram76_left.bind (run row12134Orientation.signs 19 0x807487a3a89384934031431093baa3b943b9b3a7b765b394403143ba43b975a8b39487a3a893) = box12134_5_gram77_run0 :=
  box12134_5_gram77_run0_eq

def box12134_5_gram77 : Tree 12 := .close 19 0x807487a3a89384934031431093baa3b943b9b3a7b765b394403143ba43b975a8b39487a3a893
private theorem box12134_5_gram77_checked : box12134_5_gram77.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram76_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram77_run (by decide +kernel)

private def box12134_5_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram76_right.bind (run row12134Orientation.signs 2 0x43bab394))).map Grid.toRows)
private def box12134_5_gram78_run0 : Option (Grid 12) := box12134_5_gram78_run0Rows.map Grid.ofRows
private theorem box12134_5_gram78_run0_eq : (box12134_5_gram76_right.bind (run row12134Orientation.signs 2 0x43bab394)) = box12134_5_gram78_run0 := by decide +kernel

private theorem box12134_5_gram78_run : box12134_5_gram76_right.bind (run row12134Orientation.signs 2 0x43bab394) = box12134_5_gram78_run0 :=
  box12134_5_gram78_run0_eq

private def box12134_5_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram78_run0 0 0 3 10 (-89116408366095) false).map Grid.toRows)
private def box12134_5_gram78_left : Option (Grid 12) := box12134_5_gram78_leftRows.map Grid.ofRows
private theorem box12134_5_gram78_left_eq : splitChild? row12134Orientation.signs box12134_5_gram78_run0 0 0 3 10 (-89116408366095) false = box12134_5_gram78_left := by decide +kernel

private def box12134_5_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram78_run0 0 0 3 10 (-89116408366095) true).map Grid.toRows)
private def box12134_5_gram78_right : Option (Grid 12) := box12134_5_gram78_rightRows.map Grid.ofRows
private theorem box12134_5_gram78_right_eq : splitChild? row12134Orientation.signs box12134_5_gram78_run0 0 0 3 10 (-89116408366095) true = box12134_5_gram78_right := by decide +kernel

private def box12134_5_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram78_left.bind (run row12134Orientation.signs 13 0xa3b9b3a9b39443ba43a993a7a397b39497a3978343ba87a3a893))).map Grid.toRows)
private def box12134_5_gram79_run0 : Option (Grid 12) := box12134_5_gram79_run0Rows.map Grid.ofRows
private theorem box12134_5_gram79_run0_eq : (box12134_5_gram78_left.bind (run row12134Orientation.signs 13 0xa3b9b3a9b39443ba43a993a7a397b39497a3978343ba87a3a893)) = box12134_5_gram79_run0 := by decide +kernel

private theorem box12134_5_gram79_run : box12134_5_gram78_left.bind (run row12134Orientation.signs 13 0xa3b9b3a9b39443ba43a993a7a397b39497a3978343ba87a3a893) = box12134_5_gram79_run0 :=
  box12134_5_gram79_run0_eq

def box12134_5_gram79 : Tree 12 := .close 13 0xa3b9b3a9b39443ba43a993a7a397b39497a3978343ba87a3a893
private theorem box12134_5_gram79_checked : box12134_5_gram79.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram78_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram79_run (by decide +kernel)

private def box12134_5_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram78_right.bind (run row12134Orientation.signs 7 0x304143b943a9b3a7b765b39475a3))).map Grid.toRows)
private def box12134_5_gram80_run0 : Option (Grid 12) := box12134_5_gram80_run0Rows.map Grid.ofRows
private theorem box12134_5_gram80_run0_eq : (box12134_5_gram78_right.bind (run row12134Orientation.signs 7 0x304143b943a9b3a7b765b39475a3)) = box12134_5_gram80_run0 := by decide +kernel

private theorem box12134_5_gram80_run : box12134_5_gram78_right.bind (run row12134Orientation.signs 7 0x304143b943a9b3a7b765b39475a3) = box12134_5_gram80_run0 :=
  box12134_5_gram80_run0_eq

def box12134_5_gram80 : Tree 12 := .close 7 0x304143b943a9b3a7b765b39475a3
private theorem box12134_5_gram80_checked : box12134_5_gram80.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram78_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram80_run (by decide +kernel)

def box12134_5_gram78 : Tree 12 := .split 2 0x43bab394 3 10 (-89116408366095) box12134_5_gram79 box12134_5_gram80
private theorem box12134_5_gram78_checked : box12134_5_gram78.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram76_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram78_run box12134_5_gram78_left_eq box12134_5_gram78_right_eq box12134_5_gram79_checked box12134_5_gram80_checked

def box12134_5_gram76 : Tree 12 := .split 15 0x43bab39443bab39443bab39443bab39443bab39443bab39497ba43bab4a9 3 9 (42361172280489) box12134_5_gram77 box12134_5_gram78
private theorem box12134_5_gram76_checked : box12134_5_gram76.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram75_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram76_run box12134_5_gram76_left_eq box12134_5_gram76_right_eq box12134_5_gram77_checked box12134_5_gram78_checked

private def box12134_5_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram75_right.bind (run row12134Orientation.signs 32 0xa3b9b3a793b5b395b754b59393ba54b9a3b953b9b398b3a7b895b7657591958091745193903197ba5398b76575b451949174978397ba95ba54ba54b9b4a991a4a19487a3a893))).map Grid.toRows)
private def box12134_5_gram81_run0 : Option (Grid 12) := box12134_5_gram81_run0Rows.map Grid.ofRows
private theorem box12134_5_gram81_run0_eq : (box12134_5_gram75_right.bind (run row12134Orientation.signs 32 0xa3b9b3a793b5b395b754b59393ba54b9a3b953b9b398b3a7b895b7657591958091745193903197ba5398b76575b451949174978397ba95ba54ba54b9b4a991a4a19487a3a893)) = box12134_5_gram81_run0 := by decide +kernel

private def box12134_5_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram81_run0.bind (run row12134Orientation.signs 3 0xa3b9b3a793b5))).map Grid.toRows)
private def box12134_5_gram81_run32 : Option (Grid 12) := box12134_5_gram81_run32Rows.map Grid.ofRows
private theorem box12134_5_gram81_run32_eq : (box12134_5_gram81_run0.bind (run row12134Orientation.signs 3 0xa3b9b3a793b5)) = box12134_5_gram81_run32 := by decide +kernel

private theorem box12134_5_gram81_run : box12134_5_gram75_right.bind (run row12134Orientation.signs 35 0xa3b9b3a793b5b395b754b59393ba54b9a3b953b9b398b3a7b895b7657591958091745193903197ba5398b76575b451949174978397ba95ba54ba54b9b4a991a4a19487a3a893) = box12134_5_gram81_run32 :=
  run_from_eq row12134Orientation.signs 32 3 0xa3b9b3a793b5b395b754b59393ba54b9a3b953b9b398b3a7b895b7657591958091745193903197ba5398b76575b451949174978397ba95ba54ba54b9b4a991a4a19487a3a893 box12134_5_gram81_run0_eq (box12134_5_gram81_run32_eq)

def box12134_5_gram81 : Tree 12 := .close 35 0xa3b9b3a793b5b395b754b59393ba54b9a3b953b9b398b3a7b895b7657591958091745193903197ba5398b76575b451949174978397ba95ba54ba54b9b4a991a4a19487a3a893
private theorem box12134_5_gram81_checked : box12134_5_gram81.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram75_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram81_run (by decide +kernel)

def box12134_5_gram75 : Tree 12 := .split 1 0xb3a7 9 10 (159249262494504) box12134_5_gram76 box12134_5_gram81
private theorem box12134_5_gram75_checked : box12134_5_gram75.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram74_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram75_run box12134_5_gram75_left_eq box12134_5_gram75_right_eq box12134_5_gram76_checked box12134_5_gram81_checked

private def box12134_5_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram74_right.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_5_gram82_run0 : Option (Grid 12) := box12134_5_gram82_run0Rows.map Grid.ofRows
private theorem box12134_5_gram82_run0_eq : (box12134_5_gram74_right.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_5_gram82_run0 := by decide +kernel

private theorem box12134_5_gram82_run : box12134_5_gram74_right.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_5_gram82_run0 :=
  box12134_5_gram82_run0_eq

private def box12134_5_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram82_run0 0 0 9 10 (150692465100907) false).map Grid.toRows)
private def box12134_5_gram82_left : Option (Grid 12) := box12134_5_gram82_leftRows.map Grid.ofRows
private theorem box12134_5_gram82_left_eq : splitChild? row12134Orientation.signs box12134_5_gram82_run0 0 0 9 10 (150692465100907) false = box12134_5_gram82_left := by decide +kernel

private def box12134_5_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram82_run0 0 0 9 10 (150692465100907) true).map Grid.toRows)
private def box12134_5_gram82_right : Option (Grid 12) := box12134_5_gram82_rightRows.map Grid.ofRows
private theorem box12134_5_gram82_right_eq : splitChild? row12134Orientation.signs box12134_5_gram82_run0 0 0 9 10 (150692465100907) true = box12134_5_gram82_right := by decide +kernel

private def box12134_5_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram82_left.bind (run row12134Orientation.signs 14 0xa3b9b3a7a394b7a3431093baa3b9b3a9b394403143104031b4a943a9))).map Grid.toRows)
private def box12134_5_gram83_run0 : Option (Grid 12) := box12134_5_gram83_run0Rows.map Grid.ofRows
private theorem box12134_5_gram83_run0_eq : (box12134_5_gram82_left.bind (run row12134Orientation.signs 14 0xa3b9b3a7a394b7a3431093baa3b9b3a9b394403143104031b4a943a9)) = box12134_5_gram83_run0 := by decide +kernel

private theorem box12134_5_gram83_run : box12134_5_gram82_left.bind (run row12134Orientation.signs 14 0xa3b9b3a7a394b7a3431093baa3b9b3a9b394403143104031b4a943a9) = box12134_5_gram83_run0 :=
  box12134_5_gram83_run0_eq

def box12134_5_gram83 : Tree 12 := .close 14 0xa3b9b3a7a394b7a3431093baa3b9b3a9b394403143104031b4a943a9
private theorem box12134_5_gram83_checked : box12134_5_gram83.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram82_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram83_run (by decide +kernel)

private def box12134_5_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram82_right.bind (run row12134Orientation.signs 12 0xb3a993a8b398b3a7b895b76575a3a98395a853a8a398a893))).map Grid.toRows)
private def box12134_5_gram84_run0 : Option (Grid 12) := box12134_5_gram84_run0Rows.map Grid.ofRows
private theorem box12134_5_gram84_run0_eq : (box12134_5_gram82_right.bind (run row12134Orientation.signs 12 0xb3a993a8b398b3a7b895b76575a3a98395a853a8a398a893)) = box12134_5_gram84_run0 := by decide +kernel

private theorem box12134_5_gram84_run : box12134_5_gram82_right.bind (run row12134Orientation.signs 12 0xb3a993a8b398b3a7b895b76575a3a98395a853a8a398a893) = box12134_5_gram84_run0 :=
  box12134_5_gram84_run0_eq

def box12134_5_gram84 : Tree 12 := .close 12 0xb3a993a8b398b3a7b895b76575a3a98395a853a8a398a893
private theorem box12134_5_gram84_checked : box12134_5_gram84.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram82_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram84_run (by decide +kernel)

def box12134_5_gram82 : Tree 12 := .split 1 0xb3a7 9 10 (150692465100907) box12134_5_gram83 box12134_5_gram84
private theorem box12134_5_gram82_checked : box12134_5_gram82.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram74_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram82_run box12134_5_gram82_left_eq box12134_5_gram82_right_eq box12134_5_gram83_checked box12134_5_gram84_checked

def box12134_5_gram74 : Tree 12 := .split 1 0x5398 3 10 (-65738790323292) box12134_5_gram75 box12134_5_gram82
private theorem box12134_5_gram74_checked : box12134_5_gram74.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram73_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram74_run box12134_5_gram74_left_eq box12134_5_gram74_right_eq box12134_5_gram75_checked box12134_5_gram82_checked

private theorem box12134_5_gram85_run : box12134_5_gram73_right.bind (run row12134Orientation.signs 0 0x0) = box12134_5_gram73_right :=
  run_from_zero row12134Orientation.signs 0 box12134_5_gram73_right

private def box12134_5_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram73_right 0 0 3 10 (-65738790323292) false).map Grid.toRows)
private def box12134_5_gram85_left : Option (Grid 12) := box12134_5_gram85_leftRows.map Grid.ofRows
private theorem box12134_5_gram85_left_eq : splitChild? row12134Orientation.signs box12134_5_gram73_right 0 0 3 10 (-65738790323292) false = box12134_5_gram85_left := by decide +kernel

private def box12134_5_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram73_right 0 0 3 10 (-65738790323292) true).map Grid.toRows)
private def box12134_5_gram85_right : Option (Grid 12) := box12134_5_gram85_rightRows.map Grid.ofRows
private theorem box12134_5_gram85_right_eq : splitChild? row12134Orientation.signs box12134_5_gram73_right 0 0 3 10 (-65738790323292) true = box12134_5_gram85_right := by decide +kernel

private theorem box12134_5_gram86_run : box12134_5_gram85_left.bind (run row12134Orientation.signs 0 0x0) = box12134_5_gram85_left :=
  run_from_zero row12134Orientation.signs 0 box12134_5_gram85_left

private def box12134_5_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram85_left 0 0 9 10 (159249262494504) false).map Grid.toRows)
private def box12134_5_gram86_left : Option (Grid 12) := box12134_5_gram86_leftRows.map Grid.ofRows
private theorem box12134_5_gram86_left_eq : splitChild? row12134Orientation.signs box12134_5_gram85_left 0 0 9 10 (159249262494504) false = box12134_5_gram86_left := by decide +kernel

private def box12134_5_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram85_left 0 0 9 10 (159249262494504) true).map Grid.toRows)
private def box12134_5_gram86_right : Option (Grid 12) := box12134_5_gram86_rightRows.map Grid.ofRows
private theorem box12134_5_gram86_right_eq : splitChild? row12134Orientation.signs box12134_5_gram85_left 0 0 9 10 (159249262494504) true = box12134_5_gram86_right := by decide +kernel

private def box12134_5_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram86_left.bind (run row12134Orientation.signs 2 0x97bab4a9))).map Grid.toRows)
private def box12134_5_gram87_run0 : Option (Grid 12) := box12134_5_gram87_run0Rows.map Grid.ofRows
private theorem box12134_5_gram87_run0_eq : (box12134_5_gram86_left.bind (run row12134Orientation.signs 2 0x97bab4a9)) = box12134_5_gram87_run0 := by decide +kernel

private theorem box12134_5_gram87_run : box12134_5_gram86_left.bind (run row12134Orientation.signs 2 0x97bab4a9) = box12134_5_gram87_run0 :=
  box12134_5_gram87_run0_eq

private def box12134_5_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram87_run0 0 0 3 9 (89116408366095) false).map Grid.toRows)
private def box12134_5_gram87_left : Option (Grid 12) := box12134_5_gram87_leftRows.map Grid.ofRows
private theorem box12134_5_gram87_left_eq : splitChild? row12134Orientation.signs box12134_5_gram87_run0 0 0 3 9 (89116408366095) false = box12134_5_gram87_left := by decide +kernel

private def box12134_5_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram87_run0 0 0 3 9 (89116408366095) true).map Grid.toRows)
private def box12134_5_gram87_right : Option (Grid 12) := box12134_5_gram87_rightRows.map Grid.ofRows
private theorem box12134_5_gram87_right_eq : splitChild? row12134Orientation.signs box12134_5_gram87_run0 0 0 3 9 (89116408366095) true = box12134_5_gram87_right := by decide +kernel

private theorem box12134_5_gram88_run : box12134_5_gram87_left.bind (run row12134Orientation.signs 0 0x0) = box12134_5_gram87_left :=
  run_from_zero row12134Orientation.signs 0 box12134_5_gram87_left

private def box12134_5_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram87_left 0 0 3 10 (-89116408366095) false).map Grid.toRows)
private def box12134_5_gram88_left : Option (Grid 12) := box12134_5_gram88_leftRows.map Grid.ofRows
private theorem box12134_5_gram88_left_eq : splitChild? row12134Orientation.signs box12134_5_gram87_left 0 0 3 10 (-89116408366095) false = box12134_5_gram88_left := by decide +kernel

private def box12134_5_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram87_left 0 0 3 10 (-89116408366095) true).map Grid.toRows)
private def box12134_5_gram88_right : Option (Grid 12) := box12134_5_gram88_rightRows.map Grid.ofRows
private theorem box12134_5_gram88_right_eq : splitChild? row12134Orientation.signs box12134_5_gram87_left 0 0 3 10 (-89116408366095) true = box12134_5_gram88_right := by decide +kernel

private def box12134_5_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram88_left.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_5_gram89_run0 : Option (Grid 12) := box12134_5_gram89_run0Rows.map Grid.ofRows
private theorem box12134_5_gram89_run0_eq : (box12134_5_gram88_left.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_5_gram89_run0 := by decide +kernel

private theorem box12134_5_gram89_run : box12134_5_gram88_left.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_5_gram89_run0 :=
  box12134_5_gram89_run0_eq

private def box12134_5_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram89_run0 0 0 9 10 (135871644451701) false).map Grid.toRows)
private def box12134_5_gram89_left : Option (Grid 12) := box12134_5_gram89_leftRows.map Grid.ofRows
private theorem box12134_5_gram89_left_eq : splitChild? row12134Orientation.signs box12134_5_gram89_run0 0 0 9 10 (135871644451701) false = box12134_5_gram89_left := by decide +kernel

private def box12134_5_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram89_run0 0 0 9 10 (135871644451701) true).map Grid.toRows)
private def box12134_5_gram89_right : Option (Grid 12) := box12134_5_gram89_rightRows.map Grid.ofRows
private theorem box12134_5_gram89_right_eq : splitChild? row12134Orientation.signs box12134_5_gram89_run0 0 0 9 10 (135871644451701) true = box12134_5_gram89_right := by decide +kernel

private def box12134_5_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram89_left.bind (run row12134Orientation.signs 4 0x304143b9b4a943a9))).map Grid.toRows)
private def box12134_5_gram90_run0 : Option (Grid 12) := box12134_5_gram90_run0Rows.map Grid.ofRows
private theorem box12134_5_gram90_run0_eq : (box12134_5_gram89_left.bind (run row12134Orientation.signs 4 0x304143b9b4a943a9)) = box12134_5_gram90_run0 := by decide +kernel

private theorem box12134_5_gram90_run : box12134_5_gram89_left.bind (run row12134Orientation.signs 4 0x304143b9b4a943a9) = box12134_5_gram90_run0 :=
  box12134_5_gram90_run0_eq

def box12134_5_gram90 : Tree 12 := .close 4 0x304143b9b4a943a9
private theorem box12134_5_gram90_checked : box12134_5_gram90.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram89_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram90_run (by decide +kernel)

private def box12134_5_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram89_right.bind (run row12134Orientation.signs 9 0x7194917497a397839183817391a487a3a893))).map Grid.toRows)
private def box12134_5_gram91_run0 : Option (Grid 12) := box12134_5_gram91_run0Rows.map Grid.ofRows
private theorem box12134_5_gram91_run0_eq : (box12134_5_gram89_right.bind (run row12134Orientation.signs 9 0x7194917497a397839183817391a487a3a893)) = box12134_5_gram91_run0 := by decide +kernel

private theorem box12134_5_gram91_run : box12134_5_gram89_right.bind (run row12134Orientation.signs 9 0x7194917497a397839183817391a487a3a893) = box12134_5_gram91_run0 :=
  box12134_5_gram91_run0_eq

def box12134_5_gram91 : Tree 12 := .close 9 0x7194917497a397839183817391a487a3a893
private theorem box12134_5_gram91_checked : box12134_5_gram91.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram89_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram91_run (by decide +kernel)

def box12134_5_gram89 : Tree 12 := .split 1 0xb3a7 9 10 (135871644451701) box12134_5_gram90 box12134_5_gram91
private theorem box12134_5_gram89_checked : box12134_5_gram89.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram88_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram89_run box12134_5_gram89_left_eq box12134_5_gram89_right_eq box12134_5_gram90_checked box12134_5_gram91_checked

private def box12134_5_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram88_right.bind (run row12134Orientation.signs 8 0xa3b9b3a9b3944310403143ba43a9b3a7))).map Grid.toRows)
private def box12134_5_gram92_run0 : Option (Grid 12) := box12134_5_gram92_run0Rows.map Grid.ofRows
private theorem box12134_5_gram92_run0_eq : (box12134_5_gram88_right.bind (run row12134Orientation.signs 8 0xa3b9b3a9b3944310403143ba43a9b3a7)) = box12134_5_gram92_run0 := by decide +kernel

private theorem box12134_5_gram92_run : box12134_5_gram88_right.bind (run row12134Orientation.signs 8 0xa3b9b3a9b3944310403143ba43a9b3a7) = box12134_5_gram92_run0 :=
  box12134_5_gram92_run0_eq

def box12134_5_gram92 : Tree 12 := .close 8 0xa3b9b3a9b3944310403143ba43a9b3a7
private theorem box12134_5_gram92_checked : box12134_5_gram92.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram88_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram92_run (by decide +kernel)

def box12134_5_gram88 : Tree 12 := .split 0 0x0 3 10 (-89116408366095) box12134_5_gram89 box12134_5_gram92
private theorem box12134_5_gram88_checked : box12134_5_gram88.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram87_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram88_run box12134_5_gram88_left_eq box12134_5_gram88_right_eq box12134_5_gram89_checked box12134_5_gram92_checked

private def box12134_5_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram87_right.bind (run row12134Orientation.signs 2 0x81939031))).map Grid.toRows)
private def box12134_5_gram93_run0 : Option (Grid 12) := box12134_5_gram93_run0Rows.map Grid.ofRows
private theorem box12134_5_gram93_run0_eq : (box12134_5_gram87_right.bind (run row12134Orientation.signs 2 0x81939031)) = box12134_5_gram93_run0 := by decide +kernel

private theorem box12134_5_gram93_run : box12134_5_gram87_right.bind (run row12134Orientation.signs 2 0x81939031) = box12134_5_gram93_run0 :=
  box12134_5_gram93_run0_eq

private def box12134_5_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram93_run0 0 0 3 10 (-89116408366095) false).map Grid.toRows)
private def box12134_5_gram93_left : Option (Grid 12) := box12134_5_gram93_leftRows.map Grid.ofRows
private theorem box12134_5_gram93_left_eq : splitChild? row12134Orientation.signs box12134_5_gram93_run0 0 0 3 10 (-89116408366095) false = box12134_5_gram93_left := by decide +kernel

private def box12134_5_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram93_run0 0 0 3 10 (-89116408366095) true).map Grid.toRows)
private def box12134_5_gram93_right : Option (Grid 12) := box12134_5_gram93_rightRows.map Grid.ofRows
private theorem box12134_5_gram93_right_eq : splitChild? row12134Orientation.signs box12134_5_gram93_run0 0 0 3 10 (-89116408366095) true = box12134_5_gram93_right := by decide +kernel

private def box12134_5_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram93_left.bind (run row12134Orientation.signs 15 0x9310917490a3a03191a4a183a073a871a194978391837083817387a3a893))).map Grid.toRows)
private def box12134_5_gram94_run0 : Option (Grid 12) := box12134_5_gram94_run0Rows.map Grid.ofRows
private theorem box12134_5_gram94_run0_eq : (box12134_5_gram93_left.bind (run row12134Orientation.signs 15 0x9310917490a3a03191a4a183a073a871a194978391837083817387a3a893)) = box12134_5_gram94_run0 := by decide +kernel

private theorem box12134_5_gram94_run : box12134_5_gram93_left.bind (run row12134Orientation.signs 15 0x9310917490a3a03191a4a183a073a871a194978391837083817387a3a893) = box12134_5_gram94_run0 :=
  box12134_5_gram94_run0_eq

def box12134_5_gram94 : Tree 12 := .close 15 0x9310917490a3a03191a4a183a073a871a194978391837083817387a3a893
private theorem box12134_5_gram94_checked : box12134_5_gram94.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram93_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram94_run (by decide +kernel)

private def box12134_5_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram93_right.bind (run row12134Orientation.signs 32 0x987397a187a1a9819781a8718741973181a0a890a180a81091a490a4a094817487a390a380a384938193a07384714031a8908490a130431091a490a4a094708490a38493a07340318490a130431070848493a0934031431090a4a093a07340314310a194918370838173403143ba43a9b3a787a3a893))).map Grid.toRows)
private def box12134_5_gram95_run0 : Option (Grid 12) := box12134_5_gram95_run0Rows.map Grid.ofRows
private theorem box12134_5_gram95_run0_eq : (box12134_5_gram93_right.bind (run row12134Orientation.signs 32 0x987397a187a1a9819781a8718741973181a0a890a180a81091a490a4a094817487a390a380a384938193a07384714031a8908490a130431091a490a4a094708490a38493a07340318490a130431070848493a0934031431090a4a093a07340314310a194918370838173403143ba43a9b3a787a3a893)) = box12134_5_gram95_run0 := by decide +kernel

private def box12134_5_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram95_run0.bind (run row12134Orientation.signs 27 0x987397a187a1a9819781a8718741973181a0a890a180a81091a490a4a094817487a390a380a384938193a07384714031a8908490a130))).map Grid.toRows)
private def box12134_5_gram95_run32 : Option (Grid 12) := box12134_5_gram95_run32Rows.map Grid.ofRows
private theorem box12134_5_gram95_run32_eq : (box12134_5_gram95_run0.bind (run row12134Orientation.signs 27 0x987397a187a1a9819781a8718741973181a0a890a180a81091a490a4a094817487a390a380a384938193a07384714031a8908490a130)) = box12134_5_gram95_run32 := by decide +kernel

private theorem box12134_5_gram95_run : box12134_5_gram93_right.bind (run row12134Orientation.signs 59 0x987397a187a1a9819781a8718741973181a0a890a180a81091a490a4a094817487a390a380a384938193a07384714031a8908490a130431091a490a4a094708490a38493a07340318490a130431070848493a0934031431090a4a093a07340314310a194918370838173403143ba43a9b3a787a3a893) = box12134_5_gram95_run32 :=
  run_from_eq row12134Orientation.signs 32 27 0x987397a187a1a9819781a8718741973181a0a890a180a81091a490a4a094817487a390a380a384938193a07384714031a8908490a130431091a490a4a094708490a38493a07340318490a130431070848493a0934031431090a4a093a07340314310a194918370838173403143ba43a9b3a787a3a893 box12134_5_gram95_run0_eq (box12134_5_gram95_run32_eq)

def box12134_5_gram95 : Tree 12 := .close 59 0x987397a187a1a9819781a8718741973181a0a890a180a81091a490a4a094817487a390a380a384938193a07384714031a8908490a130431091a490a4a094708490a38493a07340318490a130431070848493a0934031431090a4a093a07340314310a194918370838173403143ba43a9b3a787a3a893
private theorem box12134_5_gram95_checked : box12134_5_gram95.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram93_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram95_run (by decide +kernel)

def box12134_5_gram93 : Tree 12 := .split 2 0x81939031 3 10 (-89116408366095) box12134_5_gram94 box12134_5_gram95
private theorem box12134_5_gram93_checked : box12134_5_gram93.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram87_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram93_run box12134_5_gram93_left_eq box12134_5_gram93_right_eq box12134_5_gram94_checked box12134_5_gram95_checked

def box12134_5_gram87 : Tree 12 := .split 2 0x97bab4a9 3 9 (89116408366095) box12134_5_gram88 box12134_5_gram93
private theorem box12134_5_gram87_checked : box12134_5_gram87.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram86_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram87_run box12134_5_gram87_left_eq box12134_5_gram87_right_eq box12134_5_gram88_checked box12134_5_gram93_checked

private def box12134_5_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram86_right.bind (run row12134Orientation.signs 32 0xa1949174918381739781a18097baa098b76590a4a894817487a3a093a07384719031403143ba75a8b4a870a84398a8949174a0938173a0739781708184719031b3a7917487a3819397838173a895917487a3978397ba95ba84baa8b9b4a991a4a19487a3a893))).map Grid.toRows)
private def box12134_5_gram96_run0 : Option (Grid 12) := box12134_5_gram96_run0Rows.map Grid.ofRows
private theorem box12134_5_gram96_run0_eq : (box12134_5_gram86_right.bind (run row12134Orientation.signs 32 0xa1949174918381739781a18097baa098b76590a4a894817487a3a093a07384719031403143ba75a8b4a870a84398a8949174a0938173a0739781708184719031b3a7917487a3819397838173a895917487a3978397ba95ba84baa8b9b4a991a4a19487a3a893)) = box12134_5_gram96_run0 := by decide +kernel

private def box12134_5_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram96_run0.bind (run row12134Orientation.signs 19 0xa1949174918381739781a18097baa098b76590a4a894817487a3a093a07384719031403143ba))).map Grid.toRows)
private def box12134_5_gram96_run32 : Option (Grid 12) := box12134_5_gram96_run32Rows.map Grid.ofRows
private theorem box12134_5_gram96_run32_eq : (box12134_5_gram96_run0.bind (run row12134Orientation.signs 19 0xa1949174918381739781a18097baa098b76590a4a894817487a3a093a07384719031403143ba)) = box12134_5_gram96_run32 := by decide +kernel

private theorem box12134_5_gram96_run : box12134_5_gram86_right.bind (run row12134Orientation.signs 51 0xa1949174918381739781a18097baa098b76590a4a894817487a3a093a07384719031403143ba75a8b4a870a84398a8949174a0938173a0739781708184719031b3a7917487a3819397838173a895917487a3978397ba95ba84baa8b9b4a991a4a19487a3a893) = box12134_5_gram96_run32 :=
  run_from_eq row12134Orientation.signs 32 19 0xa1949174918381739781a18097baa098b76590a4a894817487a3a093a07384719031403143ba75a8b4a870a84398a8949174a0938173a0739781708184719031b3a7917487a3819397838173a895917487a3978397ba95ba84baa8b9b4a991a4a19487a3a893 box12134_5_gram96_run0_eq (box12134_5_gram96_run32_eq)

def box12134_5_gram96 : Tree 12 := .close 51 0xa1949174918381739781a18097baa098b76590a4a894817487a3a093a07384719031403143ba75a8b4a870a84398a8949174a0938173a0739781708184719031b3a7917487a3819397838173a895917487a3978397ba95ba84baa8b9b4a991a4a19487a3a893
private theorem box12134_5_gram96_checked : box12134_5_gram96.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram86_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram96_run (by decide +kernel)

def box12134_5_gram86 : Tree 12 := .split 0 0x0 9 10 (159249262494504) box12134_5_gram87 box12134_5_gram96
private theorem box12134_5_gram86_checked : box12134_5_gram86.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram85_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram86_run box12134_5_gram86_left_eq box12134_5_gram86_right_eq box12134_5_gram87_checked box12134_5_gram96_checked

private theorem box12134_5_gram97_run : box12134_5_gram85_right.bind (run row12134Orientation.signs 0 0x0) = box12134_5_gram85_right :=
  run_from_zero row12134Orientation.signs 0 box12134_5_gram85_right

private def box12134_5_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram85_right 0 0 9 10 (159249262494504) false).map Grid.toRows)
private def box12134_5_gram97_left : Option (Grid 12) := box12134_5_gram97_leftRows.map Grid.ofRows
private theorem box12134_5_gram97_left_eq : splitChild? row12134Orientation.signs box12134_5_gram85_right 0 0 9 10 (159249262494504) false = box12134_5_gram97_left := by decide +kernel

private def box12134_5_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram85_right 0 0 9 10 (159249262494504) true).map Grid.toRows)
private def box12134_5_gram97_right : Option (Grid 12) := box12134_5_gram97_rightRows.map Grid.ofRows
private theorem box12134_5_gram97_right_eq : splitChild? row12134Orientation.signs box12134_5_gram85_right 0 0 9 10 (159249262494504) true = box12134_5_gram97_right := by decide +kernel

private def box12134_5_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram97_left.bind (run row12134Orientation.signs 15 0xa3944031431053a85398a8934031431040314310403143104031b4a943a9))).map Grid.toRows)
private def box12134_5_gram98_run0 : Option (Grid 12) := box12134_5_gram98_run0Rows.map Grid.ofRows
private theorem box12134_5_gram98_run0_eq : (box12134_5_gram97_left.bind (run row12134Orientation.signs 15 0xa3944031431053a85398a8934031431040314310403143104031b4a943a9)) = box12134_5_gram98_run0 := by decide +kernel

private theorem box12134_5_gram98_run : box12134_5_gram97_left.bind (run row12134Orientation.signs 15 0xa3944031431053a85398a8934031431040314310403143104031b4a943a9) = box12134_5_gram98_run0 :=
  box12134_5_gram98_run0_eq

private def box12134_5_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram98_run0 0 0 3 9 (89116408366095) false).map Grid.toRows)
private def box12134_5_gram98_left : Option (Grid 12) := box12134_5_gram98_leftRows.map Grid.ofRows
private theorem box12134_5_gram98_left_eq : splitChild? row12134Orientation.signs box12134_5_gram98_run0 0 0 3 9 (89116408366095) false = box12134_5_gram98_left := by decide +kernel

private def box12134_5_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram98_run0 0 0 3 9 (89116408366095) true).map Grid.toRows)
private def box12134_5_gram98_right : Option (Grid 12) := box12134_5_gram98_rightRows.map Grid.ofRows
private theorem box12134_5_gram98_right_eq : splitChild? row12134Orientation.signs box12134_5_gram98_run0 0 0 3 9 (89116408366095) true = box12134_5_gram98_right := by decide +kernel

private def box12134_5_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram98_left.bind (run row12134Orientation.signs 4 0xa3b9b3a9b3a7b394))).map Grid.toRows)
private def box12134_5_gram99_run0 : Option (Grid 12) := box12134_5_gram99_run0Rows.map Grid.ofRows
private theorem box12134_5_gram99_run0_eq : (box12134_5_gram98_left.bind (run row12134Orientation.signs 4 0xa3b9b3a9b3a7b394)) = box12134_5_gram99_run0 := by decide +kernel

private theorem box12134_5_gram99_run : box12134_5_gram98_left.bind (run row12134Orientation.signs 4 0xa3b9b3a9b3a7b394) = box12134_5_gram99_run0 :=
  box12134_5_gram99_run0_eq

def box12134_5_gram99 : Tree 12 := .close 4 0xa3b9b3a9b3a7b394
private theorem box12134_5_gram99_checked : box12134_5_gram99.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram98_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram99_run (by decide +kernel)

private def box12134_5_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram98_right.bind (run row12134Orientation.signs 15 0x807487a3a8938493403193ba43baa3b9b3a9b3a7b765b394a39475a34310))).map Grid.toRows)
private def box12134_5_gram100_run0 : Option (Grid 12) := box12134_5_gram100_run0Rows.map Grid.ofRows
private theorem box12134_5_gram100_run0_eq : (box12134_5_gram98_right.bind (run row12134Orientation.signs 15 0x807487a3a8938493403193ba43baa3b9b3a9b3a7b765b394a39475a34310)) = box12134_5_gram100_run0 := by decide +kernel

private theorem box12134_5_gram100_run : box12134_5_gram98_right.bind (run row12134Orientation.signs 15 0x807487a3a8938493403193ba43baa3b9b3a9b3a7b765b394a39475a34310) = box12134_5_gram100_run0 :=
  box12134_5_gram100_run0_eq

def box12134_5_gram100 : Tree 12 := .close 15 0x807487a3a8938493403193ba43baa3b9b3a9b3a7b765b394a39475a34310
private theorem box12134_5_gram100_checked : box12134_5_gram100.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram98_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram100_run (by decide +kernel)

def box12134_5_gram98 : Tree 12 := .split 15 0xa3944031431053a85398a8934031431040314310403143104031b4a943a9 3 9 (89116408366095) box12134_5_gram99 box12134_5_gram100
private theorem box12134_5_gram98_checked : box12134_5_gram98.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram97_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram98_run box12134_5_gram98_left_eq box12134_5_gram98_right_eq box12134_5_gram99_checked box12134_5_gram100_checked

private def box12134_5_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram97_right.bind (run row12134Orientation.signs 12 0x9174903197bab765917475a3539897a597ba95ba91a4a194))).map Grid.toRows)
private def box12134_5_gram101_run0 : Option (Grid 12) := box12134_5_gram101_run0Rows.map Grid.ofRows
private theorem box12134_5_gram101_run0_eq : (box12134_5_gram97_right.bind (run row12134Orientation.signs 12 0x9174903197bab765917475a3539897a597ba95ba91a4a194)) = box12134_5_gram101_run0 := by decide +kernel

private theorem box12134_5_gram101_run : box12134_5_gram97_right.bind (run row12134Orientation.signs 12 0x9174903197bab765917475a3539897a597ba95ba91a4a194) = box12134_5_gram101_run0 :=
  box12134_5_gram101_run0_eq

private def box12134_5_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram101_run0 0 0 3 9 (89116408366095) false).map Grid.toRows)
private def box12134_5_gram101_left : Option (Grid 12) := box12134_5_gram101_leftRows.map Grid.ofRows
private theorem box12134_5_gram101_left_eq : splitChild? row12134Orientation.signs box12134_5_gram101_run0 0 0 3 9 (89116408366095) false = box12134_5_gram101_left := by decide +kernel

private def box12134_5_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram101_run0 0 0 3 9 (89116408366095) true).map Grid.toRows)
private def box12134_5_gram101_right : Option (Grid 12) := box12134_5_gram101_rightRows.map Grid.ofRows
private theorem box12134_5_gram101_right_eq : splitChild? row12134Orientation.signs box12134_5_gram101_run0 0 0 3 9 (89116408366095) true = box12134_5_gram101_right := by decide +kernel

private def box12134_5_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram101_left.bind (run row12134Orientation.signs 18 0xa3b9b3a7b395b76575a3a983a3b9b3a9b398b3a7b895a983958053a8a3985398a8939031))).map Grid.toRows)
private def box12134_5_gram102_run0 : Option (Grid 12) := box12134_5_gram102_run0Rows.map Grid.ofRows
private theorem box12134_5_gram102_run0_eq : (box12134_5_gram101_left.bind (run row12134Orientation.signs 18 0xa3b9b3a7b395b76575a3a983a3b9b3a9b398b3a7b895a983958053a8a3985398a8939031)) = box12134_5_gram102_run0 := by decide +kernel

private theorem box12134_5_gram102_run : box12134_5_gram101_left.bind (run row12134Orientation.signs 18 0xa3b9b3a7b395b76575a3a983a3b9b3a9b398b3a7b895a983958053a8a3985398a8939031) = box12134_5_gram102_run0 :=
  box12134_5_gram102_run0_eq

def box12134_5_gram102 : Tree 12 := .close 18 0xa3b9b3a7b395b76575a3a983a3b9b3a9b398b3a7b895a983958053a8a3985398a8939031
private theorem box12134_5_gram102_checked : box12134_5_gram102.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram101_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram102_run (by decide +kernel)

private def box12134_5_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram101_right.bind (run row12134Orientation.signs 32 0x4391403143109174819343914031431097a59174439140319580431097bab765917475a3439190314031431097ba539897a5b765917475a3439140319580431097ba539897a5b7659031403195804310917475a343919031403197ba539897a5b765917475a34391958097ba539897a5b76590319580917475a3903197ba539897a5b765917475a39580b398539897a5b895a09390319580))).map Grid.toRows)
private def box12134_5_gram103_run0 : Option (Grid 12) := box12134_5_gram103_run0Rows.map Grid.ofRows
private theorem box12134_5_gram103_run0_eq : (box12134_5_gram101_right.bind (run row12134Orientation.signs 32 0x4391403143109174819343914031431097a59174439140319580431097bab765917475a3439190314031431097ba539897a5b765917475a3439140319580431097ba539897a5b7659031403195804310917475a343919031403197ba539897a5b765917475a34391958097ba539897a5b76590319580917475a3903197ba539897a5b765917475a39580b398539897a5b895a09390319580)) = box12134_5_gram103_run0 := by decide +kernel

private def box12134_5_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram103_run0.bind (run row12134Orientation.signs 32 0x4391403143109174819343914031431097a59174439140319580431097bab765917475a3439190314031431097ba539897a5b765917475a3439140319580431097ba539897a5b7659031403195804310917475a343919031))).map Grid.toRows)
private def box12134_5_gram103_run32 : Option (Grid 12) := box12134_5_gram103_run32Rows.map Grid.ofRows
private theorem box12134_5_gram103_run32_eq : (box12134_5_gram103_run0.bind (run row12134Orientation.signs 32 0x4391403143109174819343914031431097a59174439140319580431097bab765917475a3439190314031431097ba539897a5b765917475a3439140319580431097ba539897a5b7659031403195804310917475a343919031)) = box12134_5_gram103_run32 := by decide +kernel

private def box12134_5_gram103_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram103_run32.bind (run row12134Orientation.signs 12 0x4391403143109174819343914031431097a5917443914031))).map Grid.toRows)
private def box12134_5_gram103_run64 : Option (Grid 12) := box12134_5_gram103_run64Rows.map Grid.ofRows
private theorem box12134_5_gram103_run64_eq : (box12134_5_gram103_run32.bind (run row12134Orientation.signs 12 0x4391403143109174819343914031431097a5917443914031)) = box12134_5_gram103_run64 := by decide +kernel

private theorem box12134_5_gram103_run : box12134_5_gram101_right.bind (run row12134Orientation.signs 76 0x4391403143109174819343914031431097a59174439140319580431097bab765917475a3439190314031431097ba539897a5b765917475a3439140319580431097ba539897a5b7659031403195804310917475a343919031403197ba539897a5b765917475a34391958097ba539897a5b76590319580917475a3903197ba539897a5b765917475a39580b398539897a5b895a09390319580) = box12134_5_gram103_run64 :=
  run_from_eq row12134Orientation.signs 32 44 0x4391403143109174819343914031431097a59174439140319580431097bab765917475a3439190314031431097ba539897a5b765917475a3439140319580431097ba539897a5b7659031403195804310917475a343919031403197ba539897a5b765917475a34391958097ba539897a5b76590319580917475a3903197ba539897a5b765917475a39580b398539897a5b895a09390319580 box12134_5_gram103_run0_eq (run_from_eq row12134Orientation.signs 32 12 0x4391403143109174819343914031431097a59174439140319580431097bab765917475a3439190314031431097ba539897a5b765917475a3439140319580431097ba539897a5b7659031403195804310917475a343919031 box12134_5_gram103_run32_eq (box12134_5_gram103_run64_eq))

private def box12134_5_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram103_run64 0 0 3 10 (-42361172280489) false).map Grid.toRows)
private def box12134_5_gram103_left : Option (Grid 12) := box12134_5_gram103_leftRows.map Grid.ofRows
private theorem box12134_5_gram103_left_eq : splitChild? row12134Orientation.signs box12134_5_gram103_run64 0 0 3 10 (-42361172280489) false = box12134_5_gram103_left := by decide +kernel

private def box12134_5_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram103_run64 0 0 3 10 (-42361172280489) true).map Grid.toRows)
private def box12134_5_gram103_right : Option (Grid 12) := box12134_5_gram103_rightRows.map Grid.ofRows
private theorem box12134_5_gram103_right_eq : splitChild? row12134Orientation.signs box12134_5_gram103_run64 0 0 3 10 (-42361172280489) true = box12134_5_gram103_right := by decide +kernel

private def box12134_5_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram103_left.bind (run row12134Orientation.signs 17 0xa1949174a9b3978391838173a18093bab3a7b395b76587a375a3a893a983a0737081))).map Grid.toRows)
private def box12134_5_gram104_run0 : Option (Grid 12) := box12134_5_gram104_run0Rows.map Grid.ofRows
private theorem box12134_5_gram104_run0_eq : (box12134_5_gram103_left.bind (run row12134Orientation.signs 17 0xa1949174a9b3978391838173a18093bab3a7b395b76587a375a3a893a983a0737081)) = box12134_5_gram104_run0 := by decide +kernel

private theorem box12134_5_gram104_run : box12134_5_gram103_left.bind (run row12134Orientation.signs 17 0xa1949174a9b3978391838173a18093bab3a7b395b76587a375a3a893a983a0737081) = box12134_5_gram104_run0 :=
  box12134_5_gram104_run0_eq

def box12134_5_gram104 : Tree 12 := .close 17 0xa1949174a9b3978391838173a18093bab3a7b395b76587a375a3a893a983a0737081
private theorem box12134_5_gram104_checked : box12134_5_gram104.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram103_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram104_run (by decide +kernel)

private def box12134_5_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram103_right.bind (run row12134Orientation.signs 13 0x93baa3b9b3a9b3a7a394b7a34310b3a943a9b3a7a98340314310))).map Grid.toRows)
private def box12134_5_gram105_run0 : Option (Grid 12) := box12134_5_gram105_run0Rows.map Grid.ofRows
private theorem box12134_5_gram105_run0_eq : (box12134_5_gram103_right.bind (run row12134Orientation.signs 13 0x93baa3b9b3a9b3a7a394b7a34310b3a943a9b3a7a98340314310)) = box12134_5_gram105_run0 := by decide +kernel

private theorem box12134_5_gram105_run : box12134_5_gram103_right.bind (run row12134Orientation.signs 13 0x93baa3b9b3a9b3a7a394b7a34310b3a943a9b3a7a98340314310) = box12134_5_gram105_run0 :=
  box12134_5_gram105_run0_eq

def box12134_5_gram105 : Tree 12 := .close 13 0x93baa3b9b3a9b3a7a394b7a34310b3a943a9b3a7a98340314310
private theorem box12134_5_gram105_checked : box12134_5_gram105.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram103_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram105_run (by decide +kernel)

def box12134_5_gram103 : Tree 12 := .split 76 0x4391403143109174819343914031431097a59174439140319580431097bab765917475a3439190314031431097ba539897a5b765917475a3439140319580431097ba539897a5b7659031403195804310917475a343919031403197ba539897a5b765917475a34391958097ba539897a5b76590319580917475a3903197ba539897a5b765917475a39580b398539897a5b895a09390319580 3 10 (-42361172280489) box12134_5_gram104 box12134_5_gram105
private theorem box12134_5_gram103_checked : box12134_5_gram103.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram101_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram103_run box12134_5_gram103_left_eq box12134_5_gram103_right_eq box12134_5_gram104_checked box12134_5_gram105_checked

def box12134_5_gram101 : Tree 12 := .split 12 0x9174903197bab765917475a3539897a597ba95ba91a4a194 3 9 (89116408366095) box12134_5_gram102 box12134_5_gram103
private theorem box12134_5_gram101_checked : box12134_5_gram101.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram97_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram101_run box12134_5_gram101_left_eq box12134_5_gram101_right_eq box12134_5_gram102_checked box12134_5_gram103_checked

def box12134_5_gram97 : Tree 12 := .split 0 0x0 9 10 (159249262494504) box12134_5_gram98 box12134_5_gram101
private theorem box12134_5_gram97_checked : box12134_5_gram97.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram85_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram97_run box12134_5_gram97_left_eq box12134_5_gram97_right_eq box12134_5_gram98_checked box12134_5_gram101_checked

def box12134_5_gram85 : Tree 12 := .split 0 0x0 3 10 (-65738790323292) box12134_5_gram86 box12134_5_gram97
private theorem box12134_5_gram85_checked : box12134_5_gram85.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram73_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram85_run box12134_5_gram85_left_eq box12134_5_gram85_right_eq box12134_5_gram86_checked box12134_5_gram97_checked

def box12134_5_gram73 : Tree 12 := .split 1 0x91a4 3 9 (65738790323292) box12134_5_gram74 box12134_5_gram85
theorem box12134_5_gram73_checked : box12134_5_gram73.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram43_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram73_run box12134_5_gram73_left_eq box12134_5_gram73_right_eq box12134_5_gram74_checked box12134_5_gram85_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
