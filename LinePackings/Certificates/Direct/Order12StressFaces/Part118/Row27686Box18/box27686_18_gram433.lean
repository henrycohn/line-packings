module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_18_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram432_left.bind (run row27686Orientation.signs 1 0x5073))).map Grid.toRows)
private def box27686_18_gram433_run0 : Option (Grid 12) := box27686_18_gram433_run0Rows.map Grid.ofRows
private theorem box27686_18_gram433_run0_eq : (box27686_18_gram432_left.bind (run row27686Orientation.signs 1 0x5073)) = box27686_18_gram433_run0 := by decide +kernel

private theorem box27686_18_gram433_run : box27686_18_gram432_left.bind (run row27686Orientation.signs 1 0x5073) = box27686_18_gram433_run0 :=
  box27686_18_gram433_run0_eq

private def box27686_18_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram433_run0 0 0 1 10 (149803737569230) false).map Grid.toRows)
private def box27686_18_gram433_left : Option (Grid 12) := box27686_18_gram433_leftRows.map Grid.ofRows
private theorem box27686_18_gram433_left_eq : splitChild? row27686Orientation.signs box27686_18_gram433_run0 0 0 1 10 (149803737569230) false = box27686_18_gram433_left := by decide +kernel

private def box27686_18_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram433_run0 0 0 1 10 (149803737569230) true).map Grid.toRows)
private def box27686_18_gram433_right : Option (Grid 12) := box27686_18_gram433_rightRows.map Grid.ofRows
private theorem box27686_18_gram433_right_eq : splitChild? row27686Orientation.signs box27686_18_gram433_run0 0 0 1 10 (149803737569230) true = box27686_18_gram433_right := by decide +kernel

private def box27686_18_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram433_left.bind (run row27686Orientation.signs 8 0x98a3a94087a3a341a04187a1a471a051))).map Grid.toRows)
private def box27686_18_gram434_run0 : Option (Grid 12) := box27686_18_gram434_run0Rows.map Grid.ofRows
private theorem box27686_18_gram434_run0_eq : (box27686_18_gram433_left.bind (run row27686Orientation.signs 8 0x98a3a94087a3a341a04187a1a471a051)) = box27686_18_gram434_run0 := by decide +kernel

private theorem box27686_18_gram434_run : box27686_18_gram433_left.bind (run row27686Orientation.signs 8 0x98a3a94087a3a341a04187a1a471a051) = box27686_18_gram434_run0 :=
  box27686_18_gram434_run0_eq

private def box27686_18_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram434_run0 0 0 1 7 (-103808708221116) false).map Grid.toRows)
private def box27686_18_gram434_left : Option (Grid 12) := box27686_18_gram434_leftRows.map Grid.ofRows
private theorem box27686_18_gram434_left_eq : splitChild? row27686Orientation.signs box27686_18_gram434_run0 0 0 1 7 (-103808708221116) false = box27686_18_gram434_left := by decide +kernel

private def box27686_18_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram434_run0 0 0 1 7 (-103808708221116) true).map Grid.toRows)
private def box27686_18_gram434_right : Option (Grid 12) := box27686_18_gram434_rightRows.map Grid.ofRows
private theorem box27686_18_gram434_right_eq : splitChild? row27686Orientation.signs box27686_18_gram434_run0 0 0 1 7 (-103808708221116) true = box27686_18_gram434_right := by decide +kernel

private def box27686_18_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram434_left.bind (run row27686Orientation.signs 17 0xa0515031a9409840974084715371403184a784938073507375a1a471437197417031))).map Grid.toRows)
private def box27686_18_gram435_run0 : Option (Grid 12) := box27686_18_gram435_run0Rows.map Grid.ofRows
private theorem box27686_18_gram435_run0_eq : (box27686_18_gram434_left.bind (run row27686Orientation.signs 17 0xa0515031a9409840974084715371403184a784938073507375a1a471437197417031)) = box27686_18_gram435_run0 := by decide +kernel

private theorem box27686_18_gram435_run : box27686_18_gram434_left.bind (run row27686Orientation.signs 17 0xa0515031a9409840974084715371403184a784938073507375a1a471437197417031) = box27686_18_gram435_run0 :=
  box27686_18_gram435_run0_eq

private def box27686_18_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram435_run0 0 0 3 7 (-1107501924706) false).map Grid.toRows)
private def box27686_18_gram435_left : Option (Grid 12) := box27686_18_gram435_leftRows.map Grid.ofRows
private theorem box27686_18_gram435_left_eq : splitChild? row27686Orientation.signs box27686_18_gram435_run0 0 0 3 7 (-1107501924706) false = box27686_18_gram435_left := by decide +kernel

private def box27686_18_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram435_run0 0 0 3 7 (-1107501924706) true).map Grid.toRows)
private def box27686_18_gram435_right : Option (Grid 12) := box27686_18_gram435_rightRows.map Grid.ofRows
private theorem box27686_18_gram435_right_eq : splitChild? row27686Orientation.signs box27686_18_gram435_run0 0 0 3 7 (-1107501924706) true = box27686_18_gram435_right := by decide +kernel

private def box27686_18_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram435_left.bind (run row27686Orientation.signs 25 0x52b6b2a3b573b3a9b398b79497a3a983b7839873a2735273a3413270a940974087a390a38793a983a073a371537143717031))).map Grid.toRows)
private def box27686_18_gram436_run0 : Option (Grid 12) := box27686_18_gram436_run0Rows.map Grid.ofRows
private theorem box27686_18_gram436_run0_eq : (box27686_18_gram435_left.bind (run row27686Orientation.signs 25 0x52b6b2a3b573b3a9b398b79497a3a983b7839873a2735273a3413270a940974087a390a38793a983a073a371537143717031)) = box27686_18_gram436_run0 := by decide +kernel

private theorem box27686_18_gram436_run : box27686_18_gram435_left.bind (run row27686Orientation.signs 25 0x52b6b2a3b573b3a9b398b79497a3a983b7839873a2735273a3413270a940974087a390a38793a983a073a371537143717031) = box27686_18_gram436_run0 :=
  box27686_18_gram436_run0_eq

def box27686_18_gram436 : Tree 12 := .close 25 0x52b6b2a3b573b3a9b398b79497a3a983b7839873a2735273a3413270a940974087a390a38793a983a073a371537143717031
private theorem box27686_18_gram436_checked : box27686_18_gram436.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram435_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram436_run (by decide +kernel)

private def box27686_18_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram435_right.bind (run row27686Orientation.signs 23 0x52b6b2a3b573b3a9b398b79497a3a983b7839873a2735273a3413270a94087a38793a0739073a371537143717031))).map Grid.toRows)
private def box27686_18_gram437_run0 : Option (Grid 12) := box27686_18_gram437_run0Rows.map Grid.ofRows
private theorem box27686_18_gram437_run0_eq : (box27686_18_gram435_right.bind (run row27686Orientation.signs 23 0x52b6b2a3b573b3a9b398b79497a3a983b7839873a2735273a3413270a94087a38793a0739073a371537143717031)) = box27686_18_gram437_run0 := by decide +kernel

private theorem box27686_18_gram437_run : box27686_18_gram435_right.bind (run row27686Orientation.signs 23 0x52b6b2a3b573b3a9b398b79497a3a983b7839873a2735273a3413270a94087a38793a0739073a371537143717031) = box27686_18_gram437_run0 :=
  box27686_18_gram437_run0_eq

def box27686_18_gram437 : Tree 12 := .close 23 0x52b6b2a3b573b3a9b398b79497a3a983b7839873a2735273a3413270a94087a38793a0739073a371537143717031
private theorem box27686_18_gram437_checked : box27686_18_gram437.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram435_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram437_run (by decide +kernel)

def box27686_18_gram435 : Tree 12 := .split 17 0xa0515031a9409840974084715371403184a784938073507375a1a471437197417031 3 7 (-1107501924706) box27686_18_gram436 box27686_18_gram437
private theorem box27686_18_gram435_checked : box27686_18_gram435.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram434_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram435_run box27686_18_gram435_left_eq box27686_18_gram435_right_eq box27686_18_gram436_checked box27686_18_gram437_checked

private def box27686_18_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram434_right.bind (run row27686Orientation.signs 23 0x60525031984084935273807384715371a34140313270984084a798a387a38493807387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_18_gram438_run0 : Option (Grid 12) := box27686_18_gram438_run0Rows.map Grid.ofRows
private theorem box27686_18_gram438_run0_eq : (box27686_18_gram434_right.bind (run row27686Orientation.signs 23 0x60525031984084935273807384715371a34140313270984084a798a387a38493807387a175a1a471a37143717031)) = box27686_18_gram438_run0 := by decide +kernel

private theorem box27686_18_gram438_run : box27686_18_gram434_right.bind (run row27686Orientation.signs 23 0x60525031984084935273807384715371a34140313270984084a798a387a38493807387a175a1a471a37143717031) = box27686_18_gram438_run0 :=
  box27686_18_gram438_run0_eq

private def box27686_18_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram438_run0 0 0 3 7 (-1107501924706) false).map Grid.toRows)
private def box27686_18_gram438_left : Option (Grid 12) := box27686_18_gram438_leftRows.map Grid.ofRows
private theorem box27686_18_gram438_left_eq : splitChild? row27686Orientation.signs box27686_18_gram438_run0 0 0 3 7 (-1107501924706) false = box27686_18_gram438_left := by decide +kernel

private def box27686_18_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram438_run0 0 0 3 7 (-1107501924706) true).map Grid.toRows)
private def box27686_18_gram438_right : Option (Grid 12) := box27686_18_gram438_rightRows.map Grid.ofRows
private theorem box27686_18_gram438_right_eq : splitChild? row27686Orientation.signs box27686_18_gram438_run0 0 0 3 7 (-1107501924706) true = box27686_18_gram438_right := by decide +kernel

private def box27686_18_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram438_left.bind (run row27686Orientation.signs 32 0x7693967376926372976276919681637186b996b861a59671a621862161a59873827391738173a62192a09740914061a592a390a38793a2732173a6537653635240313270a9409740632097a387a3a9835273a073a3715371437170313270))).map Grid.toRows)
private def box27686_18_gram439_run0 : Option (Grid 12) := box27686_18_gram439_run0Rows.map Grid.ofRows
private theorem box27686_18_gram439_run0_eq : (box27686_18_gram438_left.bind (run row27686Orientation.signs 32 0x7693967376926372976276919681637186b996b861a59671a621862161a59873827391738173a62192a09740914061a592a390a38793a2732173a6537653635240313270a9409740632097a387a3a9835273a073a3715371437170313270)) = box27686_18_gram439_run0 := by decide +kernel

private def box27686_18_gram439_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram439_run0.bind (run row27686Orientation.signs 15 0x7693967376926372976276919681637186b996b861a59671a621862161a5))).map Grid.toRows)
private def box27686_18_gram439_run32 : Option (Grid 12) := box27686_18_gram439_run32Rows.map Grid.ofRows
private theorem box27686_18_gram439_run32_eq : (box27686_18_gram439_run0.bind (run row27686Orientation.signs 15 0x7693967376926372976276919681637186b996b861a59671a621862161a5)) = box27686_18_gram439_run32 := by decide +kernel

private theorem box27686_18_gram439_run : box27686_18_gram438_left.bind (run row27686Orientation.signs 47 0x7693967376926372976276919681637186b996b861a59671a621862161a59873827391738173a62192a09740914061a592a390a38793a2732173a6537653635240313270a9409740632097a387a3a9835273a073a3715371437170313270) = box27686_18_gram439_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x7693967376926372976276919681637186b996b861a59671a621862161a59873827391738173a62192a09740914061a592a390a38793a2732173a6537653635240313270a9409740632097a387a3a9835273a073a3715371437170313270 box27686_18_gram439_run0_eq (box27686_18_gram439_run32_eq)

def box27686_18_gram439 : Tree 12 := .close 47 0x7693967376926372976276919681637186b996b861a59671a621862161a59873827391738173a62192a09740914061a592a390a38793a2732173a6537653635240313270a9409740632097a387a3a9835273a073a3715371437170313270
private theorem box27686_18_gram439_checked : box27686_18_gram439.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram438_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram439_run (by decide +kernel)

private def box27686_18_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram438_right.bind (run row27686Orientation.signs 32 0x862186b996b898b696a561a595738173956296715371a621862196b861a587939873827352739173817376929671a621862192a0a9409740914061a597a387a375a392a390a38793a9839873a273827381732173a65376536352a0518741a34140313270a9409740632097a387a38493527350739143a3715371437170313270))).map Grid.toRows)
private def box27686_18_gram440_run0 : Option (Grid 12) := box27686_18_gram440_run0Rows.map Grid.ofRows
private theorem box27686_18_gram440_run0_eq : (box27686_18_gram438_right.bind (run row27686Orientation.signs 32 0x862186b996b898b696a561a595738173956296715371a621862196b861a587939873827352739173817376929671a621862192a0a9409740914061a597a387a375a392a390a38793a9839873a273827381732173a65376536352a0518741a34140313270a9409740632097a387a38493527350739143a3715371437170313270)) = box27686_18_gram440_run0 := by decide +kernel

private def box27686_18_gram440_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram440_run0.bind (run row27686Orientation.signs 32 0x862186b996b898b696a561a595738173956296715371a621862196b861a587939873827352739173817376929671a621862192a0a9409740914061a597a387a3))).map Grid.toRows)
private def box27686_18_gram440_run32 : Option (Grid 12) := box27686_18_gram440_run32Rows.map Grid.ofRows
private theorem box27686_18_gram440_run32_eq : (box27686_18_gram440_run0.bind (run row27686Orientation.signs 32 0x862186b996b898b696a561a595738173956296715371a621862196b861a587939873827352739173817376929671a621862192a0a9409740914061a597a387a3)) = box27686_18_gram440_run32 := by decide +kernel

private theorem box27686_18_gram440_run : box27686_18_gram438_right.bind (run row27686Orientation.signs 64 0x862186b996b898b696a561a595738173956296715371a621862196b861a587939873827352739173817376929671a621862192a0a9409740914061a597a387a375a392a390a38793a9839873a273827381732173a65376536352a0518741a34140313270a9409740632097a387a38493527350739143a3715371437170313270) = box27686_18_gram440_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x862186b996b898b696a561a595738173956296715371a621862196b861a587939873827352739173817376929671a621862192a0a9409740914061a597a387a375a392a390a38793a9839873a273827381732173a65376536352a0518741a34140313270a9409740632097a387a38493527350739143a3715371437170313270 box27686_18_gram440_run0_eq (box27686_18_gram440_run32_eq)

def box27686_18_gram440 : Tree 12 := .close 64 0x862186b996b898b696a561a595738173956296715371a621862196b861a587939873827352739173817376929671a621862192a0a9409740914061a597a387a375a392a390a38793a9839873a273827381732173a65376536352a0518741a34140313270a9409740632097a387a38493527350739143a3715371437170313270
private theorem box27686_18_gram440_checked : box27686_18_gram440.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram438_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram440_run (by decide +kernel)

def box27686_18_gram438 : Tree 12 := .split 23 0x60525031984084935273807384715371a34140313270984084a798a387a38493807387a175a1a471a37143717031 3 7 (-1107501924706) box27686_18_gram439 box27686_18_gram440
private theorem box27686_18_gram438_checked : box27686_18_gram438.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram434_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram438_run box27686_18_gram438_left_eq box27686_18_gram438_right_eq box27686_18_gram439_checked box27686_18_gram440_checked

def box27686_18_gram434 : Tree 12 := .split 8 0x98a3a94087a3a341a04187a1a471a051 1 7 (-103808708221116) box27686_18_gram435 box27686_18_gram438
private theorem box27686_18_gram434_checked : box27686_18_gram434.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram433_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram434_run box27686_18_gram434_left_eq box27686_18_gram434_right_eq box27686_18_gram435_checked box27686_18_gram438_checked

private def box27686_18_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram433_right.bind (run row27686Orientation.signs 11 0x98a387a3a341a94084a787a387a1a471a051a341a041))).map Grid.toRows)
private def box27686_18_gram441_run0 : Option (Grid 12) := box27686_18_gram441_run0Rows.map Grid.ofRows
private theorem box27686_18_gram441_run0_eq : (box27686_18_gram433_right.bind (run row27686Orientation.signs 11 0x98a387a3a341a94084a787a387a1a471a051a341a041)) = box27686_18_gram441_run0 := by decide +kernel

private theorem box27686_18_gram441_run : box27686_18_gram433_right.bind (run row27686Orientation.signs 11 0x98a387a3a341a94084a787a387a1a471a051a341a041) = box27686_18_gram441_run0 :=
  box27686_18_gram441_run0_eq

private def box27686_18_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram441_run0 0 0 1 7 (-103808708221116) false).map Grid.toRows)
private def box27686_18_gram441_left : Option (Grid 12) := box27686_18_gram441_leftRows.map Grid.ofRows
private theorem box27686_18_gram441_left_eq : splitChild? row27686Orientation.signs box27686_18_gram441_run0 0 0 1 7 (-103808708221116) false = box27686_18_gram441_left := by decide +kernel

private def box27686_18_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram441_run0 0 0 1 7 (-103808708221116) true).map Grid.toRows)
private def box27686_18_gram441_right : Option (Grid 12) := box27686_18_gram441_rightRows.map Grid.ofRows
private theorem box27686_18_gram441_right_eq : splitChild? row27686Orientation.signs box27686_18_gram441_run0 0 0 1 7 (-103808708221116) true = box27686_18_gram441_right := by decide +kernel

private def box27686_18_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram441_left.bind (run row27686Orientation.signs 14 0x879397404031984087a38493807375a1a4718471a371437197417031))).map Grid.toRows)
private def box27686_18_gram442_run0 : Option (Grid 12) := box27686_18_gram442_run0Rows.map Grid.ofRows
private theorem box27686_18_gram442_run0_eq : (box27686_18_gram441_left.bind (run row27686Orientation.signs 14 0x879397404031984087a38493807375a1a4718471a371437197417031)) = box27686_18_gram442_run0 := by decide +kernel

private theorem box27686_18_gram442_run : box27686_18_gram441_left.bind (run row27686Orientation.signs 14 0x879397404031984087a38493807375a1a4718471a371437197417031) = box27686_18_gram442_run0 :=
  box27686_18_gram442_run0_eq

private def box27686_18_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram442_run0 0 0 3 7 (-1107501924706) false).map Grid.toRows)
private def box27686_18_gram442_left : Option (Grid 12) := box27686_18_gram442_leftRows.map Grid.ofRows
private theorem box27686_18_gram442_left_eq : splitChild? row27686Orientation.signs box27686_18_gram442_run0 0 0 3 7 (-1107501924706) false = box27686_18_gram442_left := by decide +kernel

private def box27686_18_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram442_run0 0 0 3 7 (-1107501924706) true).map Grid.toRows)
private def box27686_18_gram442_right : Option (Grid 12) := box27686_18_gram442_rightRows.map Grid.ofRows
private theorem box27686_18_gram442_right_eq : splitChild? row27686Orientation.signs box27686_18_gram442_run0 0 0 3 7 (-1107501924706) true = box27686_18_gram442_right := by decide +kernel

private def box27686_18_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram442_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba32b732b398b375b265b7839873b5739740b398b79487a38793b78397839873a27352735371a341403132709740b39887a375a3879398739073a371537143717031))).map Grid.toRows)
private def box27686_18_gram443_run0 : Option (Grid 12) := box27686_18_gram443_run0Rows.map Grid.ofRows
private theorem box27686_18_gram443_run0_eq : (box27686_18_gram442_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba32b732b398b375b265b7839873b5739740b398b79487a38793b78397839873a27352735371a341403132709740b39887a375a3879398739073a371537143717031)) = box27686_18_gram443_run0 := by decide +kernel

private def box27686_18_gram443_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram443_run0.bind (run row27686Orientation.signs 4 0x52b6b2a3b573ba32))).map Grid.toRows)
private def box27686_18_gram443_run32 : Option (Grid 12) := box27686_18_gram443_run32Rows.map Grid.ofRows
private theorem box27686_18_gram443_run32_eq : (box27686_18_gram443_run0.bind (run row27686Orientation.signs 4 0x52b6b2a3b573ba32)) = box27686_18_gram443_run32 := by decide +kernel

private theorem box27686_18_gram443_run : box27686_18_gram442_left.bind (run row27686Orientation.signs 36 0x52b6b2a3b573ba32b732b398b375b265b7839873b5739740b398b79487a38793b78397839873a27352735371a341403132709740b39887a375a3879398739073a371537143717031) = box27686_18_gram443_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x52b6b2a3b573ba32b732b398b375b265b7839873b5739740b398b79487a38793b78397839873a27352735371a341403132709740b39887a375a3879398739073a371537143717031 box27686_18_gram443_run0_eq (box27686_18_gram443_run32_eq)

def box27686_18_gram443 : Tree 12 := .close 36 0x52b6b2a3b573ba32b732b398b375b265b7839873b5739740b398b79487a38793b78397839873a27352735371a341403132709740b39887a375a3879398739073a371537143717031
private theorem box27686_18_gram443_checked : box27686_18_gram443.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram442_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram443_run (by decide +kernel)

private def box27686_18_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram442_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba81b781b7a8b398b1988793b1939873ba329740b398b26587a39873b573a27352739173a341403132709740b398b79487a375a3b783978398739073537143717031))).map Grid.toRows)
private def box27686_18_gram444_run0 : Option (Grid 12) := box27686_18_gram444_run0Rows.map Grid.ofRows
private theorem box27686_18_gram444_run0_eq : (box27686_18_gram442_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba81b781b7a8b398b1988793b1939873ba329740b398b26587a39873b573a27352739173a341403132709740b398b79487a375a3b783978398739073537143717031)) = box27686_18_gram444_run0 := by decide +kernel

private def box27686_18_gram444_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram444_run0.bind (run row27686Orientation.signs 4 0x52b6b2a3b573ba81))).map Grid.toRows)
private def box27686_18_gram444_run32 : Option (Grid 12) := box27686_18_gram444_run32Rows.map Grid.ofRows
private theorem box27686_18_gram444_run32_eq : (box27686_18_gram444_run0.bind (run row27686Orientation.signs 4 0x52b6b2a3b573ba81)) = box27686_18_gram444_run32 := by decide +kernel

private theorem box27686_18_gram444_run : box27686_18_gram442_right.bind (run row27686Orientation.signs 36 0x52b6b2a3b573ba81b781b7a8b398b1988793b1939873ba329740b398b26587a39873b573a27352739173a341403132709740b398b79487a375a3b783978398739073537143717031) = box27686_18_gram444_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x52b6b2a3b573ba81b781b7a8b398b1988793b1939873ba329740b398b26587a39873b573a27352739173a341403132709740b398b79487a375a3b783978398739073537143717031 box27686_18_gram444_run0_eq (box27686_18_gram444_run32_eq)

def box27686_18_gram444 : Tree 12 := .close 36 0x52b6b2a3b573ba81b781b7a8b398b1988793b1939873ba329740b398b26587a39873b573a27352739173a341403132709740b398b79487a375a3b783978398739073537143717031
private theorem box27686_18_gram444_checked : box27686_18_gram444.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram442_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram444_run (by decide +kernel)

def box27686_18_gram442 : Tree 12 := .split 14 0x879397404031984087a38493807375a1a4718471a371437197417031 3 7 (-1107501924706) box27686_18_gram443 box27686_18_gram444
private theorem box27686_18_gram442_checked : box27686_18_gram442.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram441_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram442_run box27686_18_gram442_left_eq box27686_18_gram442_right_eq box27686_18_gram443_checked box27686_18_gram444_checked

private def box27686_18_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram441_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a621a94061a590a3a621a94061a590a3a62161a5a67575a3a65363525371a051503163205273605282a187a375a3a273527321735371a341503140313270a940984097a375a38493a983a0738073507387a175a1a4718471a371537143717031))).map Grid.toRows)
private def box27686_18_gram445_run0 : Option (Grid 12) := box27686_18_gram445_run0Rows.map Grid.ofRows
private theorem box27686_18_gram445_run0_eq : (box27686_18_gram441_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a621a94061a590a3a621a94061a590a3a62161a5a67575a3a65363525371a051503163205273605282a187a375a3a273527321735371a341503140313270a940984097a375a38493a983a0738073507387a175a1a4718471a371537143717031)) = box27686_18_gram445_run0 := by decide +kernel

private def box27686_18_gram445_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram445_run0.bind (run row27686Orientation.signs 23 0x61a5a62161a5a62161a5a62161a5a621a94061a590a3a621a94061a590a3a62161a5a67575a3a65363525371a051))).map Grid.toRows)
private def box27686_18_gram445_run32 : Option (Grid 12) := box27686_18_gram445_run32Rows.map Grid.ofRows
private theorem box27686_18_gram445_run32_eq : (box27686_18_gram445_run0.bind (run row27686Orientation.signs 23 0x61a5a62161a5a62161a5a62161a5a621a94061a590a3a621a94061a590a3a62161a5a67575a3a65363525371a051)) = box27686_18_gram445_run32 := by decide +kernel

private theorem box27686_18_gram445_run : box27686_18_gram441_right.bind (run row27686Orientation.signs 55 0x61a5a62161a5a62161a5a62161a5a621a94061a590a3a621a94061a590a3a62161a5a67575a3a65363525371a051503163205273605282a187a375a3a273527321735371a341503140313270a940984097a375a38493a983a0738073507387a175a1a4718471a371537143717031) = box27686_18_gram445_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x61a5a62161a5a62161a5a62161a5a621a94061a590a3a621a94061a590a3a62161a5a67575a3a65363525371a051503163205273605282a187a375a3a273527321735371a341503140313270a940984097a375a38493a983a0738073507387a175a1a4718471a371537143717031 box27686_18_gram445_run0_eq (box27686_18_gram445_run32_eq)

private def box27686_18_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram445_run32 0 0 3 7 (-1107501924706) false).map Grid.toRows)
private def box27686_18_gram445_left : Option (Grid 12) := box27686_18_gram445_leftRows.map Grid.ofRows
private theorem box27686_18_gram445_left_eq : splitChild? row27686Orientation.signs box27686_18_gram445_run32 0 0 3 7 (-1107501924706) false = box27686_18_gram445_left := by decide +kernel

private def box27686_18_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram445_run32 0 0 3 7 (-1107501924706) true).map Grid.toRows)
private def box27686_18_gram445_right : Option (Grid 12) := box27686_18_gram445_rightRows.map Grid.ofRows
private theorem box27686_18_gram445_right_eq : splitChild? row27686Orientation.signs box27686_18_gram445_run32 0 0 3 7 (-1107501924706) true = box27686_18_gram445_right := by decide +kernel

private def box27686_18_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram445_left.bind (run row27686Orientation.signs 32 0x8691968198619621862186b996b861a592a39873917381739671a621862192a0a9409740914086b996b861a5879397839873a273827391738173217376a282a196714031a621862132709740914061a5a67587a375a390a3a27382732173a073765391436352a371537143717031a62163213270))).map Grid.toRows)
private def box27686_18_gram446_run0 : Option (Grid 12) := box27686_18_gram446_run0Rows.map Grid.ofRows
private theorem box27686_18_gram446_run0_eq : (box27686_18_gram445_left.bind (run row27686Orientation.signs 32 0x8691968198619621862186b996b861a592a39873917381739671a621862192a0a9409740914086b996b861a5879397839873a273827391738173217376a282a196714031a621862132709740914061a5a67587a375a390a3a27382732173a073765391436352a371537143717031a62163213270)) = box27686_18_gram446_run0 := by decide +kernel

private def box27686_18_gram446_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram446_run0.bind (run row27686Orientation.signs 26 0x8691968198619621862186b996b861a592a39873917381739671a621862192a0a9409740914086b996b861a5879397839873a273))).map Grid.toRows)
private def box27686_18_gram446_run32 : Option (Grid 12) := box27686_18_gram446_run32Rows.map Grid.ofRows
private theorem box27686_18_gram446_run32_eq : (box27686_18_gram446_run0.bind (run row27686Orientation.signs 26 0x8691968198619621862186b996b861a592a39873917381739671a621862192a0a9409740914086b996b861a5879397839873a273)) = box27686_18_gram446_run32 := by decide +kernel

private theorem box27686_18_gram446_run : box27686_18_gram445_left.bind (run row27686Orientation.signs 58 0x8691968198619621862186b996b861a592a39873917381739671a621862192a0a9409740914086b996b861a5879397839873a273827391738173217376a282a196714031a621862132709740914061a5a67587a375a390a3a27382732173a073765391436352a371537143717031a62163213270) = box27686_18_gram446_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x8691968198619621862186b996b861a592a39873917381739671a621862192a0a9409740914086b996b861a5879397839873a273827391738173217376a282a196714031a621862132709740914061a5a67587a375a390a3a27382732173a073765391436352a371537143717031a62163213270 box27686_18_gram446_run0_eq (box27686_18_gram446_run32_eq)

def box27686_18_gram446 : Tree 12 := .close 58 0x8691968198619621862186b996b861a592a39873917381739671a621862192a0a9409740914086b996b861a5879397839873a273827391738173217376a282a196714031a621862132709740914061a5a67587a375a390a3a27382732173a073765391436352a371537143717031a62163213270
private theorem box27686_18_gram446_checked : box27686_18_gram446.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram445_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram446_run (by decide +kernel)

private def box27686_18_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram445_right.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b698739673769276919671a6218621632192a0a9409740914086b996b861a587a392a390a397839873a27382738173217382a19671a051a34150314031a621862192a03270a9409740914061a5a67587a375a390a3a273827381732173a0737653914363526371537143717031a6213270))).map Grid.toRows)
private def box27686_18_gram447_run0 : Option (Grid 12) := box27686_18_gram447_run0Rows.map Grid.ofRows
private theorem box27686_18_gram447_run0_eq : (box27686_18_gram445_right.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b698739673769276919671a6218621632192a0a9409740914086b996b861a587a392a390a397839873a27382738173217382a19671a051a34150314031a621862192a03270a9409740914061a5a67587a375a390a3a273827381732173a0737653914363526371537143717031a6213270)) = box27686_18_gram447_run0 := by decide +kernel

private def box27686_18_gram447_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram447_run0.bind (run row27686Orientation.signs 29 0x63a996b863b8b39898b698739673769276919671a6218621632192a0a9409740914086b996b861a587a392a390a397839873a273827381732173))).map Grid.toRows)
private def box27686_18_gram447_run32 : Option (Grid 12) := box27686_18_gram447_run32Rows.map Grid.ofRows
private theorem box27686_18_gram447_run32_eq : (box27686_18_gram447_run0.bind (run row27686Orientation.signs 29 0x63a996b863b8b39898b698739673769276919671a6218621632192a0a9409740914086b996b861a587a392a390a397839873a273827381732173)) = box27686_18_gram447_run32 := by decide +kernel

private theorem box27686_18_gram447_run : box27686_18_gram445_right.bind (run row27686Orientation.signs 61 0x63a996b863b8b39898b698739673769276919671a6218621632192a0a9409740914086b996b861a587a392a390a397839873a27382738173217382a19671a051a34150314031a621862192a03270a9409740914061a5a67587a375a390a3a273827381732173a0737653914363526371537143717031a6213270) = box27686_18_gram447_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x63a996b863b8b39898b698739673769276919671a6218621632192a0a9409740914086b996b861a587a392a390a397839873a27382738173217382a19671a051a34150314031a621862192a03270a9409740914061a5a67587a375a390a3a273827381732173a0737653914363526371537143717031a6213270 box27686_18_gram447_run0_eq (box27686_18_gram447_run32_eq)

def box27686_18_gram447 : Tree 12 := .close 61 0x63a996b863b8b39898b698739673769276919671a6218621632192a0a9409740914086b996b861a587a392a390a397839873a27382738173217382a19671a051a34150314031a621862192a03270a9409740914061a5a67587a375a390a3a273827381732173a0737653914363526371537143717031a6213270
private theorem box27686_18_gram447_checked : box27686_18_gram447.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram445_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram447_run (by decide +kernel)

def box27686_18_gram445 : Tree 12 := .split 55 0x61a5a62161a5a62161a5a62161a5a621a94061a590a3a621a94061a590a3a62161a5a67575a3a65363525371a051503163205273605282a187a375a3a273527321735371a341503140313270a940984097a375a38493a983a0738073507387a175a1a4718471a371537143717031 3 7 (-1107501924706) box27686_18_gram446 box27686_18_gram447
private theorem box27686_18_gram445_checked : box27686_18_gram445.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram441_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram445_run box27686_18_gram445_left_eq box27686_18_gram445_right_eq box27686_18_gram446_checked box27686_18_gram447_checked

def box27686_18_gram441 : Tree 12 := .split 11 0x98a387a3a341a94084a787a387a1a471a051a341a041 1 7 (-103808708221116) box27686_18_gram442 box27686_18_gram445
private theorem box27686_18_gram441_checked : box27686_18_gram441.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram433_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram441_run box27686_18_gram441_left_eq box27686_18_gram441_right_eq box27686_18_gram442_checked box27686_18_gram445_checked

def box27686_18_gram433 : Tree 12 := .split 1 0x5073 1 10 (149803737569230) box27686_18_gram434 box27686_18_gram441
theorem box27686_18_gram433_checked : box27686_18_gram433.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram432_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram433_run box27686_18_gram433_left_eq box27686_18_gram433_right_eq box27686_18_gram434_checked box27686_18_gram441_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
