module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram146_right.bind (run row27686Orientation.signs 6 0x437575a354a1a451a351a931))).map Grid.toRows)
private def box27686_21_gram212_run0 : Option (Grid 12) := box27686_21_gram212_run0Rows.map Grid.ofRows
private theorem box27686_21_gram212_run0_eq : (box27686_21_gram146_right.bind (run row27686Orientation.signs 6 0x437575a354a1a451a351a931)) = box27686_21_gram212_run0 := by decide +kernel

private theorem box27686_21_gram212_run : box27686_21_gram146_right.bind (run row27686Orientation.signs 6 0x437575a354a1a451a351a931) = box27686_21_gram212_run0 :=
  box27686_21_gram212_run0_eq

private def box27686_21_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram212_run0 0 0 3 7 (-5726427362695) false).map Grid.toRows)
private def box27686_21_gram212_left : Option (Grid 12) := box27686_21_gram212_leftRows.map Grid.ofRows
private theorem box27686_21_gram212_left_eq : splitChild? row27686Orientation.signs box27686_21_gram212_run0 0 0 3 7 (-5726427362695) false = box27686_21_gram212_left := by decide +kernel

private def box27686_21_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram212_run0 0 0 3 7 (-5726427362695) true).map Grid.toRows)
private def box27686_21_gram212_right : Option (Grid 12) := box27686_21_gram212_rightRows.map Grid.ofRows
private theorem box27686_21_gram212_right_eq : splitChild? row27686Orientation.signs box27686_21_gram212_run0 0 0 3 7 (-5726427362695) true = box27686_21_gram212_right := by decide +kernel

private def box27686_21_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram212_left.bind (run row27686Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box27686_21_gram213_run0 : Option (Grid 12) := box27686_21_gram213_run0Rows.map Grid.ofRows
private theorem box27686_21_gram213_run0_eq : (box27686_21_gram212_left.bind (run row27686Orientation.signs 1 0x87a3)) = box27686_21_gram213_run0 := by decide +kernel

private theorem box27686_21_gram213_run : box27686_21_gram212_left.bind (run row27686Orientation.signs 1 0x87a3) = box27686_21_gram213_run0 :=
  box27686_21_gram213_run0_eq

private def box27686_21_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram213_run0 0 0 1 7 (-139263774643869) false).map Grid.toRows)
private def box27686_21_gram213_left : Option (Grid 12) := box27686_21_gram213_leftRows.map Grid.ofRows
private theorem box27686_21_gram213_left_eq : splitChild? row27686Orientation.signs box27686_21_gram213_run0 0 0 1 7 (-139263774643869) false = box27686_21_gram213_left := by decide +kernel

private def box27686_21_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram213_run0 0 0 1 7 (-139263774643869) true).map Grid.toRows)
private def box27686_21_gram213_right : Option (Grid 12) := box27686_21_gram213_rightRows.map Grid.ofRows
private theorem box27686_21_gram213_right_eq : splitChild? row27686Orientation.signs box27686_21_gram213_run0 0 0 1 7 (-139263774643869) true = box27686_21_gram213_right := by decide +kernel

private def box27686_21_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram213_left.bind (run row27686Orientation.signs 14 0x91738073879384939870974080a39073a03140319740437197417031))).map Grid.toRows)
private def box27686_21_gram214_run0 : Option (Grid 12) := box27686_21_gram214_run0Rows.map Grid.ofRows
private theorem box27686_21_gram214_run0_eq : (box27686_21_gram213_left.bind (run row27686Orientation.signs 14 0x91738073879384939870974080a39073a03140319740437197417031)) = box27686_21_gram214_run0 := by decide +kernel

private theorem box27686_21_gram214_run : box27686_21_gram213_left.bind (run row27686Orientation.signs 14 0x91738073879384939870974080a39073a03140319740437197417031) = box27686_21_gram214_run0 :=
  box27686_21_gram214_run0_eq

private def box27686_21_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram214_run0 0 0 1 10 (183144756122311) false).map Grid.toRows)
private def box27686_21_gram214_left : Option (Grid 12) := box27686_21_gram214_leftRows.map Grid.ofRows
private theorem box27686_21_gram214_left_eq : splitChild? row27686Orientation.signs box27686_21_gram214_run0 0 0 1 10 (183144756122311) false = box27686_21_gram214_left := by decide +kernel

private def box27686_21_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram214_run0 0 0 1 10 (183144756122311) true).map Grid.toRows)
private def box27686_21_gram214_right : Option (Grid 12) := box27686_21_gram214_rightRows.map Grid.ofRows
private theorem box27686_21_gram214_right_eq : splitChild? row27686Orientation.signs box27686_21_gram214_run0 0 0 1 10 (183144756122311) true = box27686_21_gram214_right := by decide +kernel

private def box27686_21_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram214_left.bind (run row27686Orientation.signs 13 0xba81b193b398987387a3a341984084a780a375a1a471a451a031))).map Grid.toRows)
private def box27686_21_gram215_run0 : Option (Grid 12) := box27686_21_gram215_run0Rows.map Grid.ofRows
private theorem box27686_21_gram215_run0_eq : (box27686_21_gram214_left.bind (run row27686Orientation.signs 13 0xba81b193b398987387a3a341984084a780a375a1a471a451a031)) = box27686_21_gram215_run0 := by decide +kernel

private theorem box27686_21_gram215_run : box27686_21_gram214_left.bind (run row27686Orientation.signs 13 0xba81b193b398987387a3a341984084a780a375a1a471a451a031) = box27686_21_gram215_run0 :=
  box27686_21_gram215_run0_eq

private def box27686_21_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram215_run0 0 0 3 7 (-17591877666999) false).map Grid.toRows)
private def box27686_21_gram215_left : Option (Grid 12) := box27686_21_gram215_leftRows.map Grid.ofRows
private theorem box27686_21_gram215_left_eq : splitChild? row27686Orientation.signs box27686_21_gram215_run0 0 0 3 7 (-17591877666999) false = box27686_21_gram215_left := by decide +kernel

private def box27686_21_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram215_run0 0 0 3 7 (-17591877666999) true).map Grid.toRows)
private def box27686_21_gram215_right : Option (Grid 12) := box27686_21_gram215_rightRows.map Grid.ofRows
private theorem box27686_21_gram215_right_eq : splitChild? row27686Orientation.signs box27686_21_gram215_run0 0 0 3 7 (-17591877666999) true = box27686_21_gram215_right := by decide +kernel

private def box27686_21_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram215_left.bind (run row27686Orientation.signs 26 0xb793b753b3a9a9b8b7a8b375b783a973b573ba81b781b7a8b398b1988793b193a98398739173ba81974081a787a375a387937031))).map Grid.toRows)
private def box27686_21_gram216_run0 : Option (Grid 12) := box27686_21_gram216_run0Rows.map Grid.ofRows
private theorem box27686_21_gram216_run0_eq : (box27686_21_gram215_left.bind (run row27686Orientation.signs 26 0xb793b753b3a9a9b8b7a8b375b783a973b573ba81b781b7a8b398b1988793b193a98398739173ba81974081a787a375a387937031)) = box27686_21_gram216_run0 := by decide +kernel

private theorem box27686_21_gram216_run : box27686_21_gram215_left.bind (run row27686Orientation.signs 26 0xb793b753b3a9a9b8b7a8b375b783a973b573ba81b781b7a8b398b1988793b193a98398739173ba81974081a787a375a387937031) = box27686_21_gram216_run0 :=
  box27686_21_gram216_run0_eq

def box27686_21_gram216 : Tree 12 := .close 26 0xb793b753b3a9a9b8b7a8b375b783a973b573ba81b781b7a8b398b1988793b193a98398739173ba81974081a787a375a387937031
private theorem box27686_21_gram216_checked : box27686_21_gram216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram215_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram216_run (by decide +kernel)

private def box27686_21_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram215_right.bind (run row27686Orientation.signs 32 0xb973b753b3a9a9b8b7a8ba98b375b7939783a9739873ba81b7a8b398b198b37587a375a38793b193ba83a983b7839873b573a3519740b7a8b39881a787a38793b78398739073537175317031))).map Grid.toRows)
private def box27686_21_gram217_run0 : Option (Grid 12) := box27686_21_gram217_run0Rows.map Grid.ofRows
private theorem box27686_21_gram217_run0_eq : (box27686_21_gram215_right.bind (run row27686Orientation.signs 32 0xb973b753b3a9a9b8b7a8ba98b375b7939783a9739873ba81b7a8b398b198b37587a375a38793b193ba83a983b7839873b573a3519740b7a8b39881a787a38793b78398739073537175317031)) = box27686_21_gram217_run0 := by decide +kernel

private def box27686_21_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram217_run0.bind (run row27686Orientation.signs 6 0xb973b753b3a9a9b8b7a8ba98))).map Grid.toRows)
private def box27686_21_gram217_run32 : Option (Grid 12) := box27686_21_gram217_run32Rows.map Grid.ofRows
private theorem box27686_21_gram217_run32_eq : (box27686_21_gram217_run0.bind (run row27686Orientation.signs 6 0xb973b753b3a9a9b8b7a8ba98)) = box27686_21_gram217_run32 := by decide +kernel

private theorem box27686_21_gram217_run : box27686_21_gram215_right.bind (run row27686Orientation.signs 38 0xb973b753b3a9a9b8b7a8ba98b375b7939783a9739873ba81b7a8b398b198b37587a375a38793b193ba83a983b7839873b573a3519740b7a8b39881a787a38793b78398739073537175317031) = box27686_21_gram217_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xb973b753b3a9a9b8b7a8ba98b375b7939783a9739873ba81b7a8b398b198b37587a375a38793b193ba83a983b7839873b573a3519740b7a8b39881a787a38793b78398739073537175317031 box27686_21_gram217_run0_eq (box27686_21_gram217_run32_eq)

def box27686_21_gram217 : Tree 12 := .close 38 0xb973b753b3a9a9b8b7a8ba98b375b7939783a9739873ba81b7a8b398b198b37587a375a38793b193ba83a983b7839873b573a3519740b7a8b39881a787a38793b78398739073537175317031
private theorem box27686_21_gram217_checked : box27686_21_gram217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram215_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram217_run (by decide +kernel)

def box27686_21_gram215 : Tree 12 := .split 13 0xba81b193b398987387a3a341984084a780a375a1a471a451a031 3 7 (-17591877666999) box27686_21_gram216 box27686_21_gram217
private theorem box27686_21_gram215_checked : box27686_21_gram215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram214_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram215_run box27686_21_gram215_left_eq box27686_21_gram215_right_eq box27686_21_gram216_checked box27686_21_gram217_checked

private def box27686_21_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram214_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_21_gram218_run0 : Option (Grid 12) := box27686_21_gram218_run0Rows.map Grid.ofRows
private theorem box27686_21_gram218_run0_eq : (box27686_21_gram214_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_21_gram218_run0 := by decide +kernel

private theorem box27686_21_gram218_run : box27686_21_gram214_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_21_gram218_run0 :=
  box27686_21_gram218_run0_eq

def box27686_21_gram218 : Tree 12 := .close 1 0xa031
private theorem box27686_21_gram218_checked : box27686_21_gram218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram214_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram218_run (by decide +kernel)

def box27686_21_gram214 : Tree 12 := .split 14 0x91738073879384939870974080a39073a03140319740437197417031 1 10 (183144756122311) box27686_21_gram215 box27686_21_gram218
private theorem box27686_21_gram214_checked : box27686_21_gram214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram213_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram214_run box27686_21_gram214_left_eq box27686_21_gram214_right_eq box27686_21_gram215_checked box27686_21_gram218_checked

private def box27686_21_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram213_right.bind (run row27686Orientation.signs 4 0xa471974191434371))).map Grid.toRows)
private def box27686_21_gram219_run0 : Option (Grid 12) := box27686_21_gram219_run0Rows.map Grid.ofRows
private theorem box27686_21_gram219_run0_eq : (box27686_21_gram213_right.bind (run row27686Orientation.signs 4 0xa471974191434371)) = box27686_21_gram219_run0 := by decide +kernel

private theorem box27686_21_gram219_run : box27686_21_gram213_right.bind (run row27686Orientation.signs 4 0xa471974191434371) = box27686_21_gram219_run0 :=
  box27686_21_gram219_run0_eq

private def box27686_21_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram219_run0 0 0 1 10 (179526224839515) false).map Grid.toRows)
private def box27686_21_gram219_left : Option (Grid 12) := box27686_21_gram219_leftRows.map Grid.ofRows
private theorem box27686_21_gram219_left_eq : splitChild? row27686Orientation.signs box27686_21_gram219_run0 0 0 1 10 (179526224839515) false = box27686_21_gram219_left := by decide +kernel

private def box27686_21_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram219_run0 0 0 1 10 (179526224839515) true).map Grid.toRows)
private def box27686_21_gram219_right : Option (Grid 12) := box27686_21_gram219_rightRows.map Grid.ofRows
private theorem box27686_21_gram219_right_eq : splitChild? row27686Orientation.signs box27686_21_gram219_run0 0 0 1 10 (179526224839515) true = box27686_21_gram219_right := by decide +kernel

private def box27686_21_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram219_left.bind (run row27686Orientation.signs 13 0x984084938471a341981084a787a380a387a175a1a471a341a031))).map Grid.toRows)
private def box27686_21_gram220_run0 : Option (Grid 12) := box27686_21_gram220_run0Rows.map Grid.ofRows
private theorem box27686_21_gram220_run0_eq : (box27686_21_gram219_left.bind (run row27686Orientation.signs 13 0x984084938471a341981084a787a380a387a175a1a471a341a031)) = box27686_21_gram220_run0 := by decide +kernel

private theorem box27686_21_gram220_run : box27686_21_gram219_left.bind (run row27686Orientation.signs 13 0x984084938471a341981084a787a380a387a175a1a471a341a031) = box27686_21_gram220_run0 :=
  box27686_21_gram220_run0_eq

private def box27686_21_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram220_run0 0 0 3 7 (-17591877666999) false).map Grid.toRows)
private def box27686_21_gram220_left : Option (Grid 12) := box27686_21_gram220_leftRows.map Grid.ofRows
private theorem box27686_21_gram220_left_eq : splitChild? row27686Orientation.signs box27686_21_gram220_run0 0 0 3 7 (-17591877666999) false = box27686_21_gram220_left := by decide +kernel

private def box27686_21_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram220_run0 0 0 3 7 (-17591877666999) true).map Grid.toRows)
private def box27686_21_gram220_right : Option (Grid 12) := box27686_21_gram220_rightRows.map Grid.ofRows
private theorem box27686_21_gram220_right_eq : splitChild? row27686Orientation.signs box27686_21_gram220_run0 0 0 3 7 (-17591877666999) true = box27686_21_gram220_right := by decide +kernel

private def box27686_21_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram220_left.bind (run row27686Orientation.signs 32 0xb25353a25372b562b3a952b6b375b265b573b273a2735273a341a931a4903270b3a9a9b8b7a8ba9852b6b375b2657094917497a387a390a38793b783a9739873b573ba81b781a341a4909740b3a9a9b8b7a8b19887939083a973987391738091ba8197409140b19880a3b19391739073a0319740b39887a3a9839783987352739073a34140313270974087a375a3a07343717031))).map Grid.toRows)
private def box27686_21_gram221_run0 : Option (Grid 12) := box27686_21_gram221_run0Rows.map Grid.ofRows
private theorem box27686_21_gram221_run0_eq : (box27686_21_gram220_left.bind (run row27686Orientation.signs 32 0xb25353a25372b562b3a952b6b375b265b573b273a2735273a341a931a4903270b3a9a9b8b7a8ba9852b6b375b2657094917497a387a390a38793b783a9739873b573ba81b781a341a4909740b3a9a9b8b7a8b19887939083a973987391738091ba8197409140b19880a3b19391739073a0319740b39887a3a9839783987352739073a34140313270974087a375a3a07343717031)) = box27686_21_gram221_run0 := by decide +kernel

private def box27686_21_gram221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram221_run0.bind (run row27686Orientation.signs 32 0xb25353a25372b562b3a952b6b375b265b573b273a2735273a341a931a4903270b3a9a9b8b7a8ba9852b6b375b2657094917497a387a390a38793b783a9739873b573ba81b781a341a4909740b3a9a9b8b7a8b198))).map Grid.toRows)
private def box27686_21_gram221_run32 : Option (Grid 12) := box27686_21_gram221_run32Rows.map Grid.ofRows
private theorem box27686_21_gram221_run32_eq : (box27686_21_gram221_run0.bind (run row27686Orientation.signs 32 0xb25353a25372b562b3a952b6b375b265b573b273a2735273a341a931a4903270b3a9a9b8b7a8ba9852b6b375b2657094917497a387a390a38793b783a9739873b573ba81b781a341a4909740b3a9a9b8b7a8b198)) = box27686_21_gram221_run32 := by decide +kernel

private def box27686_21_gram221_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram221_run32.bind (run row27686Orientation.signs 10 0xb25353a25372b562b3a952b6b375b265b573b273))).map Grid.toRows)
private def box27686_21_gram221_run64 : Option (Grid 12) := box27686_21_gram221_run64Rows.map Grid.ofRows
private theorem box27686_21_gram221_run64_eq : (box27686_21_gram221_run32.bind (run row27686Orientation.signs 10 0xb25353a25372b562b3a952b6b375b265b573b273)) = box27686_21_gram221_run64 := by decide +kernel

private theorem box27686_21_gram221_run : box27686_21_gram220_left.bind (run row27686Orientation.signs 74 0xb25353a25372b562b3a952b6b375b265b573b273a2735273a341a931a4903270b3a9a9b8b7a8ba9852b6b375b2657094917497a387a390a38793b783a9739873b573ba81b781a341a4909740b3a9a9b8b7a8b19887939083a973987391738091ba8197409140b19880a3b19391739073a0319740b39887a3a9839783987352739073a34140313270974087a375a3a07343717031) = box27686_21_gram221_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0xb25353a25372b562b3a952b6b375b265b573b273a2735273a341a931a4903270b3a9a9b8b7a8ba9852b6b375b2657094917497a387a390a38793b783a9739873b573ba81b781a341a4909740b3a9a9b8b7a8b19887939083a973987391738091ba8197409140b19880a3b19391739073a0319740b39887a3a9839783987352739073a34140313270974087a375a3a07343717031 box27686_21_gram221_run0_eq (run_from_eq row27686Orientation.signs 32 10 0xb25353a25372b562b3a952b6b375b265b573b273a2735273a341a931a4903270b3a9a9b8b7a8ba9852b6b375b2657094917497a387a390a38793b783a9739873b573ba81b781a341a4909740b3a9a9b8b7a8b198 box27686_21_gram221_run32_eq (box27686_21_gram221_run64_eq))

def box27686_21_gram221 : Tree 12 := .close 74 0xb25353a25372b562b3a952b6b375b265b573b273a2735273a341a931a4903270b3a9a9b8b7a8ba9852b6b375b2657094917497a387a390a38793b783a9739873b573ba81b781a341a4909740b3a9a9b8b7a8b19887939083a973987391738091ba8197409140b19880a3b19391739073a0319740b39887a3a9839783987352739073a34140313270974087a375a3a07343717031
private theorem box27686_21_gram221_checked : box27686_21_gram221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram220_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram221_run (by decide +kernel)

private def box27686_21_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram220_right.bind (run row27686Orientation.signs 11 0xb398b19398739740b398907397839873974087a37031))).map Grid.toRows)
private def box27686_21_gram222_run0 : Option (Grid 12) := box27686_21_gram222_run0Rows.map Grid.ofRows
private theorem box27686_21_gram222_run0_eq : (box27686_21_gram220_right.bind (run row27686Orientation.signs 11 0xb398b19398739740b398907397839873974087a37031)) = box27686_21_gram222_run0 := by decide +kernel

private theorem box27686_21_gram222_run : box27686_21_gram220_right.bind (run row27686Orientation.signs 11 0xb398b19398739740b398907397839873974087a37031) = box27686_21_gram222_run0 :=
  box27686_21_gram222_run0_eq

private def box27686_21_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram222_run0 0 0 1 7 (-127832457398718) false).map Grid.toRows)
private def box27686_21_gram222_left : Option (Grid 12) := box27686_21_gram222_leftRows.map Grid.ofRows
private theorem box27686_21_gram222_left_eq : splitChild? row27686Orientation.signs box27686_21_gram222_run0 0 0 1 7 (-127832457398718) false = box27686_21_gram222_left := by decide +kernel

private def box27686_21_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram222_run0 0 0 1 7 (-127832457398718) true).map Grid.toRows)
private def box27686_21_gram222_right : Option (Grid 12) := box27686_21_gram222_rightRows.map Grid.ofRows
private theorem box27686_21_gram222_right_eq : splitChild? row27686Orientation.signs box27686_21_gram222_run0 0 0 1 7 (-127832457398718) true = box27686_21_gram222_right := by decide +kernel

private def box27686_21_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram222_left.bind (run row27686Orientation.signs 29 0xb793b753b3a9a9b8b7a8b375b573ba81b7819740b7a8b398b19881a775a38793b193a973987391739073ba814031a9409740a371537143717031))).map Grid.toRows)
private def box27686_21_gram223_run0 : Option (Grid 12) := box27686_21_gram223_run0Rows.map Grid.ofRows
private theorem box27686_21_gram223_run0_eq : (box27686_21_gram222_left.bind (run row27686Orientation.signs 29 0xb793b753b3a9a9b8b7a8b375b573ba81b7819740b7a8b398b19881a775a38793b193a973987391739073ba814031a9409740a371537143717031)) = box27686_21_gram223_run0 := by decide +kernel

private theorem box27686_21_gram223_run : box27686_21_gram222_left.bind (run row27686Orientation.signs 29 0xb793b753b3a9a9b8b7a8b375b573ba81b7819740b7a8b398b19881a775a38793b193a973987391739073ba814031a9409740a371537143717031) = box27686_21_gram223_run0 :=
  box27686_21_gram223_run0_eq

def box27686_21_gram223 : Tree 12 := .close 29 0xb793b753b3a9a9b8b7a8b375b573ba81b7819740b7a8b398b19881a775a38793b193a973987391739073ba814031a9409740a371537143717031
private theorem box27686_21_gram223_checked : box27686_21_gram223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram222_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram223_run (by decide +kernel)

private def box27686_21_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram222_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7a8b397b265b7a38793b5735273ba81b7819740b7a8b398b1988793b19398739173ba8140313270974087a375a381a3b1939073914375a1a371537143717031))).map Grid.toRows)
private def box27686_21_gram224_run0 : Option (Grid 12) := box27686_21_gram224_run0Rows.map Grid.ofRows
private theorem box27686_21_gram224_run0_eq : (box27686_21_gram222_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7a8b397b265b7a38793b5735273ba81b7819740b7a8b398b1988793b19398739173ba8140313270974087a375a381a3b1939073914375a1a371537143717031)) = box27686_21_gram224_run0 := by decide +kernel

private def box27686_21_gram224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram224_run0.bind (run row27686Orientation.signs 4 0x52b6b573b273b732))).map Grid.toRows)
private def box27686_21_gram224_run32 : Option (Grid 12) := box27686_21_gram224_run32Rows.map Grid.ofRows
private theorem box27686_21_gram224_run32_eq : (box27686_21_gram224_run0.bind (run row27686Orientation.signs 4 0x52b6b573b273b732)) = box27686_21_gram224_run32 := by decide +kernel

private theorem box27686_21_gram224_run : box27686_21_gram222_right.bind (run row27686Orientation.signs 36 0x52b6b573b273b732b7a8b397b265b7a38793b5735273ba81b7819740b7a8b398b1988793b19398739173ba8140313270974087a375a381a3b1939073914375a1a371537143717031) = box27686_21_gram224_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x52b6b573b273b732b7a8b397b265b7a38793b5735273ba81b7819740b7a8b398b1988793b19398739173ba8140313270974087a375a381a3b1939073914375a1a371537143717031 box27686_21_gram224_run0_eq (box27686_21_gram224_run32_eq)

def box27686_21_gram224 : Tree 12 := .close 36 0x52b6b573b273b732b7a8b397b265b7a38793b5735273ba81b7819740b7a8b398b1988793b19398739173ba8140313270974087a375a381a3b1939073914375a1a371537143717031
private theorem box27686_21_gram224_checked : box27686_21_gram224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram222_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram224_run (by decide +kernel)

def box27686_21_gram222 : Tree 12 := .split 11 0xb398b19398739740b398907397839873974087a37031 1 7 (-127832457398718) box27686_21_gram223 box27686_21_gram224
private theorem box27686_21_gram222_checked : box27686_21_gram222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram220_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram222_run box27686_21_gram222_left_eq box27686_21_gram222_right_eq box27686_21_gram223_checked box27686_21_gram224_checked

def box27686_21_gram220 : Tree 12 := .split 13 0x984084938471a341981084a787a380a387a175a1a471a341a031 3 7 (-17591877666999) box27686_21_gram221 box27686_21_gram222
private theorem box27686_21_gram220_checked : box27686_21_gram220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram219_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram220_run box27686_21_gram220_left_eq box27686_21_gram220_right_eq box27686_21_gram221_checked box27686_21_gram222_checked

private def box27686_21_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram219_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_21_gram225_run0 : Option (Grid 12) := box27686_21_gram225_run0Rows.map Grid.ofRows
private theorem box27686_21_gram225_run0_eq : (box27686_21_gram219_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_21_gram225_run0 := by decide +kernel

private theorem box27686_21_gram225_run : box27686_21_gram219_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_21_gram225_run0 :=
  box27686_21_gram225_run0_eq

def box27686_21_gram225 : Tree 12 := .close 1 0xa031
private theorem box27686_21_gram225_checked : box27686_21_gram225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram219_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram225_run (by decide +kernel)

def box27686_21_gram219 : Tree 12 := .split 4 0xa471974191434371 1 10 (179526224839515) box27686_21_gram220 box27686_21_gram225
private theorem box27686_21_gram219_checked : box27686_21_gram219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram213_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram219_run box27686_21_gram219_left_eq box27686_21_gram219_right_eq box27686_21_gram220_checked box27686_21_gram225_checked

def box27686_21_gram213 : Tree 12 := .split 1 0x87a3 1 7 (-139263774643869) box27686_21_gram214 box27686_21_gram219
private theorem box27686_21_gram213_checked : box27686_21_gram213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram212_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram213_run box27686_21_gram213_left_eq box27686_21_gram213_right_eq box27686_21_gram214_checked box27686_21_gram219_checked

private def box27686_21_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram212_right.bind (run row27686Orientation.signs 2 0x75a39173))).map Grid.toRows)
private def box27686_21_gram226_run0 : Option (Grid 12) := box27686_21_gram226_run0Rows.map Grid.ofRows
private theorem box27686_21_gram226_run0_eq : (box27686_21_gram212_right.bind (run row27686Orientation.signs 2 0x75a39173)) = box27686_21_gram226_run0 := by decide +kernel

private theorem box27686_21_gram226_run : box27686_21_gram212_right.bind (run row27686Orientation.signs 2 0x75a39173) = box27686_21_gram226_run0 :=
  box27686_21_gram226_run0_eq

private def box27686_21_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram226_run0 0 0 1 7 (-139263774643869) false).map Grid.toRows)
private def box27686_21_gram226_left : Option (Grid 12) := box27686_21_gram226_leftRows.map Grid.ofRows
private theorem box27686_21_gram226_left_eq : splitChild? row27686Orientation.signs box27686_21_gram226_run0 0 0 1 7 (-139263774643869) false = box27686_21_gram226_left := by decide +kernel

private def box27686_21_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram226_run0 0 0 1 7 (-139263774643869) true).map Grid.toRows)
private def box27686_21_gram226_right : Option (Grid 12) := box27686_21_gram226_rightRows.map Grid.ofRows
private theorem box27686_21_gram226_right_eq : splitChild? row27686Orientation.signs box27686_21_gram226_run0 0 0 1 7 (-139263774643869) true = box27686_21_gram226_right := by decide +kernel

private def box27686_21_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram226_left.bind (run row27686Orientation.signs 10 0x753171a5a17575a3a351753171a5a17553717531))).map Grid.toRows)
private def box27686_21_gram227_run0 : Option (Grid 12) := box27686_21_gram227_run0Rows.map Grid.ofRows
private theorem box27686_21_gram227_run0_eq : (box27686_21_gram226_left.bind (run row27686Orientation.signs 10 0x753171a5a17575a3a351753171a5a17553717531)) = box27686_21_gram227_run0 := by decide +kernel

private theorem box27686_21_gram227_run : box27686_21_gram226_left.bind (run row27686Orientation.signs 10 0x753171a5a17575a3a351753171a5a17553717531) = box27686_21_gram227_run0 :=
  box27686_21_gram227_run0_eq

def box27686_21_gram227 : Tree 12 := .close 10 0x753171a5a17575a3a351753171a5a17553717531
private theorem box27686_21_gram227_checked : box27686_21_gram227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram226_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram227_run (by decide +kernel)

private def box27686_21_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram226_right.bind (run row27686Orientation.signs 1 0x9741))).map Grid.toRows)
private def box27686_21_gram228_run0 : Option (Grid 12) := box27686_21_gram228_run0Rows.map Grid.ofRows
private theorem box27686_21_gram228_run0_eq : (box27686_21_gram226_right.bind (run row27686Orientation.signs 1 0x9741)) = box27686_21_gram228_run0 := by decide +kernel

private theorem box27686_21_gram228_run : box27686_21_gram226_right.bind (run row27686Orientation.signs 1 0x9741) = box27686_21_gram228_run0 :=
  box27686_21_gram228_run0_eq

private def box27686_21_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram228_run0 0 0 1 10 (180657099660183) false).map Grid.toRows)
private def box27686_21_gram228_left : Option (Grid 12) := box27686_21_gram228_leftRows.map Grid.ofRows
private theorem box27686_21_gram228_left_eq : splitChild? row27686Orientation.signs box27686_21_gram228_run0 0 0 1 10 (180657099660183) false = box27686_21_gram228_left := by decide +kernel

private def box27686_21_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram228_run0 0 0 1 10 (180657099660183) true).map Grid.toRows)
private def box27686_21_gram228_right : Option (Grid 12) := box27686_21_gram228_rightRows.map Grid.ofRows
private theorem box27686_21_gram228_right_eq : splitChild? row27686Orientation.signs box27686_21_gram228_run0 0 0 1 10 (180657099660183) true = box27686_21_gram228_right := by decide +kernel

private def box27686_21_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram228_left.bind (run row27686Orientation.signs 8 0x87a198a381a380a3a341a940a471a031))).map Grid.toRows)
private def box27686_21_gram229_run0 : Option (Grid 12) := box27686_21_gram229_run0Rows.map Grid.ofRows
private theorem box27686_21_gram229_run0_eq : (box27686_21_gram228_left.bind (run row27686Orientation.signs 8 0x87a198a381a380a3a341a940a471a031)) = box27686_21_gram229_run0 := by decide +kernel

private theorem box27686_21_gram229_run : box27686_21_gram228_left.bind (run row27686Orientation.signs 8 0x87a198a381a380a3a341a940a471a031) = box27686_21_gram229_run0 :=
  box27686_21_gram229_run0_eq

private def box27686_21_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram229_run0 0 0 3 7 (6139022941609) false).map Grid.toRows)
private def box27686_21_gram229_left : Option (Grid 12) := box27686_21_gram229_leftRows.map Grid.ofRows
private theorem box27686_21_gram229_left_eq : splitChild? row27686Orientation.signs box27686_21_gram229_run0 0 0 3 7 (6139022941609) false = box27686_21_gram229_left := by decide +kernel

private def box27686_21_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram229_run0 0 0 3 7 (6139022941609) true).map Grid.toRows)
private def box27686_21_gram229_right : Option (Grid 12) := box27686_21_gram229_rightRows.map Grid.ofRows
private theorem box27686_21_gram229_right_eq : splitChild? row27686Orientation.signs box27686_21_gram229_run0 0 0 3 7 (6139022941609) true = box27686_21_gram229_right := by decide +kernel

private def box27686_21_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram229_left.bind (run row27686Orientation.signs 15 0xb39898739840974084939073847140319840974084a787a3849343717031))).map Grid.toRows)
private def box27686_21_gram230_run0 : Option (Grid 12) := box27686_21_gram230_run0Rows.map Grid.ofRows
private theorem box27686_21_gram230_run0_eq : (box27686_21_gram229_left.bind (run row27686Orientation.signs 15 0xb39898739840974084939073847140319840974084a787a3849343717031)) = box27686_21_gram230_run0 := by decide +kernel

private theorem box27686_21_gram230_run : box27686_21_gram229_left.bind (run row27686Orientation.signs 15 0xb39898739840974084939073847140319840974084a787a3849343717031) = box27686_21_gram230_run0 :=
  box27686_21_gram230_run0_eq

private def box27686_21_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram230_run0 0 0 1 7 (-127832457398718) false).map Grid.toRows)
private def box27686_21_gram230_left : Option (Grid 12) := box27686_21_gram230_leftRows.map Grid.ofRows
private theorem box27686_21_gram230_left_eq : splitChild? row27686Orientation.signs box27686_21_gram230_run0 0 0 1 7 (-127832457398718) false = box27686_21_gram230_left := by decide +kernel

private def box27686_21_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram230_run0 0 0 1 7 (-127832457398718) true).map Grid.toRows)
private def box27686_21_gram230_right : Option (Grid 12) := box27686_21_gram230_rightRows.map Grid.ofRows
private theorem box27686_21_gram230_right_eq : splitChild? row27686Orientation.signs box27686_21_gram230_run0 0 0 1 7 (-127832457398718) true = box27686_21_gram230_right := by decide +kernel

private def box27686_21_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram230_left.bind (run row27686Orientation.signs 32 0x73b5b795b7a3b793b5739573ba81b781b3a9a9b895b8b7a8b198b37575a38793b193ba83b783a9739873b573857391738571a3519740b7a8b3988793b78398739073ba8153714031974087a375a381a3b19390739143a371437175317031))).map Grid.toRows)
private def box27686_21_gram231_run0 : Option (Grid 12) := box27686_21_gram231_run0Rows.map Grid.ofRows
private theorem box27686_21_gram231_run0_eq : (box27686_21_gram230_left.bind (run row27686Orientation.signs 32 0x73b5b795b7a3b793b5739573ba81b781b3a9a9b895b8b7a8b198b37575a38793b193ba83b783a9739873b573857391738571a3519740b7a8b3988793b78398739073ba8153714031974087a375a381a3b19390739143a371437175317031)) = box27686_21_gram231_run0 := by decide +kernel

private def box27686_21_gram231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram231_run0.bind (run row27686Orientation.signs 15 0x73b5b795b7a3b793b5739573ba81b781b3a9a9b895b8b7a8b198b37575a3))).map Grid.toRows)
private def box27686_21_gram231_run32 : Option (Grid 12) := box27686_21_gram231_run32Rows.map Grid.ofRows
private theorem box27686_21_gram231_run32_eq : (box27686_21_gram231_run0.bind (run row27686Orientation.signs 15 0x73b5b795b7a3b793b5739573ba81b781b3a9a9b895b8b7a8b198b37575a3)) = box27686_21_gram231_run32 := by decide +kernel

private theorem box27686_21_gram231_run : box27686_21_gram230_left.bind (run row27686Orientation.signs 47 0x73b5b795b7a3b793b5739573ba81b781b3a9a9b895b8b7a8b198b37575a38793b193ba83b783a9739873b573857391738571a3519740b7a8b3988793b78398739073ba8153714031974087a375a381a3b19390739143a371437175317031) = box27686_21_gram231_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x73b5b795b7a3b793b5739573ba81b781b3a9a9b895b8b7a8b198b37575a38793b193ba83b783a9739873b573857391738571a3519740b7a8b3988793b78398739073ba8153714031974087a375a381a3b19390739143a371437175317031 box27686_21_gram231_run0_eq (box27686_21_gram231_run32_eq)

def box27686_21_gram231 : Tree 12 := .close 47 0x73b5b795b7a3b793b5739573ba81b781b3a9a9b895b8b7a8b198b37575a38793b193ba83b783a9739873b573857391738571a3519740b7a8b3988793b78398739073ba8153714031974087a375a381a3b19390739143a371437175317031
private theorem box27686_21_gram231_checked : box27686_21_gram231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram230_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram231_run (by decide +kernel)

private def box27686_21_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram230_right.bind (run row27686Orientation.signs 27 0x52b6b265b573b273b3a9a9b8b7a8ba81b781b1988793b193a9739873527391739740b398987340313270974087a375a3a37143717031))).map Grid.toRows)
private def box27686_21_gram232_run0 : Option (Grid 12) := box27686_21_gram232_run0Rows.map Grid.ofRows
private theorem box27686_21_gram232_run0_eq : (box27686_21_gram230_right.bind (run row27686Orientation.signs 27 0x52b6b265b573b273b3a9a9b8b7a8ba81b781b1988793b193a9739873527391739740b398987340313270974087a375a3a37143717031)) = box27686_21_gram232_run0 := by decide +kernel

private theorem box27686_21_gram232_run : box27686_21_gram230_right.bind (run row27686Orientation.signs 27 0x52b6b265b573b273b3a9a9b8b7a8ba81b781b1988793b193a9739873527391739740b398987340313270974087a375a3a37143717031) = box27686_21_gram232_run0 :=
  box27686_21_gram232_run0_eq

def box27686_21_gram232 : Tree 12 := .close 27 0x52b6b265b573b273b3a9a9b8b7a8ba81b781b1988793b193a9739873527391739740b398987340313270974087a375a3a37143717031
private theorem box27686_21_gram232_checked : box27686_21_gram232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram230_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram232_run (by decide +kernel)

def box27686_21_gram230 : Tree 12 := .split 15 0xb39898739840974084939073847140319840974084a787a3849343717031 1 7 (-127832457398718) box27686_21_gram231 box27686_21_gram232
private theorem box27686_21_gram230_checked : box27686_21_gram230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram229_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram230_run box27686_21_gram230_left_eq box27686_21_gram230_right_eq box27686_21_gram231_checked box27686_21_gram232_checked

private def box27686_21_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram229_right.bind (run row27686Orientation.signs 17 0x75a3a351537175a3a3515371984075a380738471a341403184a787a3849343717031))).map Grid.toRows)
private def box27686_21_gram233_run0 : Option (Grid 12) := box27686_21_gram233_run0Rows.map Grid.ofRows
private theorem box27686_21_gram233_run0_eq : (box27686_21_gram229_right.bind (run row27686Orientation.signs 17 0x75a3a351537175a3a3515371984075a380738471a341403184a787a3849343717031)) = box27686_21_gram233_run0 := by decide +kernel

private theorem box27686_21_gram233_run : box27686_21_gram229_right.bind (run row27686Orientation.signs 17 0x75a3a351537175a3a3515371984075a380738471a341403184a787a3849343717031) = box27686_21_gram233_run0 :=
  box27686_21_gram233_run0_eq

private def box27686_21_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram233_run0 0 0 1 7 (-127832457398718) false).map Grid.toRows)
private def box27686_21_gram233_left : Option (Grid 12) := box27686_21_gram233_leftRows.map Grid.ofRows
private theorem box27686_21_gram233_left_eq : splitChild? row27686Orientation.signs box27686_21_gram233_run0 0 0 1 7 (-127832457398718) false = box27686_21_gram233_left := by decide +kernel

private def box27686_21_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram233_run0 0 0 1 7 (-127832457398718) true).map Grid.toRows)
private def box27686_21_gram233_right : Option (Grid 12) := box27686_21_gram233_rightRows.map Grid.ofRows
private theorem box27686_21_gram233_right_eq : splitChild? row27686Orientation.signs box27686_21_gram233_run0 0 0 1 7 (-127832457398718) true = box27686_21_gram233_right := by decide +kernel

private def box27686_21_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram233_left.bind (run row27686Orientation.signs 29 0xa983a9739873a3517351974071a5a375a17575a370a390735371a351a05140319740a3754375a17575a390735073547153714371753170319740))).map Grid.toRows)
private def box27686_21_gram234_run0 : Option (Grid 12) := box27686_21_gram234_run0Rows.map Grid.ofRows
private theorem box27686_21_gram234_run0_eq : (box27686_21_gram233_left.bind (run row27686Orientation.signs 29 0xa983a9739873a3517351974071a5a375a17575a370a390735371a351a05140319740a3754375a17575a390735073547153714371753170319740)) = box27686_21_gram234_run0 := by decide +kernel

private theorem box27686_21_gram234_run : box27686_21_gram233_left.bind (run row27686Orientation.signs 29 0xa983a9739873a3517351974071a5a375a17575a370a390735371a351a05140319740a3754375a17575a390735073547153714371753170319740) = box27686_21_gram234_run0 :=
  box27686_21_gram234_run0_eq

def box27686_21_gram234 : Tree 12 := .close 29 0xa983a9739873a3517351974071a5a375a17575a370a390735371a351a05140319740a3754375a17575a390735073547153714371753170319740
private theorem box27686_21_gram234_checked : box27686_21_gram234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram233_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram234_run (by decide +kernel)

private def box27686_21_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram233_right.bind (run row27686Orientation.signs 32 0xb973b753b3a9a9b8b7a8b375b7a3b793a973ba819740b198b37575a3b193b783917390735371b7a8b3988793ba8398739740b39887a398739073a3414031974087a38793a471437170319740))).map Grid.toRows)
private def box27686_21_gram235_run0 : Option (Grid 12) := box27686_21_gram235_run0Rows.map Grid.ofRows
private theorem box27686_21_gram235_run0_eq : (box27686_21_gram233_right.bind (run row27686Orientation.signs 32 0xb973b753b3a9a9b8b7a8b375b7a3b793a973ba819740b198b37575a3b193b783917390735371b7a8b3988793ba8398739740b39887a398739073a3414031974087a38793a471437170319740)) = box27686_21_gram235_run0 := by decide +kernel

private def box27686_21_gram235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram235_run0.bind (run row27686Orientation.signs 6 0xb973b753b3a9a9b8b7a8b375))).map Grid.toRows)
private def box27686_21_gram235_run32 : Option (Grid 12) := box27686_21_gram235_run32Rows.map Grid.ofRows
private theorem box27686_21_gram235_run32_eq : (box27686_21_gram235_run0.bind (run row27686Orientation.signs 6 0xb973b753b3a9a9b8b7a8b375)) = box27686_21_gram235_run32 := by decide +kernel

private theorem box27686_21_gram235_run : box27686_21_gram233_right.bind (run row27686Orientation.signs 38 0xb973b753b3a9a9b8b7a8b375b7a3b793a973ba819740b198b37575a3b193b783917390735371b7a8b3988793ba8398739740b39887a398739073a3414031974087a38793a471437170319740) = box27686_21_gram235_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xb973b753b3a9a9b8b7a8b375b7a3b793a973ba819740b198b37575a3b193b783917390735371b7a8b3988793ba8398739740b39887a398739073a3414031974087a38793a471437170319740 box27686_21_gram235_run0_eq (box27686_21_gram235_run32_eq)

def box27686_21_gram235 : Tree 12 := .close 38 0xb973b753b3a9a9b8b7a8b375b7a3b793a973ba819740b198b37575a3b193b783917390735371b7a8b3988793ba8398739740b39887a398739073a3414031974087a38793a471437170319740
private theorem box27686_21_gram235_checked : box27686_21_gram235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram233_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram235_run (by decide +kernel)

def box27686_21_gram233 : Tree 12 := .split 17 0x75a3a351537175a3a3515371984075a380738471a341403184a787a3849343717031 1 7 (-127832457398718) box27686_21_gram234 box27686_21_gram235
private theorem box27686_21_gram233_checked : box27686_21_gram233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram229_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram233_run box27686_21_gram233_left_eq box27686_21_gram233_right_eq box27686_21_gram234_checked box27686_21_gram235_checked

def box27686_21_gram229 : Tree 12 := .split 8 0x87a198a381a380a3a341a940a471a031 3 7 (6139022941609) box27686_21_gram230 box27686_21_gram233
private theorem box27686_21_gram229_checked : box27686_21_gram229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram228_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram229_run box27686_21_gram229_left_eq box27686_21_gram229_right_eq box27686_21_gram230_checked box27686_21_gram233_checked

private def box27686_21_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram228_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_21_gram236_run0 : Option (Grid 12) := box27686_21_gram236_run0Rows.map Grid.ofRows
private theorem box27686_21_gram236_run0_eq : (box27686_21_gram228_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_21_gram236_run0 := by decide +kernel

private theorem box27686_21_gram236_run : box27686_21_gram228_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_21_gram236_run0 :=
  box27686_21_gram236_run0_eq

def box27686_21_gram236 : Tree 12 := .close 1 0xa031
private theorem box27686_21_gram236_checked : box27686_21_gram236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram228_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram236_run (by decide +kernel)

def box27686_21_gram228 : Tree 12 := .split 1 0x9741 1 10 (180657099660183) box27686_21_gram229 box27686_21_gram236
private theorem box27686_21_gram228_checked : box27686_21_gram228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram226_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram228_run box27686_21_gram228_left_eq box27686_21_gram228_right_eq box27686_21_gram229_checked box27686_21_gram236_checked

def box27686_21_gram226 : Tree 12 := .split 2 0x75a39173 1 7 (-139263774643869) box27686_21_gram227 box27686_21_gram228
private theorem box27686_21_gram226_checked : box27686_21_gram226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram212_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram226_run box27686_21_gram226_left_eq box27686_21_gram226_right_eq box27686_21_gram227_checked box27686_21_gram228_checked

def box27686_21_gram212 : Tree 12 := .split 6 0x437575a354a1a451a351a931 3 7 (-5726427362695) box27686_21_gram213 box27686_21_gram226
theorem box27686_21_gram212_checked : box27686_21_gram212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram146_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram212_run box27686_21_gram212_left_eq box27686_21_gram212_right_eq box27686_21_gram213_checked box27686_21_gram226_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
