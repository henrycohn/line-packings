module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_19_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram138_right.bind (run row27686Orientation.signs 3 0x75a3a351a931))).map Grid.toRows)
private def box27686_19_gram210_run0 : Option (Grid 12) := box27686_19_gram210_run0Rows.map Grid.ofRows
private theorem box27686_19_gram210_run0_eq : (box27686_19_gram138_right.bind (run row27686Orientation.signs 3 0x75a3a351a931)) = box27686_19_gram210_run0 := by decide +kernel

private theorem box27686_19_gram210_run : box27686_19_gram138_right.bind (run row27686Orientation.signs 3 0x75a3a351a931) = box27686_19_gram210_run0 :=
  box27686_19_gram210_run0_eq

private def box27686_19_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram210_run0 0 0 1 7 (-161577011761073) false).map Grid.toRows)
private def box27686_19_gram210_left : Option (Grid 12) := box27686_19_gram210_leftRows.map Grid.ofRows
private theorem box27686_19_gram210_left_eq : splitChild? row27686Orientation.signs box27686_19_gram210_run0 0 0 1 7 (-161577011761073) false = box27686_19_gram210_left := by decide +kernel

private def box27686_19_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram210_run0 0 0 1 7 (-161577011761073) true).map Grid.toRows)
private def box27686_19_gram210_right : Option (Grid 12) := box27686_19_gram210_rightRows.map Grid.ofRows
private theorem box27686_19_gram210_right_eq : splitChild? row27686Orientation.signs box27686_19_gram210_run0 0 0 1 7 (-161577011761073) true = box27686_19_gram210_right := by decide +kernel

private def box27686_19_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram210_left.bind (run row27686Orientation.signs 32 0xa19771a5a1757194917497a375a3a9839173a351735175319740713071a5a375a17575a390735371a351703140319870a9409740713053a7a475437587a380a3a0735471735170517531))).map Grid.toRows)
private def box27686_19_gram211_run0 : Option (Grid 12) := box27686_19_gram211_run0Rows.map Grid.ofRows
private theorem box27686_19_gram211_run0_eq : (box27686_19_gram210_left.bind (run row27686Orientation.signs 32 0xa19771a5a1757194917497a375a3a9839173a351735175319740713071a5a375a17575a390735371a351703140319870a9409740713053a7a475437587a380a3a0735471735170517531)) = box27686_19_gram211_run0 := by decide +kernel

private def box27686_19_gram211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram211_run0.bind (run row27686Orientation.signs 5 0xa19771a5a17571949174))).map Grid.toRows)
private def box27686_19_gram211_run32 : Option (Grid 12) := box27686_19_gram211_run32Rows.map Grid.ofRows
private theorem box27686_19_gram211_run32_eq : (box27686_19_gram211_run0.bind (run row27686Orientation.signs 5 0xa19771a5a17571949174)) = box27686_19_gram211_run32 := by decide +kernel

private theorem box27686_19_gram211_run : box27686_19_gram210_left.bind (run row27686Orientation.signs 37 0xa19771a5a1757194917497a375a3a9839173a351735175319740713071a5a375a17575a390735371a351703140319870a9409740713053a7a475437587a380a3a0735471735170517531) = box27686_19_gram211_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xa19771a5a1757194917497a375a3a9839173a351735175319740713071a5a375a17575a390735371a351703140319870a9409740713053a7a475437587a380a3a0735471735170517531 box27686_19_gram211_run0_eq (box27686_19_gram211_run32_eq)

def box27686_19_gram211 : Tree 12 := .close 37 0xa19771a5a1757194917497a375a3a9839173a351735175319740713071a5a375a17575a390735371a351703140319870a9409740713053a7a475437587a380a3a0735471735170517531
private theorem box27686_19_gram211_checked : box27686_19_gram211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram210_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram211_run (by decide +kernel)

private def box27686_19_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram210_right.bind (run row27686Orientation.signs 2 0x43755471))).map Grid.toRows)
private def box27686_19_gram212_run0 : Option (Grid 12) := box27686_19_gram212_run0Rows.map Grid.ofRows
private theorem box27686_19_gram212_run0_eq : (box27686_19_gram210_right.bind (run row27686Orientation.signs 2 0x43755471)) = box27686_19_gram212_run0 := by decide +kernel

private theorem box27686_19_gram212_run : box27686_19_gram210_right.bind (run row27686Orientation.signs 2 0x43755471) = box27686_19_gram212_run0 :=
  box27686_19_gram212_run0_eq

private def box27686_19_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram212_run0 0 0 3 7 (-6617968113910) false).map Grid.toRows)
private def box27686_19_gram212_left : Option (Grid 12) := box27686_19_gram212_leftRows.map Grid.ofRows
private theorem box27686_19_gram212_left_eq : splitChild? row27686Orientation.signs box27686_19_gram212_run0 0 0 3 7 (-6617968113910) false = box27686_19_gram212_left := by decide +kernel

private def box27686_19_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram212_run0 0 0 3 7 (-6617968113910) true).map Grid.toRows)
private def box27686_19_gram212_right : Option (Grid 12) := box27686_19_gram212_rightRows.map Grid.ofRows
private theorem box27686_19_gram212_right_eq : splitChild? row27686Orientation.signs box27686_19_gram212_run0 0 0 3 7 (-6617968113910) true = box27686_19_gram212_right := by decide +kernel

private theorem box27686_19_gram213_run : box27686_19_gram212_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram212_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram212_left

private def box27686_19_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram212_left 0 0 1 10 (184529626984456) false).map Grid.toRows)
private def box27686_19_gram213_left : Option (Grid 12) := box27686_19_gram213_leftRows.map Grid.ofRows
private theorem box27686_19_gram213_left_eq : splitChild? row27686Orientation.signs box27686_19_gram212_left 0 0 1 10 (184529626984456) false = box27686_19_gram213_left := by decide +kernel

private def box27686_19_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram212_left 0 0 1 10 (184529626984456) true).map Grid.toRows)
private def box27686_19_gram213_right : Option (Grid 12) := box27686_19_gram213_rightRows.map Grid.ofRows
private theorem box27686_19_gram213_right_eq : splitChild? row27686Orientation.signs box27686_19_gram212_left 0 0 1 10 (184529626984456) true = box27686_19_gram213_right := by decide +kernel

private def box27686_19_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram213_left.bind (run row27686Orientation.signs 4 0x87a380a3a451a031))).map Grid.toRows)
private def box27686_19_gram214_run0 : Option (Grid 12) := box27686_19_gram214_run0Rows.map Grid.ofRows
private theorem box27686_19_gram214_run0_eq : (box27686_19_gram213_left.bind (run row27686Orientation.signs 4 0x87a380a3a451a031)) = box27686_19_gram214_run0 := by decide +kernel

private theorem box27686_19_gram214_run : box27686_19_gram213_left.bind (run row27686Orientation.signs 4 0x87a380a3a451a031) = box27686_19_gram214_run0 :=
  box27686_19_gram214_run0_eq

private def box27686_19_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram214_run0 0 0 1 7 (-138624396537689) false).map Grid.toRows)
private def box27686_19_gram214_left : Option (Grid 12) := box27686_19_gram214_leftRows.map Grid.ofRows
private theorem box27686_19_gram214_left_eq : splitChild? row27686Orientation.signs box27686_19_gram214_run0 0 0 1 7 (-138624396537689) false = box27686_19_gram214_left := by decide +kernel

private def box27686_19_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram214_run0 0 0 1 7 (-138624396537689) true).map Grid.toRows)
private def box27686_19_gram214_right : Option (Grid 12) := box27686_19_gram214_rightRows.map Grid.ofRows
private theorem box27686_19_gram214_right_eq : splitChild? row27686Orientation.signs box27686_19_gram214_run0 0 0 1 7 (-138624396537689) true = box27686_19_gram214_right := by decide +kernel

private def box27686_19_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram214_left.bind (run row27686Orientation.signs 16 0x984084a787a380a3879384939073a341a041403198709740a471437197417031))).map Grid.toRows)
private def box27686_19_gram215_run0 : Option (Grid 12) := box27686_19_gram215_run0Rows.map Grid.ofRows
private theorem box27686_19_gram215_run0_eq : (box27686_19_gram214_left.bind (run row27686Orientation.signs 16 0x984084a787a380a3879384939073a341a041403198709740a471437197417031)) = box27686_19_gram215_run0 := by decide +kernel

private theorem box27686_19_gram215_run : box27686_19_gram214_left.bind (run row27686Orientation.signs 16 0x984084a787a380a3879384939073a341a041403198709740a471437197417031) = box27686_19_gram215_run0 :=
  box27686_19_gram215_run0_eq

private def box27686_19_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram215_run0 0 0 3 7 (-18512424242896) false).map Grid.toRows)
private def box27686_19_gram215_left : Option (Grid 12) := box27686_19_gram215_leftRows.map Grid.ofRows
private theorem box27686_19_gram215_left_eq : splitChild? row27686Orientation.signs box27686_19_gram215_run0 0 0 3 7 (-18512424242896) false = box27686_19_gram215_left := by decide +kernel

private def box27686_19_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram215_run0 0 0 3 7 (-18512424242896) true).map Grid.toRows)
private def box27686_19_gram215_right : Option (Grid 12) := box27686_19_gram215_rightRows.map Grid.ofRows
private theorem box27686_19_gram215_right_eq : splitChild? row27686Orientation.signs box27686_19_gram215_run0 0 0 3 7 (-18512424242896) true = box27686_19_gram215_right := by decide +kernel

private def box27686_19_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram215_left.bind (run row27686Orientation.signs 15 0x73a9a9b8a973ba81b198b193a983978398739740b39887a3987391737031))).map Grid.toRows)
private def box27686_19_gram216_run0 : Option (Grid 12) := box27686_19_gram216_run0Rows.map Grid.ofRows
private theorem box27686_19_gram216_run0_eq : (box27686_19_gram215_left.bind (run row27686Orientation.signs 15 0x73a9a9b8a973ba81b198b193a983978398739740b39887a3987391737031)) = box27686_19_gram216_run0 := by decide +kernel

private theorem box27686_19_gram216_run : box27686_19_gram215_left.bind (run row27686Orientation.signs 15 0x73a9a9b8a973ba81b198b193a983978398739740b39887a3987391737031) = box27686_19_gram216_run0 :=
  box27686_19_gram216_run0_eq

def box27686_19_gram216 : Tree 12 := .close 15 0x73a9a9b8a973ba81b198b193a983978398739740b39887a3987391737031
private theorem box27686_19_gram216_checked : box27686_19_gram216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram215_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram216_run (by decide +kernel)

private def box27686_19_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram215_right.bind (run row27686Orientation.signs 31 0xb793b753b3a9a9b8b7a8b37575a3a973b573ba81b781a351b7a8b1988793b193ba83a98398735371a3519740b39887a375a3987391739073537175317031))).map Grid.toRows)
private def box27686_19_gram217_run0 : Option (Grid 12) := box27686_19_gram217_run0Rows.map Grid.ofRows
private theorem box27686_19_gram217_run0_eq : (box27686_19_gram215_right.bind (run row27686Orientation.signs 31 0xb793b753b3a9a9b8b7a8b37575a3a973b573ba81b781a351b7a8b1988793b193ba83a98398735371a3519740b39887a375a3987391739073537175317031)) = box27686_19_gram217_run0 := by decide +kernel

private theorem box27686_19_gram217_run : box27686_19_gram215_right.bind (run row27686Orientation.signs 31 0xb793b753b3a9a9b8b7a8b37575a3a973b573ba81b781a351b7a8b1988793b193ba83a98398735371a3519740b39887a375a3987391739073537175317031) = box27686_19_gram217_run0 :=
  box27686_19_gram217_run0_eq

def box27686_19_gram217 : Tree 12 := .close 31 0xb793b753b3a9a9b8b7a8b37575a3a973b573ba81b781a351b7a8b1988793b193ba83a98398735371a3519740b39887a375a3987391739073537175317031
private theorem box27686_19_gram217_checked : box27686_19_gram217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram215_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram217_run (by decide +kernel)

def box27686_19_gram215 : Tree 12 := .split 16 0x984084a787a380a3879384939073a341a041403198709740a471437197417031 3 7 (-18512424242896) box27686_19_gram216 box27686_19_gram217
private theorem box27686_19_gram215_checked : box27686_19_gram215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram214_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram215_run box27686_19_gram215_left_eq box27686_19_gram215_right_eq box27686_19_gram216_checked box27686_19_gram217_checked

private def box27686_19_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram214_right.bind (run row27686Orientation.signs 15 0x984084938471a940981084a787a39741a3414031914387a175a1a4714371))).map Grid.toRows)
private def box27686_19_gram218_run0 : Option (Grid 12) := box27686_19_gram218_run0Rows.map Grid.ofRows
private theorem box27686_19_gram218_run0_eq : (box27686_19_gram214_right.bind (run row27686Orientation.signs 15 0x984084938471a940981084a787a39741a3414031914387a175a1a4714371)) = box27686_19_gram218_run0 := by decide +kernel

private theorem box27686_19_gram218_run : box27686_19_gram214_right.bind (run row27686Orientation.signs 15 0x984084938471a940981084a787a39741a3414031914387a175a1a4714371) = box27686_19_gram218_run0 :=
  box27686_19_gram218_run0_eq

private def box27686_19_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram218_run0 0 0 3 7 (-18512424242896) false).map Grid.toRows)
private def box27686_19_gram218_left : Option (Grid 12) := box27686_19_gram218_leftRows.map Grid.ofRows
private theorem box27686_19_gram218_left_eq : splitChild? row27686Orientation.signs box27686_19_gram218_run0 0 0 3 7 (-18512424242896) false = box27686_19_gram218_left := by decide +kernel

private def box27686_19_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram218_run0 0 0 3 7 (-18512424242896) true).map Grid.toRows)
private def box27686_19_gram218_right : Option (Grid 12) := box27686_19_gram218_rightRows.map Grid.ofRows
private theorem box27686_19_gram218_right_eq : splitChild? row27686Orientation.signs box27686_19_gram218_run0 0 0 3 7 (-18512424242896) true = box27686_19_gram218_right := by decide +kernel

private def box27686_19_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram218_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b27352733270b7a8ba98b39752b6b375b265709497a387a3b783a973b573ba81a341a490b3a9a9b8b7a8b1988793b7839083a973987391738091ba819740b19880a38793b1939140b39887a39873527391739073a341a03140313270974087a3a07343717031))).map Grid.toRows)
private def box27686_19_gram219_run0 : Option (Grid 12) := box27686_19_gram219_run0Rows.map Grid.ofRows
private theorem box27686_19_gram219_run0_eq : (box27686_19_gram218_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b27352733270b7a8ba98b39752b6b375b265709497a387a3b783a973b573ba81a341a490b3a9a9b8b7a8b1988793b7839083a973987391738091ba819740b19880a38793b1939140b39887a39873527391739073a341a03140313270974087a3a07343717031)) = box27686_19_gram219_run0 := by decide +kernel

private def box27686_19_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram219_run0.bind (run row27686Orientation.signs 22 0x52b6b265b573b27352733270b7a8ba98b39752b6b375b265709497a387a3b783a973b573ba81a341a490b3a9))).map Grid.toRows)
private def box27686_19_gram219_run32 : Option (Grid 12) := box27686_19_gram219_run32Rows.map Grid.ofRows
private theorem box27686_19_gram219_run32_eq : (box27686_19_gram219_run0.bind (run row27686Orientation.signs 22 0x52b6b265b573b27352733270b7a8ba98b39752b6b375b265709497a387a3b783a973b573ba81a341a490b3a9)) = box27686_19_gram219_run32 := by decide +kernel

private theorem box27686_19_gram219_run : box27686_19_gram218_left.bind (run row27686Orientation.signs 54 0x52b6b265b573b27352733270b7a8ba98b39752b6b375b265709497a387a3b783a973b573ba81a341a490b3a9a9b8b7a8b1988793b7839083a973987391738091ba819740b19880a38793b1939140b39887a39873527391739073a341a03140313270974087a3a07343717031) = box27686_19_gram219_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x52b6b265b573b27352733270b7a8ba98b39752b6b375b265709497a387a3b783a973b573ba81a341a490b3a9a9b8b7a8b1988793b7839083a973987391738091ba819740b19880a38793b1939140b39887a39873527391739073a341a03140313270974087a3a07343717031 box27686_19_gram219_run0_eq (box27686_19_gram219_run32_eq)

def box27686_19_gram219 : Tree 12 := .close 54 0x52b6b265b573b27352733270b7a8ba98b39752b6b375b265709497a387a3b783a973b573ba81a341a490b3a9a9b8b7a8b1988793b7839083a973987391738091ba819740b19880a38793b1939140b39887a39873527391739073a341a03140313270974087a3a07343717031
private theorem box27686_19_gram219_checked : box27686_19_gram219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram218_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram219_run (by decide +kernel)

private def box27686_19_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram218_right.bind (run row27686Orientation.signs 6 0xb193b3989873917397407031))).map Grid.toRows)
private def box27686_19_gram220_run0 : Option (Grid 12) := box27686_19_gram220_run0Rows.map Grid.ofRows
private theorem box27686_19_gram220_run0_eq : (box27686_19_gram218_right.bind (run row27686Orientation.signs 6 0xb193b3989873917397407031)) = box27686_19_gram220_run0 := by decide +kernel

private theorem box27686_19_gram220_run : box27686_19_gram218_right.bind (run row27686Orientation.signs 6 0xb193b3989873917397407031) = box27686_19_gram220_run0 :=
  box27686_19_gram220_run0_eq

private def box27686_19_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram220_run0 0 0 1 7 (-127148088925997) false).map Grid.toRows)
private def box27686_19_gram220_left : Option (Grid 12) := box27686_19_gram220_leftRows.map Grid.ofRows
private theorem box27686_19_gram220_left_eq : splitChild? row27686Orientation.signs box27686_19_gram220_run0 0 0 1 7 (-127148088925997) false = box27686_19_gram220_left := by decide +kernel

private def box27686_19_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram220_run0 0 0 1 7 (-127148088925997) true).map Grid.toRows)
private def box27686_19_gram220_right : Option (Grid 12) := box27686_19_gram220_rightRows.map Grid.ofRows
private theorem box27686_19_gram220_right_eq : splitChild? row27686Orientation.signs box27686_19_gram220_run0 0 0 1 7 (-127148088925997) true = box27686_19_gram220_right := by decide +kernel

private def box27686_19_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram220_left.bind (run row27686Orientation.signs 25 0xb973b753b3a9a9b8b7a8ba98b375ba81b781b7a8b19881a775a387939783a97398739173ba81974087a39073a37153717031))).map Grid.toRows)
private def box27686_19_gram221_run0 : Option (Grid 12) := box27686_19_gram221_run0Rows.map Grid.ofRows
private theorem box27686_19_gram221_run0_eq : (box27686_19_gram220_left.bind (run row27686Orientation.signs 25 0xb973b753b3a9a9b8b7a8ba98b375ba81b781b7a8b19881a775a387939783a97398739173ba81974087a39073a37153717031)) = box27686_19_gram221_run0 := by decide +kernel

private theorem box27686_19_gram221_run : box27686_19_gram220_left.bind (run row27686Orientation.signs 25 0xb973b753b3a9a9b8b7a8ba98b375ba81b781b7a8b19881a775a387939783a97398739173ba81974087a39073a37153717031) = box27686_19_gram221_run0 :=
  box27686_19_gram221_run0_eq

def box27686_19_gram221 : Tree 12 := .close 25 0xb973b753b3a9a9b8b7a8ba98b375ba81b781b7a8b19881a775a387939783a97398739173ba81974087a39073a37153717031
private theorem box27686_19_gram221_checked : box27686_19_gram221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram220_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram221_run (by decide +kernel)

private def box27686_19_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram220_right.bind (run row27686Orientation.signs 31 0xb265b573b2735273b753b3a9a9b8b7a852b6b2a3a973b573ba81b7819740b7a8b398b1988793b1939873a2739173907375a1ba813270974087a3a3717031))).map Grid.toRows)
private def box27686_19_gram222_run0 : Option (Grid 12) := box27686_19_gram222_run0Rows.map Grid.ofRows
private theorem box27686_19_gram222_run0_eq : (box27686_19_gram220_right.bind (run row27686Orientation.signs 31 0xb265b573b2735273b753b3a9a9b8b7a852b6b2a3a973b573ba81b7819740b7a8b398b1988793b1939873a2739173907375a1ba813270974087a3a3717031)) = box27686_19_gram222_run0 := by decide +kernel

private theorem box27686_19_gram222_run : box27686_19_gram220_right.bind (run row27686Orientation.signs 31 0xb265b573b2735273b753b3a9a9b8b7a852b6b2a3a973b573ba81b7819740b7a8b398b1988793b1939873a2739173907375a1ba813270974087a3a3717031) = box27686_19_gram222_run0 :=
  box27686_19_gram222_run0_eq

def box27686_19_gram222 : Tree 12 := .close 31 0xb265b573b2735273b753b3a9a9b8b7a852b6b2a3a973b573ba81b7819740b7a8b398b1988793b1939873a2739173907375a1ba813270974087a3a3717031
private theorem box27686_19_gram222_checked : box27686_19_gram222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram220_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram222_run (by decide +kernel)

def box27686_19_gram220 : Tree 12 := .split 6 0xb193b3989873917397407031 1 7 (-127148088925997) box27686_19_gram221 box27686_19_gram222
private theorem box27686_19_gram220_checked : box27686_19_gram220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram218_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram220_run box27686_19_gram220_left_eq box27686_19_gram220_right_eq box27686_19_gram221_checked box27686_19_gram222_checked

def box27686_19_gram218 : Tree 12 := .split 15 0x984084938471a940981084a787a39741a3414031914387a175a1a4714371 3 7 (-18512424242896) box27686_19_gram219 box27686_19_gram220
private theorem box27686_19_gram218_checked : box27686_19_gram218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram214_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram218_run box27686_19_gram218_left_eq box27686_19_gram218_right_eq box27686_19_gram219_checked box27686_19_gram220_checked

def box27686_19_gram214 : Tree 12 := .split 4 0x87a380a3a451a031 1 7 (-138624396537689) box27686_19_gram215 box27686_19_gram218
private theorem box27686_19_gram214_checked : box27686_19_gram214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram213_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram214_run box27686_19_gram214_left_eq box27686_19_gram214_right_eq box27686_19_gram215_checked box27686_19_gram218_checked

private def box27686_19_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram213_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_19_gram223_run0 : Option (Grid 12) := box27686_19_gram223_run0Rows.map Grid.ofRows
private theorem box27686_19_gram223_run0_eq : (box27686_19_gram213_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_19_gram223_run0 := by decide +kernel

private theorem box27686_19_gram223_run : box27686_19_gram213_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_19_gram223_run0 :=
  box27686_19_gram223_run0_eq

def box27686_19_gram223 : Tree 12 := .close 1 0xa031
private theorem box27686_19_gram223_checked : box27686_19_gram223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram213_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram223_run (by decide +kernel)

def box27686_19_gram213 : Tree 12 := .split 0 0x0 1 10 (184529626984456) box27686_19_gram214 box27686_19_gram223
private theorem box27686_19_gram213_checked : box27686_19_gram213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram212_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram213_run box27686_19_gram213_left_eq box27686_19_gram213_right_eq box27686_19_gram214_checked box27686_19_gram223_checked

private def box27686_19_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram212_right.bind (run row27686Orientation.signs 3 0x917350737031))).map Grid.toRows)
private def box27686_19_gram224_run0 : Option (Grid 12) := box27686_19_gram224_run0Rows.map Grid.ofRows
private theorem box27686_19_gram224_run0_eq : (box27686_19_gram212_right.bind (run row27686Orientation.signs 3 0x917350737031)) = box27686_19_gram224_run0 := by decide +kernel

private theorem box27686_19_gram224_run : box27686_19_gram212_right.bind (run row27686Orientation.signs 3 0x917350737031) = box27686_19_gram224_run0 :=
  box27686_19_gram224_run0_eq

private def box27686_19_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram224_run0 0 0 1 10 (184529626984456) false).map Grid.toRows)
private def box27686_19_gram224_left : Option (Grid 12) := box27686_19_gram224_leftRows.map Grid.ofRows
private theorem box27686_19_gram224_left_eq : splitChild? row27686Orientation.signs box27686_19_gram224_run0 0 0 1 10 (184529626984456) false = box27686_19_gram224_left := by decide +kernel

private def box27686_19_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram224_run0 0 0 1 10 (184529626984456) true).map Grid.toRows)
private def box27686_19_gram224_right : Option (Grid 12) := box27686_19_gram224_rightRows.map Grid.ofRows
private theorem box27686_19_gram224_right_eq : splitChild? row27686Orientation.signs box27686_19_gram224_run0 0 0 1 10 (184529626984456) true = box27686_19_gram224_right := by decide +kernel

private def box27686_19_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram224_left.bind (run row27686Orientation.signs 3 0x75a39541a051))).map Grid.toRows)
private def box27686_19_gram225_run0 : Option (Grid 12) := box27686_19_gram225_run0Rows.map Grid.ofRows
private theorem box27686_19_gram225_run0_eq : (box27686_19_gram224_left.bind (run row27686Orientation.signs 3 0x75a39541a051)) = box27686_19_gram225_run0 := by decide +kernel

private theorem box27686_19_gram225_run : box27686_19_gram224_left.bind (run row27686Orientation.signs 3 0x75a39541a051) = box27686_19_gram225_run0 :=
  box27686_19_gram225_run0_eq

private def box27686_19_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram225_run0 0 0 1 7 (-138624396537689) false).map Grid.toRows)
private def box27686_19_gram225_left : Option (Grid 12) := box27686_19_gram225_leftRows.map Grid.ofRows
private theorem box27686_19_gram225_left_eq : splitChild? row27686Orientation.signs box27686_19_gram225_run0 0 0 1 7 (-138624396537689) false = box27686_19_gram225_left := by decide +kernel

private def box27686_19_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram225_run0 0 0 1 7 (-138624396537689) true).map Grid.toRows)
private def box27686_19_gram225_right : Option (Grid 12) := box27686_19_gram225_rightRows.map Grid.ofRows
private theorem box27686_19_gram225_right_eq : splitChild? row27686Orientation.signs box27686_19_gram225_run0 0 0 1 7 (-138624396537689) true = box27686_19_gram225_right := by decide +kernel

private def box27686_19_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram225_left.bind (run row27686Orientation.signs 24 0x917497a3a98398739173a351a37597a387a38793a98353717351a37598a375a3a351a9409740a4715371974175317031))).map Grid.toRows)
private def box27686_19_gram226_run0 : Option (Grid 12) := box27686_19_gram226_run0Rows.map Grid.ofRows
private theorem box27686_19_gram226_run0_eq : (box27686_19_gram225_left.bind (run row27686Orientation.signs 24 0x917497a3a98398739173a351a37597a387a38793a98353717351a37598a375a3a351a9409740a4715371974175317031)) = box27686_19_gram226_run0 := by decide +kernel

private theorem box27686_19_gram226_run : box27686_19_gram225_left.bind (run row27686Orientation.signs 24 0x917497a3a98398739173a351a37597a387a38793a98353717351a37598a375a3a351a9409740a4715371974175317031) = box27686_19_gram226_run0 :=
  box27686_19_gram226_run0_eq

def box27686_19_gram226 : Tree 12 := .close 24 0x917497a3a98398739173a351a37597a387a38793a98353717351a37598a375a3a351a9409740a4715371974175317031
private theorem box27686_19_gram226_checked : box27686_19_gram226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram225_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram226_run (by decide +kernel)

private def box27686_19_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram225_right.bind (run row27686Orientation.signs 15 0x849380a3a031974084a798a387a3a3414031a94087a1a471437197417031))).map Grid.toRows)
private def box27686_19_gram227_run0 : Option (Grid 12) := box27686_19_gram227_run0Rows.map Grid.ofRows
private theorem box27686_19_gram227_run0_eq : (box27686_19_gram225_right.bind (run row27686Orientation.signs 15 0x849380a3a031974084a798a387a3a3414031a94087a1a471437197417031)) = box27686_19_gram227_run0 := by decide +kernel

private theorem box27686_19_gram227_run : box27686_19_gram225_right.bind (run row27686Orientation.signs 15 0x849380a3a031974084a798a387a3a3414031a94087a1a471437197417031) = box27686_19_gram227_run0 :=
  box27686_19_gram227_run0_eq

private def box27686_19_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram227_run0 0 0 3 7 (5276488015076) false).map Grid.toRows)
private def box27686_19_gram227_left : Option (Grid 12) := box27686_19_gram227_leftRows.map Grid.ofRows
private theorem box27686_19_gram227_left_eq : splitChild? row27686Orientation.signs box27686_19_gram227_run0 0 0 3 7 (5276488015076) false = box27686_19_gram227_left := by decide +kernel

private def box27686_19_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram227_run0 0 0 3 7 (5276488015076) true).map Grid.toRows)
private def box27686_19_gram227_right : Option (Grid 12) := box27686_19_gram227_rightRows.map Grid.ofRows
private theorem box27686_19_gram227_right_eq : splitChild? row27686Orientation.signs box27686_19_gram227_run0 0 0 3 7 (5276488015076) true = box27686_19_gram227_right := by decide +kernel

private def box27686_19_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram227_left.bind (run row27686Orientation.signs 20 0xb783b398879398739840847184a78793849340319840974084a787a375a384939073437170319840))).map Grid.toRows)
private def box27686_19_gram228_run0 : Option (Grid 12) := box27686_19_gram228_run0Rows.map Grid.ofRows
private theorem box27686_19_gram228_run0_eq : (box27686_19_gram227_left.bind (run row27686Orientation.signs 20 0xb783b398879398739840847184a78793849340319840974084a787a375a384939073437170319840)) = box27686_19_gram228_run0 := by decide +kernel

private theorem box27686_19_gram228_run : box27686_19_gram227_left.bind (run row27686Orientation.signs 20 0xb783b398879398739840847184a78793849340319840974084a787a375a384939073437170319840) = box27686_19_gram228_run0 :=
  box27686_19_gram228_run0_eq

private def box27686_19_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram228_run0 0 0 1 7 (-127148088925997) false).map Grid.toRows)
private def box27686_19_gram228_left : Option (Grid 12) := box27686_19_gram228_leftRows.map Grid.ofRows
private theorem box27686_19_gram228_left_eq : splitChild? row27686Orientation.signs box27686_19_gram228_run0 0 0 1 7 (-127148088925997) false = box27686_19_gram228_left := by decide +kernel

private def box27686_19_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram228_run0 0 0 1 7 (-127148088925997) true).map Grid.toRows)
private def box27686_19_gram228_right : Option (Grid 12) := box27686_19_gram228_rightRows.map Grid.ofRows
private theorem box27686_19_gram228_right_eq : splitChild? row27686Orientation.signs box27686_19_gram228_run0 0 0 1 7 (-127148088925997) true = box27686_19_gram228_right := by decide +kernel

private def box27686_19_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram228_left.bind (run row27686Orientation.signs 32 0x43b9b4858475b375b783857387535471537185b9b3a9a9b895b8b7a8b59887a375a3ba83a9739873b573957385738571a3519740b7a8b39875a38793987390735371a3514031974087a375a384939073a3715371437175317031))).map Grid.toRows)
private def box27686_19_gram229_run0 : Option (Grid 12) := box27686_19_gram229_run0Rows.map Grid.ofRows
private theorem box27686_19_gram229_run0_eq : (box27686_19_gram228_left.bind (run row27686Orientation.signs 32 0x43b9b4858475b375b783857387535471537185b9b3a9a9b895b8b7a8b59887a375a3ba83a9739873b573957385738571a3519740b7a8b39875a38793987390735371a3514031974087a375a384939073a3715371437175317031)) = box27686_19_gram229_run0 := by decide +kernel

private def box27686_19_gram229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram229_run0.bind (run row27686Orientation.signs 13 0x43b9b4858475b375b783857387535471537185b9b3a9a9b895b8))).map Grid.toRows)
private def box27686_19_gram229_run32 : Option (Grid 12) := box27686_19_gram229_run32Rows.map Grid.ofRows
private theorem box27686_19_gram229_run32_eq : (box27686_19_gram229_run0.bind (run row27686Orientation.signs 13 0x43b9b4858475b375b783857387535471537185b9b3a9a9b895b8)) = box27686_19_gram229_run32 := by decide +kernel

private theorem box27686_19_gram229_run : box27686_19_gram228_left.bind (run row27686Orientation.signs 45 0x43b9b4858475b375b783857387535471537185b9b3a9a9b895b8b7a8b59887a375a3ba83a9739873b573957385738571a3519740b7a8b39875a38793987390735371a3514031974087a375a384939073a3715371437175317031) = box27686_19_gram229_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x43b9b4858475b375b783857387535471537185b9b3a9a9b895b8b7a8b59887a375a3ba83a9739873b573957385738571a3519740b7a8b39875a38793987390735371a3514031974087a375a384939073a3715371437175317031 box27686_19_gram229_run0_eq (box27686_19_gram229_run32_eq)

def box27686_19_gram229 : Tree 12 := .close 45 0x43b9b4858475b375b783857387535471537185b9b3a9a9b895b8b7a8b59887a375a3ba83a9739873b573957385738571a3519740b7a8b39875a38793987390735371a3514031974087a375a384939073a3715371437175317031
private theorem box27686_19_gram229_checked : box27686_19_gram229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram228_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram229_run (by decide +kernel)

private def box27686_19_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram228_right.bind (run row27686Orientation.signs 26 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193a9735273917381739740b398987340313270974087a3a37143717031))).map Grid.toRows)
private def box27686_19_gram230_run0 : Option (Grid 12) := box27686_19_gram230_run0Rows.map Grid.ofRows
private theorem box27686_19_gram230_run0_eq : (box27686_19_gram228_right.bind (run row27686Orientation.signs 26 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193a9735273917381739740b398987340313270974087a3a37143717031)) = box27686_19_gram230_run0 := by decide +kernel

private theorem box27686_19_gram230_run : box27686_19_gram228_right.bind (run row27686Orientation.signs 26 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193a9735273917381739740b398987340313270974087a3a37143717031) = box27686_19_gram230_run0 :=
  box27686_19_gram230_run0_eq

def box27686_19_gram230 : Tree 12 := .close 26 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193a9735273917381739740b398987340313270974087a3a37143717031
private theorem box27686_19_gram230_checked : box27686_19_gram230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram228_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram230_run (by decide +kernel)

def box27686_19_gram228 : Tree 12 := .split 20 0xb783b398879398739840847184a78793849340319840974084a787a375a384939073437170319840 1 7 (-127148088925997) box27686_19_gram229 box27686_19_gram230
private theorem box27686_19_gram228_checked : box27686_19_gram228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram227_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram228_run box27686_19_gram228_left_eq box27686_19_gram228_right_eq box27686_19_gram229_checked box27686_19_gram230_checked

private def box27686_19_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram227_right.bind (run row27686Orientation.signs 26 0x75a38793a351984084a787938493807353719840974084a787a375a387938493a34140319840974084a787a39073807343717031))).map Grid.toRows)
private def box27686_19_gram231_run0 : Option (Grid 12) := box27686_19_gram231_run0Rows.map Grid.ofRows
private theorem box27686_19_gram231_run0_eq : (box27686_19_gram227_right.bind (run row27686Orientation.signs 26 0x75a38793a351984084a787938493807353719840974084a787a375a387938493a34140319840974084a787a39073807343717031)) = box27686_19_gram231_run0 := by decide +kernel

private theorem box27686_19_gram231_run : box27686_19_gram227_right.bind (run row27686Orientation.signs 26 0x75a38793a351984084a787938493807353719840974084a787a375a387938493a34140319840974084a787a39073807343717031) = box27686_19_gram231_run0 :=
  box27686_19_gram231_run0_eq

private def box27686_19_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram231_run0 0 0 1 7 (-127148088925997) false).map Grid.toRows)
private def box27686_19_gram231_left : Option (Grid 12) := box27686_19_gram231_leftRows.map Grid.ofRows
private theorem box27686_19_gram231_left_eq : splitChild? row27686Orientation.signs box27686_19_gram231_run0 0 0 1 7 (-127148088925997) false = box27686_19_gram231_left := by decide +kernel

private def box27686_19_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram231_run0 0 0 1 7 (-127148088925997) true).map Grid.toRows)
private def box27686_19_gram231_right : Option (Grid 12) := box27686_19_gram231_rightRows.map Grid.ofRows
private theorem box27686_19_gram231_right_eq : splitChild? row27686Orientation.signs box27686_19_gram231_run0 0 0 1 7 (-127148088925997) true = box27686_19_gram231_right := by decide +kernel

private def box27686_19_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram231_left.bind (run row27686Orientation.signs 32 0x95b8b59895a785a797a387a38793a98398739573857353717351a9409740a375705487a375a3879398739073a351503140319740907354715371437175317031))).map Grid.toRows)
private def box27686_19_gram232_run0 : Option (Grid 12) := box27686_19_gram232_run0Rows.map Grid.ofRows
private theorem box27686_19_gram232_run0_eq : (box27686_19_gram231_left.bind (run row27686Orientation.signs 32 0x95b8b59895a785a797a387a38793a98398739573857353717351a9409740a375705487a375a3879398739073a351503140319740907354715371437175317031)) = box27686_19_gram232_run0 := by decide +kernel

private theorem box27686_19_gram232_run : box27686_19_gram231_left.bind (run row27686Orientation.signs 32 0x95b8b59895a785a797a387a38793a98398739573857353717351a9409740a375705487a375a3879398739073a351503140319740907354715371437175317031) = box27686_19_gram232_run0 :=
  box27686_19_gram232_run0_eq

def box27686_19_gram232 : Tree 12 := .close 32 0x95b8b59895a785a797a387a38793a98398739573857353717351a9409740a375705487a375a3879398739073a351503140319740907354715371437175317031
private theorem box27686_19_gram232_checked : box27686_19_gram232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram231_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram232_run (by decide +kernel)

private def box27686_19_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram231_right.bind (run row27686Orientation.signs 32 0xb973b7539740b3a9a9b8b7a8b375b7a3b793a9739073ba81b198b375b193b7839173b7a8b39881a775a38793ba83987353719740b39887a375a39873a3414031974087a39073a471a37143717031))).map Grid.toRows)
private def box27686_19_gram233_run0 : Option (Grid 12) := box27686_19_gram233_run0Rows.map Grid.ofRows
private theorem box27686_19_gram233_run0_eq : (box27686_19_gram231_right.bind (run row27686Orientation.signs 32 0xb973b7539740b3a9a9b8b7a8b375b7a3b793a9739073ba81b198b375b193b7839173b7a8b39881a775a38793ba83987353719740b39887a375a39873a3414031974087a39073a471a37143717031)) = box27686_19_gram233_run0 := by decide +kernel

private def box27686_19_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram233_run0.bind (run row27686Orientation.signs 7 0xb973b7539740b3a9a9b8b7a8b375))).map Grid.toRows)
private def box27686_19_gram233_run32 : Option (Grid 12) := box27686_19_gram233_run32Rows.map Grid.ofRows
private theorem box27686_19_gram233_run32_eq : (box27686_19_gram233_run0.bind (run row27686Orientation.signs 7 0xb973b7539740b3a9a9b8b7a8b375)) = box27686_19_gram233_run32 := by decide +kernel

private theorem box27686_19_gram233_run : box27686_19_gram231_right.bind (run row27686Orientation.signs 39 0xb973b7539740b3a9a9b8b7a8b375b7a3b793a9739073ba81b198b375b193b7839173b7a8b39881a775a38793ba83987353719740b39887a375a39873a3414031974087a39073a471a37143717031) = box27686_19_gram233_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xb973b7539740b3a9a9b8b7a8b375b7a3b793a9739073ba81b198b375b193b7839173b7a8b39881a775a38793ba83987353719740b39887a375a39873a3414031974087a39073a471a37143717031 box27686_19_gram233_run0_eq (box27686_19_gram233_run32_eq)

def box27686_19_gram233 : Tree 12 := .close 39 0xb973b7539740b3a9a9b8b7a8b375b7a3b793a9739073ba81b198b375b193b7839173b7a8b39881a775a38793ba83987353719740b39887a375a39873a3414031974087a39073a471a37143717031
private theorem box27686_19_gram233_checked : box27686_19_gram233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram231_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram233_run (by decide +kernel)

def box27686_19_gram231 : Tree 12 := .split 26 0x75a38793a351984084a787938493807353719840974084a787a375a387938493a34140319840974084a787a39073807343717031 1 7 (-127148088925997) box27686_19_gram232 box27686_19_gram233
private theorem box27686_19_gram231_checked : box27686_19_gram231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram227_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram231_run box27686_19_gram231_left_eq box27686_19_gram231_right_eq box27686_19_gram232_checked box27686_19_gram233_checked

def box27686_19_gram227 : Tree 12 := .split 15 0x849380a3a031974084a798a387a3a3414031a94087a1a471437197417031 3 7 (5276488015076) box27686_19_gram228 box27686_19_gram231
private theorem box27686_19_gram227_checked : box27686_19_gram227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram225_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram227_run box27686_19_gram227_left_eq box27686_19_gram227_right_eq box27686_19_gram228_checked box27686_19_gram231_checked

def box27686_19_gram225 : Tree 12 := .split 3 0x75a39541a051 1 7 (-138624396537689) box27686_19_gram226 box27686_19_gram227
private theorem box27686_19_gram225_checked : box27686_19_gram225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram224_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram225_run box27686_19_gram225_left_eq box27686_19_gram225_right_eq box27686_19_gram226_checked box27686_19_gram227_checked

private def box27686_19_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram224_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_19_gram234_run0 : Option (Grid 12) := box27686_19_gram234_run0Rows.map Grid.ofRows
private theorem box27686_19_gram234_run0_eq : (box27686_19_gram224_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_19_gram234_run0 := by decide +kernel

private theorem box27686_19_gram234_run : box27686_19_gram224_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_19_gram234_run0 :=
  box27686_19_gram234_run0_eq

def box27686_19_gram234 : Tree 12 := .close 1 0xa031
private theorem box27686_19_gram234_checked : box27686_19_gram234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram224_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram234_run (by decide +kernel)

def box27686_19_gram224 : Tree 12 := .split 3 0x917350737031 1 10 (184529626984456) box27686_19_gram225 box27686_19_gram234
private theorem box27686_19_gram224_checked : box27686_19_gram224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram212_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram224_run box27686_19_gram224_left_eq box27686_19_gram224_right_eq box27686_19_gram225_checked box27686_19_gram234_checked

def box27686_19_gram212 : Tree 12 := .split 2 0x43755471 3 7 (-6617968113910) box27686_19_gram213 box27686_19_gram224
private theorem box27686_19_gram212_checked : box27686_19_gram212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram210_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram212_run box27686_19_gram212_left_eq box27686_19_gram212_right_eq box27686_19_gram213_checked box27686_19_gram224_checked

def box27686_19_gram210 : Tree 12 := .split 3 0x75a3a351a931 1 7 (-161577011761073) box27686_19_gram211 box27686_19_gram212
theorem box27686_19_gram210_checked : box27686_19_gram210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram138_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram210_run box27686_19_gram210_left_eq box27686_19_gram210_right_eq box27686_19_gram211_checked box27686_19_gram212_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
