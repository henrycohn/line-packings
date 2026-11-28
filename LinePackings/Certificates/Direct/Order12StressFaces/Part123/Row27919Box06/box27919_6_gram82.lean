module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box06.Bounds

/-! # Gram checks for row 27919 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_6_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram66_right.bind (run row27919Orientation.signs 3 0x857185415471))).map Grid.toRows)
private def box27919_6_gram82_run0 : Option (Grid 12) := box27919_6_gram82_run0Rows.map Grid.ofRows
private theorem box27919_6_gram82_run0_eq : (box27919_6_gram66_right.bind (run row27919Orientation.signs 3 0x857185415471)) = box27919_6_gram82_run0 := by decide +kernel

private theorem box27919_6_gram82_run : box27919_6_gram66_right.bind (run row27919Orientation.signs 3 0x857185415471) = box27919_6_gram82_run0 :=
  box27919_6_gram82_run0_eq

private def box27919_6_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram82_run0 0 0 3 7 (89930292986377) false).map Grid.toRows)
private def box27919_6_gram82_left : Option (Grid 12) := box27919_6_gram82_leftRows.map Grid.ofRows
private theorem box27919_6_gram82_left_eq : splitChild? row27919Orientation.signs box27919_6_gram82_run0 0 0 3 7 (89930292986377) false = box27919_6_gram82_left := by decide +kernel

private def box27919_6_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram82_run0 0 0 3 7 (89930292986377) true).map Grid.toRows)
private def box27919_6_gram82_right : Option (Grid 12) := box27919_6_gram82_rightRows.map Grid.ofRows
private theorem box27919_6_gram82_right_eq : splitChild? row27919Orientation.signs box27919_6_gram82_run0 0 0 3 7 (89930292986377) true = box27919_6_gram82_right := by decide +kernel

private theorem box27919_6_gram83_run : box27919_6_gram82_left.bind (run row27919Orientation.signs 0 0x0) = box27919_6_gram82_left :=
  run_from_zero row27919Orientation.signs 0 box27919_6_gram82_left

private def box27919_6_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram82_left 0 0 1 7 (-78285928836312) false).map Grid.toRows)
private def box27919_6_gram83_left : Option (Grid 12) := box27919_6_gram83_leftRows.map Grid.ofRows
private theorem box27919_6_gram83_left_eq : splitChild? row27919Orientation.signs box27919_6_gram82_left 0 0 1 7 (-78285928836312) false = box27919_6_gram83_left := by decide +kernel

private def box27919_6_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram82_left 0 0 1 7 (-78285928836312) true).map Grid.toRows)
private def box27919_6_gram83_right : Option (Grid 12) := box27919_6_gram83_rightRows.map Grid.ofRows
private theorem box27919_6_gram83_right_eq : splitChild? row27919Orientation.signs box27919_6_gram82_left 0 0 1 7 (-78285928836312) true = box27919_6_gram83_right := by decide +kernel

private def box27919_6_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram83_left.bind (run row27919Orientation.signs 5 0x98534375857354715371))).map Grid.toRows)
private def box27919_6_gram84_run0 : Option (Grid 12) := box27919_6_gram84_run0Rows.map Grid.ofRows
private theorem box27919_6_gram84_run0_eq : (box27919_6_gram83_left.bind (run row27919Orientation.signs 5 0x98534375857354715371)) = box27919_6_gram84_run0 := by decide +kernel

private theorem box27919_6_gram84_run : box27919_6_gram83_left.bind (run row27919Orientation.signs 5 0x98534375857354715371) = box27919_6_gram84_run0 :=
  box27919_6_gram84_run0_eq

private def box27919_6_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram84_run0 0 0 3 7 (78285928836310) false).map Grid.toRows)
private def box27919_6_gram84_left : Option (Grid 12) := box27919_6_gram84_leftRows.map Grid.ofRows
private theorem box27919_6_gram84_left_eq : splitChild? row27919Orientation.signs box27919_6_gram84_run0 0 0 3 7 (78285928836310) false = box27919_6_gram84_left := by decide +kernel

private def box27919_6_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram84_run0 0 0 3 7 (78285928836310) true).map Grid.toRows)
private def box27919_6_gram84_right : Option (Grid 12) := box27919_6_gram84_rightRows.map Grid.ofRows
private theorem box27919_6_gram84_right_eq : splitChild? row27919Orientation.signs box27919_6_gram84_run0 0 0 3 7 (78285928836310) true = box27919_6_gram84_right := by decide +kernel

private def box27919_6_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram84_left.bind (run row27919Orientation.signs 1 0x9783))).map Grid.toRows)
private def box27919_6_gram85_run0 : Option (Grid 12) := box27919_6_gram85_run0Rows.map Grid.ofRows
private theorem box27919_6_gram85_run0_eq : (box27919_6_gram84_left.bind (run row27919Orientation.signs 1 0x9783)) = box27919_6_gram85_run0 := by decide +kernel

private theorem box27919_6_gram85_run : box27919_6_gram84_left.bind (run row27919Orientation.signs 1 0x9783) = box27919_6_gram85_run0 :=
  box27919_6_gram85_run0_eq

private def box27919_6_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram85_run0 0 0 1 7 (-84108110911345) false).map Grid.toRows)
private def box27919_6_gram85_left : Option (Grid 12) := box27919_6_gram85_leftRows.map Grid.ofRows
private theorem box27919_6_gram85_left_eq : splitChild? row27919Orientation.signs box27919_6_gram85_run0 0 0 1 7 (-84108110911345) false = box27919_6_gram85_left := by decide +kernel

private def box27919_6_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram85_run0 0 0 1 7 (-84108110911345) true).map Grid.toRows)
private def box27919_6_gram85_right : Option (Grid 12) := box27919_6_gram85_rightRows.map Grid.ofRows
private theorem box27919_6_gram85_right_eq : splitChild? row27919Orientation.signs box27919_6_gram85_run0 0 0 1 7 (-84108110911345) true = box27919_6_gram85_right := by decide +kernel

private def box27919_6_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram85_left.bind (run row27919Orientation.signs 19 0x32a5a395a593a543a352a395a394a5745273a7913270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_6_gram86_run0 : Option (Grid 12) := box27919_6_gram86_run0Rows.map Grid.ofRows
private theorem box27919_6_gram86_run0_eq : (box27919_6_gram85_left.bind (run row27919Orientation.signs 19 0x32a5a395a593a543a352a395a394a5745273a7913270a1949173975394535471537143717031)) = box27919_6_gram86_run0 := by decide +kernel

private theorem box27919_6_gram86_run : box27919_6_gram85_left.bind (run row27919Orientation.signs 19 0x32a5a395a593a543a352a395a394a5745273a7913270a1949173975394535471537143717031) = box27919_6_gram86_run0 :=
  box27919_6_gram86_run0_eq

def box27919_6_gram86 : Tree 12 := .close 19 0x32a5a395a593a543a352a395a394a5745273a7913270a1949173975394535471537143717031
private theorem box27919_6_gram86_checked : box27919_6_gram86.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram85_left = true :=
  Tree.checkToFrom_close_eq box27919_6_gram86_run (by decide +kernel)

private def box27919_6_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram85_right.bind (run row27919Orientation.signs 27 0x732032a5a395a295a574a793a593a2539253a543a352a394a574527397539453a79153413270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_6_gram87_run0 : Option (Grid 12) := box27919_6_gram87_run0Rows.map Grid.ofRows
private theorem box27919_6_gram87_run0_eq : (box27919_6_gram85_right.bind (run row27919Orientation.signs 27 0x732032a5a395a295a574a793a593a2539253a543a352a394a574527397539453a79153413270a1949173975394535471537143717031)) = box27919_6_gram87_run0 := by decide +kernel

private theorem box27919_6_gram87_run : box27919_6_gram85_right.bind (run row27919Orientation.signs 27 0x732032a5a395a295a574a793a593a2539253a543a352a394a574527397539453a79153413270a1949173975394535471537143717031) = box27919_6_gram87_run0 :=
  box27919_6_gram87_run0_eq

def box27919_6_gram87 : Tree 12 := .close 27 0x732032a5a395a295a574a793a593a2539253a543a352a394a574527397539453a79153413270a1949173975394535471537143717031
private theorem box27919_6_gram87_checked : box27919_6_gram87.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram85_right = true :=
  Tree.checkToFrom_close_eq box27919_6_gram87_run (by decide +kernel)

def box27919_6_gram85 : Tree 12 := .split 1 0x9783 1 7 (-84108110911345) box27919_6_gram86 box27919_6_gram87
private theorem box27919_6_gram85_checked : box27919_6_gram85.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram84_left = true :=
  Tree.checkToFrom_split_eq box27919_6_gram85_run box27919_6_gram85_left_eq box27919_6_gram85_right_eq box27919_6_gram86_checked box27919_6_gram87_checked

private theorem box27919_6_gram88_run : box27919_6_gram84_right.bind (run row27919Orientation.signs 0 0x0) = box27919_6_gram84_right :=
  run_from_zero row27919Orientation.signs 0 box27919_6_gram84_right

private def box27919_6_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram84_right 0 0 3 7 (84108110911343) false).map Grid.toRows)
private def box27919_6_gram88_left : Option (Grid 12) := box27919_6_gram88_leftRows.map Grid.ofRows
private theorem box27919_6_gram88_left_eq : splitChild? row27919Orientation.signs box27919_6_gram84_right 0 0 3 7 (84108110911343) false = box27919_6_gram88_left := by decide +kernel

private def box27919_6_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram84_right 0 0 3 7 (84108110911343) true).map Grid.toRows)
private def box27919_6_gram88_right : Option (Grid 12) := box27919_6_gram88_rightRows.map Grid.ofRows
private theorem box27919_6_gram88_right_eq : splitChild? row27919Orientation.signs box27919_6_gram84_right 0 0 3 7 (84108110911343) true = box27919_6_gram88_right := by decide +kernel

private def box27919_6_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram88_left.bind (run row27919Orientation.signs 14 0x2180b1758273827140313270b7859783857381738073537143717031))).map Grid.toRows)
private def box27919_6_gram89_run0 : Option (Grid 12) := box27919_6_gram89_run0Rows.map Grid.ofRows
private theorem box27919_6_gram89_run0_eq : (box27919_6_gram88_left.bind (run row27919Orientation.signs 14 0x2180b1758273827140313270b7859783857381738073537143717031)) = box27919_6_gram89_run0 := by decide +kernel

private theorem box27919_6_gram89_run : box27919_6_gram88_left.bind (run row27919Orientation.signs 14 0x2180b1758273827140313270b7859783857381738073537143717031) = box27919_6_gram89_run0 :=
  box27919_6_gram89_run0_eq

private def box27919_6_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram89_run0 0 0 1 7 (-84108110911345) false).map Grid.toRows)
private def box27919_6_gram89_left : Option (Grid 12) := box27919_6_gram89_leftRows.map Grid.ofRows
private theorem box27919_6_gram89_left_eq : splitChild? row27919Orientation.signs box27919_6_gram89_run0 0 0 1 7 (-84108110911345) false = box27919_6_gram89_left := by decide +kernel

private def box27919_6_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram89_run0 0 0 1 7 (-84108110911345) true).map Grid.toRows)
private def box27919_6_gram89_right : Option (Grid 12) := box27919_6_gram89_rightRows.map Grid.ofRows
private theorem box27919_6_gram89_right_eq : splitChild? row27919Orientation.signs box27919_6_gram89_run0 0 0 1 7 (-84108110911345) true = box27919_6_gram89_right := by decide +kernel

private def box27919_6_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram89_left.bind (run row27919Orientation.signs 32 0xa532a590508752b6a395a5436582a062a291b281a2818271a841a5415341a041218092703270a8b9b175a394a19460849873857352739173817390738073975394539253b7818471547153714371827132717031))).map Grid.toRows)
private def box27919_6_gram90_run0 : Option (Grid 12) := box27919_6_gram90_run0Rows.map Grid.ofRows
private theorem box27919_6_gram90_run0_eq : (box27919_6_gram89_left.bind (run row27919Orientation.signs 32 0xa532a590508752b6a395a5436582a062a291b281a2818271a841a5415341a041218092703270a8b9b175a394a19460849873857352739173817390738073975394539253b7818471547153714371827132717031)) = box27919_6_gram90_run0 := by decide +kernel

private def box27919_6_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram90_run0.bind (run row27919Orientation.signs 10 0xa532a590508752b6a395a5436582a062a291b281))).map Grid.toRows)
private def box27919_6_gram90_run32 : Option (Grid 12) := box27919_6_gram90_run32Rows.map Grid.ofRows
private theorem box27919_6_gram90_run32_eq : (box27919_6_gram90_run0.bind (run row27919Orientation.signs 10 0xa532a590508752b6a395a5436582a062a291b281)) = box27919_6_gram90_run32 := by decide +kernel

private theorem box27919_6_gram90_run : box27919_6_gram89_left.bind (run row27919Orientation.signs 42 0xa532a590508752b6a395a5436582a062a291b281a2818271a841a5415341a041218092703270a8b9b175a394a19460849873857352739173817390738073975394539253b7818471547153714371827132717031) = box27919_6_gram90_run32 :=
  run_from_eq row27919Orientation.signs 32 10 0xa532a590508752b6a395a5436582a062a291b281a2818271a841a5415341a041218092703270a8b9b175a394a19460849873857352739173817390738073975394539253b7818471547153714371827132717031 box27919_6_gram90_run0_eq (box27919_6_gram90_run32_eq)

def box27919_6_gram90 : Tree 12 := .close 42 0xa532a590508752b6a395a5436582a062a291b281a2818271a841a5415341a041218092703270a8b9b175a394a19460849873857352739173817390738073975394539253b7818471547153714371827132717031
private theorem box27919_6_gram90_checked : box27919_6_gram90.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram89_left = true :=
  Tree.checkToFrom_close_eq box27919_6_gram90_run (by decide +kernel)

private def box27919_6_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram89_right.bind (run row27919Orientation.signs 18 0x21b6b285b1756184857352736182b78182715341218061b5817380736582437182717031))).map Grid.toRows)
private def box27919_6_gram91_run0 : Option (Grid 12) := box27919_6_gram91_run0Rows.map Grid.ofRows
private theorem box27919_6_gram91_run0_eq : (box27919_6_gram89_right.bind (run row27919Orientation.signs 18 0x21b6b285b1756184857352736182b78182715341218061b5817380736582437182717031)) = box27919_6_gram91_run0 := by decide +kernel

private theorem box27919_6_gram91_run : box27919_6_gram89_right.bind (run row27919Orientation.signs 18 0x21b6b285b1756184857352736182b78182715341218061b5817380736582437182717031) = box27919_6_gram91_run0 :=
  box27919_6_gram91_run0_eq

def box27919_6_gram91 : Tree 12 := .close 18 0x21b6b285b1756184857352736182b78182715341218061b5817380736582437182717031
private theorem box27919_6_gram91_checked : box27919_6_gram91.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram89_right = true :=
  Tree.checkToFrom_close_eq box27919_6_gram91_run (by decide +kernel)

def box27919_6_gram89 : Tree 12 := .split 14 0x2180b1758273827140313270b7859783857381738073537143717031 1 7 (-84108110911345) box27919_6_gram90 box27919_6_gram91
private theorem box27919_6_gram89_checked : box27919_6_gram89.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram88_left = true :=
  Tree.checkToFrom_split_eq box27919_6_gram89_run box27919_6_gram89_left_eq box27919_6_gram89_right_eq box27919_6_gram90_checked box27919_6_gram91_checked

private def box27919_6_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram88_right.bind (run row27919Orientation.signs 18 0x827332102180b4758273b7818271b17540313270b7858573817380735371437132717031))).map Grid.toRows)
private def box27919_6_gram92_run0 : Option (Grid 12) := box27919_6_gram92_run0Rows.map Grid.ofRows
private theorem box27919_6_gram92_run0_eq : (box27919_6_gram88_right.bind (run row27919Orientation.signs 18 0x827332102180b4758273b7818271b17540313270b7858573817380735371437132717031)) = box27919_6_gram92_run0 := by decide +kernel

private theorem box27919_6_gram92_run : box27919_6_gram88_right.bind (run row27919Orientation.signs 18 0x827332102180b4758273b7818271b17540313270b7858573817380735371437132717031) = box27919_6_gram92_run0 :=
  box27919_6_gram92_run0_eq

private def box27919_6_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram92_run0 0 0 1 7 (-84108110911345) false).map Grid.toRows)
private def box27919_6_gram92_left : Option (Grid 12) := box27919_6_gram92_leftRows.map Grid.ofRows
private theorem box27919_6_gram92_left_eq : splitChild? row27919Orientation.signs box27919_6_gram92_run0 0 0 1 7 (-84108110911345) false = box27919_6_gram92_left := by decide +kernel

private def box27919_6_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram92_run0 0 0 1 7 (-84108110911345) true).map Grid.toRows)
private def box27919_6_gram92_right : Option (Grid 12) := box27919_6_gram92_rightRows.map Grid.ofRows
private theorem box27919_6_gram92_right_eq : splitChild? row27919Orientation.signs box27919_6_gram92_run0 0 0 1 7 (-84108110911345) true = box27919_6_gram92_right := by decide +kernel

private def box27919_6_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram92_left.bind (run row27919Orientation.signs 16 0x52b66582b281827152712180b1758573827381738073b7815371827132717031))).map Grid.toRows)
private def box27919_6_gram93_run0 : Option (Grid 12) := box27919_6_gram93_run0Rows.map Grid.ofRows
private theorem box27919_6_gram93_run0_eq : (box27919_6_gram92_left.bind (run row27919Orientation.signs 16 0x52b66582b281827152712180b1758573827381738073b7815371827132717031)) = box27919_6_gram93_run0 := by decide +kernel

private theorem box27919_6_gram93_run : box27919_6_gram92_left.bind (run row27919Orientation.signs 16 0x52b66582b281827152712180b1758573827381738073b7815371827132717031) = box27919_6_gram93_run0 :=
  box27919_6_gram93_run0_eq

def box27919_6_gram93 : Tree 12 := .close 16 0x52b66582b281827152712180b1758573827381738073b7815371827132717031
private theorem box27919_6_gram93_checked : box27919_6_gram93.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram92_left = true :=
  Tree.checkToFrom_close_eq box27919_6_gram93_run (by decide +kernel)

private def box27919_6_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram92_right.bind (run row27919Orientation.signs 19 0x2086608280628271218060b5b084817380735073658285718471537182715271507170312180))).map Grid.toRows)
private def box27919_6_gram94_run0 : Option (Grid 12) := box27919_6_gram94_run0Rows.map Grid.ofRows
private theorem box27919_6_gram94_run0_eq : (box27919_6_gram92_right.bind (run row27919Orientation.signs 19 0x2086608280628271218060b5b084817380735073658285718471537182715271507170312180)) = box27919_6_gram94_run0 := by decide +kernel

private theorem box27919_6_gram94_run : box27919_6_gram92_right.bind (run row27919Orientation.signs 19 0x2086608280628271218060b5b084817380735073658285718471537182715271507170312180) = box27919_6_gram94_run0 :=
  box27919_6_gram94_run0_eq

def box27919_6_gram94 : Tree 12 := .close 19 0x2086608280628271218060b5b084817380735073658285718471537182715271507170312180
private theorem box27919_6_gram94_checked : box27919_6_gram94.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram92_right = true :=
  Tree.checkToFrom_close_eq box27919_6_gram94_run (by decide +kernel)

def box27919_6_gram92 : Tree 12 := .split 18 0x827332102180b4758273b7818271b17540313270b7858573817380735371437132717031 1 7 (-84108110911345) box27919_6_gram93 box27919_6_gram94
private theorem box27919_6_gram92_checked : box27919_6_gram92.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram88_right = true :=
  Tree.checkToFrom_split_eq box27919_6_gram92_run box27919_6_gram92_left_eq box27919_6_gram92_right_eq box27919_6_gram93_checked box27919_6_gram94_checked

def box27919_6_gram88 : Tree 12 := .split 0 0x0 3 7 (84108110911343) box27919_6_gram89 box27919_6_gram92
private theorem box27919_6_gram88_checked : box27919_6_gram88.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram84_right = true :=
  Tree.checkToFrom_split_eq box27919_6_gram88_run box27919_6_gram88_left_eq box27919_6_gram88_right_eq box27919_6_gram89_checked box27919_6_gram92_checked

def box27919_6_gram84 : Tree 12 := .split 5 0x98534375857354715371 3 7 (78285928836310) box27919_6_gram85 box27919_6_gram88
private theorem box27919_6_gram84_checked : box27919_6_gram84.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram83_left = true :=
  Tree.checkToFrom_split_eq box27919_6_gram84_run box27919_6_gram84_left_eq box27919_6_gram84_right_eq box27919_6_gram85_checked box27919_6_gram88_checked

private def box27919_6_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram83_right.bind (run row27919Orientation.signs 11 0x97839871917343759783817398539753857153717031))).map Grid.toRows)
private def box27919_6_gram95_run0 : Option (Grid 12) := box27919_6_gram95_run0Rows.map Grid.ofRows
private theorem box27919_6_gram95_run0_eq : (box27919_6_gram83_right.bind (run row27919Orientation.signs 11 0x97839871917343759783817398539753857153717031)) = box27919_6_gram95_run0 := by decide +kernel

private theorem box27919_6_gram95_run : box27919_6_gram83_right.bind (run row27919Orientation.signs 11 0x97839871917343759783817398539753857153717031) = box27919_6_gram95_run0 :=
  box27919_6_gram95_run0_eq

private def box27919_6_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram95_run0 0 0 3 7 (78285928836310) false).map Grid.toRows)
private def box27919_6_gram95_left : Option (Grid 12) := box27919_6_gram95_leftRows.map Grid.ofRows
private theorem box27919_6_gram95_left_eq : splitChild? row27919Orientation.signs box27919_6_gram95_run0 0 0 3 7 (78285928836310) false = box27919_6_gram95_left := by decide +kernel

private def box27919_6_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram95_run0 0 0 3 7 (78285928836310) true).map Grid.toRows)
private def box27919_6_gram95_right : Option (Grid 12) := box27919_6_gram95_rightRows.map Grid.ofRows
private theorem box27919_6_gram95_right_eq : splitChild? row27919Orientation.signs box27919_6_gram95_run0 0 0 3 7 (78285928836310) true = box27919_6_gram95_right := by decide +kernel

private def box27919_6_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram95_left.bind (run row27919Orientation.signs 5 0x97839873987132709783))).map Grid.toRows)
private def box27919_6_gram96_run0 : Option (Grid 12) := box27919_6_gram96_run0Rows.map Grid.ofRows
private theorem box27919_6_gram96_run0_eq : (box27919_6_gram95_left.bind (run row27919Orientation.signs 5 0x97839873987132709783)) = box27919_6_gram96_run0 := by decide +kernel

private theorem box27919_6_gram96_run : box27919_6_gram95_left.bind (run row27919Orientation.signs 5 0x97839873987132709783) = box27919_6_gram96_run0 :=
  box27919_6_gram96_run0_eq

private def box27919_6_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram96_run0 0 0 1 7 (-72463746761279) false).map Grid.toRows)
private def box27919_6_gram96_left : Option (Grid 12) := box27919_6_gram96_leftRows.map Grid.ofRows
private theorem box27919_6_gram96_left_eq : splitChild? row27919Orientation.signs box27919_6_gram96_run0 0 0 1 7 (-72463746761279) false = box27919_6_gram96_left := by decide +kernel

private def box27919_6_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram96_run0 0 0 1 7 (-72463746761279) true).map Grid.toRows)
private def box27919_6_gram96_right : Option (Grid 12) := box27919_6_gram96_rightRows.map Grid.ofRows
private theorem box27919_6_gram96_right_eq : splitChild? row27919Orientation.signs box27919_6_gram96_run0 0 0 1 7 (-72463746761279) true = box27919_6_gram96_right := by decide +kernel

private def box27919_6_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram96_left.bind (run row27919Orientation.signs 32 0x53a2a5323271213032a5a395a574a274a793a593a352a593a253a543a3524271a574527321739753a791534142313270a19491732173975394535471537143717031))).map Grid.toRows)
private def box27919_6_gram97_run0 : Option (Grid 12) := box27919_6_gram97_run0Rows.map Grid.ofRows
private theorem box27919_6_gram97_run0_eq : (box27919_6_gram96_left.bind (run row27919Orientation.signs 32 0x53a2a5323271213032a5a395a574a274a793a593a352a593a253a543a3524271a574527321739753a791534142313270a19491732173975394535471537143717031)) = box27919_6_gram97_run0 := by decide +kernel

private def box27919_6_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram97_run0.bind (run row27919Orientation.signs 1 0x53a2))).map Grid.toRows)
private def box27919_6_gram97_run32 : Option (Grid 12) := box27919_6_gram97_run32Rows.map Grid.ofRows
private theorem box27919_6_gram97_run32_eq : (box27919_6_gram97_run0.bind (run row27919Orientation.signs 1 0x53a2)) = box27919_6_gram97_run32 := by decide +kernel

private theorem box27919_6_gram97_run : box27919_6_gram96_left.bind (run row27919Orientation.signs 33 0x53a2a5323271213032a5a395a574a274a793a593a352a593a253a543a3524271a574527321739753a791534142313270a19491732173975394535471537143717031) = box27919_6_gram97_run32 :=
  run_from_eq row27919Orientation.signs 32 1 0x53a2a5323271213032a5a395a574a274a793a593a352a593a253a543a3524271a574527321739753a791534142313270a19491732173975394535471537143717031 box27919_6_gram97_run0_eq (box27919_6_gram97_run32_eq)

def box27919_6_gram97 : Tree 12 := .close 33 0x53a2a5323271213032a5a395a574a274a793a593a352a593a253a543a3524271a574527321739753a791534142313270a19491732173975394535471537143717031
private theorem box27919_6_gram97_checked : box27919_6_gram97.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram96_left = true :=
  Tree.checkToFrom_close_eq box27919_6_gram97_run (by decide +kernel)

private def box27919_6_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram96_right.bind (run row27919Orientation.signs 22 0x32a5a354a593a543a352a395a574a793a593a352a574a791a194527391739753945353413270547143717031))).map Grid.toRows)
private def box27919_6_gram98_run0 : Option (Grid 12) := box27919_6_gram98_run0Rows.map Grid.ofRows
private theorem box27919_6_gram98_run0_eq : (box27919_6_gram96_right.bind (run row27919Orientation.signs 22 0x32a5a354a593a543a352a395a574a793a593a352a574a791a194527391739753945353413270547143717031)) = box27919_6_gram98_run0 := by decide +kernel

private theorem box27919_6_gram98_run : box27919_6_gram96_right.bind (run row27919Orientation.signs 22 0x32a5a354a593a543a352a395a574a793a593a352a574a791a194527391739753945353413270547143717031) = box27919_6_gram98_run0 :=
  box27919_6_gram98_run0_eq

def box27919_6_gram98 : Tree 12 := .close 22 0x32a5a354a593a543a352a395a574a793a593a352a574a791a194527391739753945353413270547143717031
private theorem box27919_6_gram98_checked : box27919_6_gram98.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram96_right = true :=
  Tree.checkToFrom_close_eq box27919_6_gram98_run (by decide +kernel)

def box27919_6_gram96 : Tree 12 := .split 5 0x97839873987132709783 1 7 (-72463746761279) box27919_6_gram97 box27919_6_gram98
private theorem box27919_6_gram96_checked : box27919_6_gram96.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram95_left = true :=
  Tree.checkToFrom_split_eq box27919_6_gram96_run box27919_6_gram96_left_eq box27919_6_gram96_right_eq box27919_6_gram97_checked box27919_6_gram98_checked

private def box27919_6_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram95_right.bind (run row27919Orientation.signs 12 0x218082733270978398738173807342534371327170313270))).map Grid.toRows)
private def box27919_6_gram99_run0 : Option (Grid 12) := box27919_6_gram99_run0Rows.map Grid.ofRows
private theorem box27919_6_gram99_run0_eq : (box27919_6_gram95_right.bind (run row27919Orientation.signs 12 0x218082733270978398738173807342534371327170313270)) = box27919_6_gram99_run0 := by decide +kernel

private theorem box27919_6_gram99_run : box27919_6_gram95_right.bind (run row27919Orientation.signs 12 0x218082733270978398738173807342534371327170313270) = box27919_6_gram99_run0 :=
  box27919_6_gram99_run0_eq

private def box27919_6_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram99_run0 0 0 1 7 (-72463746761279) false).map Grid.toRows)
private def box27919_6_gram99_left : Option (Grid 12) := box27919_6_gram99_leftRows.map Grid.ofRows
private theorem box27919_6_gram99_left_eq : splitChild? row27919Orientation.signs box27919_6_gram99_run0 0 0 1 7 (-72463746761279) false = box27919_6_gram99_left := by decide +kernel

private def box27919_6_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram99_run0 0 0 1 7 (-72463746761279) true).map Grid.toRows)
private def box27919_6_gram99_right : Option (Grid 12) := box27919_6_gram99_rightRows.map Grid.ofRows
private theorem box27919_6_gram99_right_eq : splitChild? row27919Orientation.signs box27919_6_gram99_run0 0 0 1 7 (-72463746761279) true = box27919_6_gram99_right := by decide +kernel

private def box27919_6_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram99_left.bind (run row27919Orientation.signs 32 0xa074a754a593a753a5437092a062a352a54092a6a395a295a095a574a764a5939673a062a3527632a791a2916370638792a6a574a764a264967364826372a1627632a791648160816371a1866182637282714271218061b5b175765392536582827121806320a8b95097b785618460849873827352739173907350739753857184715341403132708173807354714371827132717031))).map Grid.toRows)
private def box27919_6_gram100_run0 : Option (Grid 12) := box27919_6_gram100_run0Rows.map Grid.ofRows
private theorem box27919_6_gram100_run0_eq : (box27919_6_gram99_left.bind (run row27919Orientation.signs 32 0xa074a754a593a753a5437092a062a352a54092a6a395a295a095a574a764a5939673a062a3527632a791a2916370638792a6a574a764a264967364826372a1627632a791648160816371a1866182637282714271218061b5b175765392536582827121806320a8b95097b785618460849873827352739173907350739753857184715341403132708173807354714371827132717031)) = box27919_6_gram100_run0 := by decide +kernel

private def box27919_6_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram100_run0.bind (run row27919Orientation.signs 32 0xa074a754a593a753a5437092a062a352a54092a6a395a295a095a574a764a5939673a062a3527632a791a2916370638792a6a574a764a264967364826372a1627632a791648160816371a18661826372827142712180))).map Grid.toRows)
private def box27919_6_gram100_run32 : Option (Grid 12) := box27919_6_gram100_run32Rows.map Grid.ofRows
private theorem box27919_6_gram100_run32_eq : (box27919_6_gram100_run0.bind (run row27919Orientation.signs 32 0xa074a754a593a753a5437092a062a352a54092a6a395a295a095a574a764a5939673a062a3527632a791a2916370638792a6a574a764a264967364826372a1627632a791648160816371a18661826372827142712180)) = box27919_6_gram100_run32 := by decide +kernel

private def box27919_6_gram100_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram100_run32.bind (run row27919Orientation.signs 11 0xa074a754a593a753a5437092a062a352a54092a6a395))).map Grid.toRows)
private def box27919_6_gram100_run64 : Option (Grid 12) := box27919_6_gram100_run64Rows.map Grid.ofRows
private theorem box27919_6_gram100_run64_eq : (box27919_6_gram100_run32.bind (run row27919Orientation.signs 11 0xa074a754a593a753a5437092a062a352a54092a6a395)) = box27919_6_gram100_run64 := by decide +kernel

private theorem box27919_6_gram100_run : box27919_6_gram99_left.bind (run row27919Orientation.signs 75 0xa074a754a593a753a5437092a062a352a54092a6a395a295a095a574a764a5939673a062a3527632a791a2916370638792a6a574a764a264967364826372a1627632a791648160816371a1866182637282714271218061b5b175765392536582827121806320a8b95097b785618460849873827352739173907350739753857184715341403132708173807354714371827132717031) = box27919_6_gram100_run64 :=
  run_from_eq row27919Orientation.signs 32 43 0xa074a754a593a753a5437092a062a352a54092a6a395a295a095a574a764a5939673a062a3527632a791a2916370638792a6a574a764a264967364826372a1627632a791648160816371a1866182637282714271218061b5b175765392536582827121806320a8b95097b785618460849873827352739173907350739753857184715341403132708173807354714371827132717031 box27919_6_gram100_run0_eq (run_from_eq row27919Orientation.signs 32 11 0xa074a754a593a753a5437092a062a352a54092a6a395a295a095a574a764a5939673a062a3527632a791a2916370638792a6a574a764a264967364826372a1627632a791648160816371a18661826372827142712180 box27919_6_gram100_run32_eq (box27919_6_gram100_run64_eq))

def box27919_6_gram100 : Tree 12 := .close 75 0xa074a754a593a753a5437092a062a352a54092a6a395a295a095a574a764a5939673a062a3527632a791a2916370638792a6a574a764a264967364826372a1627632a791648160816371a1866182637282714271218061b5b175765392536582827121806320a8b95097b785618460849873827352739173907350739753857184715341403132708173807354714371827132717031
private theorem box27919_6_gram100_checked : box27919_6_gram100.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram99_left = true :=
  Tree.checkToFrom_close_eq box27919_6_gram100_run (by decide +kernel)

private def box27919_6_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram99_right.bind (run row27919Orientation.signs 32 0x32a5a395a574a274a793a593a753a543a352a395a574a274a7647632a79164816371a186a89361826372a35282714271218061b5b175a5745273765365826372a79185718271534121803270b785a19461845273917381738073975394538571847154715371437182717031))).map Grid.toRows)
private def box27919_6_gram101_run0 : Option (Grid 12) := box27919_6_gram101_run0Rows.map Grid.ofRows
private theorem box27919_6_gram101_run0_eq : (box27919_6_gram99_right.bind (run row27919Orientation.signs 32 0x32a5a395a574a274a793a593a753a543a352a395a574a274a7647632a79164816371a186a89361826372a35282714271218061b5b175a5745273765365826372a79185718271534121803270b785a19461845273917381738073975394538571847154715371437182717031)) = box27919_6_gram101_run0 := by decide +kernel

private def box27919_6_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram101_run0.bind (run row27919Orientation.signs 22 0x32a5a395a574a274a793a593a753a543a352a395a574a274a7647632a79164816371a186a89361826372a352))).map Grid.toRows)
private def box27919_6_gram101_run32 : Option (Grid 12) := box27919_6_gram101_run32Rows.map Grid.ofRows
private theorem box27919_6_gram101_run32_eq : (box27919_6_gram101_run0.bind (run row27919Orientation.signs 22 0x32a5a395a574a274a793a593a753a543a352a395a574a274a7647632a79164816371a186a89361826372a352)) = box27919_6_gram101_run32 := by decide +kernel

private theorem box27919_6_gram101_run : box27919_6_gram99_right.bind (run row27919Orientation.signs 54 0x32a5a395a574a274a793a593a753a543a352a395a574a274a7647632a79164816371a186a89361826372a35282714271218061b5b175a5745273765365826372a79185718271534121803270b785a19461845273917381738073975394538571847154715371437182717031) = box27919_6_gram101_run32 :=
  run_from_eq row27919Orientation.signs 32 22 0x32a5a395a574a274a793a593a753a543a352a395a574a274a7647632a79164816371a186a89361826372a35282714271218061b5b175a5745273765365826372a79185718271534121803270b785a19461845273917381738073975394538571847154715371437182717031 box27919_6_gram101_run0_eq (box27919_6_gram101_run32_eq)

def box27919_6_gram101 : Tree 12 := .close 54 0x32a5a395a574a274a793a593a753a543a352a395a574a274a7647632a79164816371a186a89361826372a35282714271218061b5b175a5745273765365826372a79185718271534121803270b785a19461845273917381738073975394538571847154715371437182717031
private theorem box27919_6_gram101_checked : box27919_6_gram101.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram99_right = true :=
  Tree.checkToFrom_close_eq box27919_6_gram101_run (by decide +kernel)

def box27919_6_gram99 : Tree 12 := .split 12 0x218082733270978398738173807342534371327170313270 1 7 (-72463746761279) box27919_6_gram100 box27919_6_gram101
private theorem box27919_6_gram99_checked : box27919_6_gram99.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram95_right = true :=
  Tree.checkToFrom_split_eq box27919_6_gram99_run box27919_6_gram99_left_eq box27919_6_gram99_right_eq box27919_6_gram100_checked box27919_6_gram101_checked

def box27919_6_gram95 : Tree 12 := .split 11 0x97839871917343759783817398539753857153717031 3 7 (78285928836310) box27919_6_gram96 box27919_6_gram99
private theorem box27919_6_gram95_checked : box27919_6_gram95.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram83_right = true :=
  Tree.checkToFrom_split_eq box27919_6_gram95_run box27919_6_gram95_left_eq box27919_6_gram95_right_eq box27919_6_gram96_checked box27919_6_gram99_checked

def box27919_6_gram83 : Tree 12 := .split 0 0x0 1 7 (-78285928836312) box27919_6_gram84 box27919_6_gram95
private theorem box27919_6_gram83_checked : box27919_6_gram83.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram82_left = true :=
  Tree.checkToFrom_split_eq box27919_6_gram83_run box27919_6_gram83_left_eq box27919_6_gram83_right_eq box27919_6_gram84_checked box27919_6_gram95_checked

private def box27919_6_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram82_right.bind (run row27919Orientation.signs 10 0x4251321021303210978321309875978397533271))).map Grid.toRows)
private def box27919_6_gram102_run0 : Option (Grid 12) := box27919_6_gram102_run0Rows.map Grid.ofRows
private theorem box27919_6_gram102_run0_eq : (box27919_6_gram82_right.bind (run row27919Orientation.signs 10 0x4251321021303210978321309875978397533271)) = box27919_6_gram102_run0 := by decide +kernel

private theorem box27919_6_gram102_run : box27919_6_gram82_right.bind (run row27919Orientation.signs 10 0x4251321021303210978321309875978397533271) = box27919_6_gram102_run0 :=
  box27919_6_gram102_run0_eq

private def box27919_6_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram102_run0 0 0 1 7 (-78285928836312) false).map Grid.toRows)
private def box27919_6_gram102_left : Option (Grid 12) := box27919_6_gram102_leftRows.map Grid.ofRows
private theorem box27919_6_gram102_left_eq : splitChild? row27919Orientation.signs box27919_6_gram102_run0 0 0 1 7 (-78285928836312) false = box27919_6_gram102_left := by decide +kernel

private def box27919_6_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram102_run0 0 0 1 7 (-78285928836312) true).map Grid.toRows)
private def box27919_6_gram102_right : Option (Grid 12) := box27919_6_gram102_rightRows.map Grid.ofRows
private theorem box27919_6_gram102_right_eq : splitChild? row27919Orientation.signs box27919_6_gram102_run0 0 0 1 7 (-78285928836312) true = box27919_6_gram102_right := by decide +kernel

private def box27919_6_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram102_left.bind (run row27919Orientation.signs 11 0x32105271435021303210502121309175547182713271))).map Grid.toRows)
private def box27919_6_gram103_run0 : Option (Grid 12) := box27919_6_gram103_run0Rows.map Grid.ofRows
private theorem box27919_6_gram103_run0_eq : (box27919_6_gram102_left.bind (run row27919Orientation.signs 11 0x32105271435021303210502121309175547182713271)) = box27919_6_gram103_run0 := by decide +kernel

private theorem box27919_6_gram103_run : box27919_6_gram102_left.bind (run row27919Orientation.signs 11 0x32105271435021303210502121309175547182713271) = box27919_6_gram103_run0 :=
  box27919_6_gram103_run0_eq

private def box27919_6_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram103_run0 0 0 3 7 (101574657136443) false).map Grid.toRows)
private def box27919_6_gram103_left : Option (Grid 12) := box27919_6_gram103_leftRows.map Grid.ofRows
private theorem box27919_6_gram103_left_eq : splitChild? row27919Orientation.signs box27919_6_gram103_run0 0 0 3 7 (101574657136443) false = box27919_6_gram103_left := by decide +kernel

private def box27919_6_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram103_run0 0 0 3 7 (101574657136443) true).map Grid.toRows)
private def box27919_6_gram103_right : Option (Grid 12) := box27919_6_gram103_rightRows.map Grid.ofRows
private theorem box27919_6_gram103_right_eq : splitChild? row27919Orientation.signs box27919_6_gram103_run0 0 0 3 7 (101574657136443) true = box27919_6_gram103_right := by decide +kernel

private def box27919_6_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram103_left.bind (run row27919Orientation.signs 17 0xb397b753b781b397b175b753b397b785b75340319783987385738273817353714371))).map Grid.toRows)
private def box27919_6_gram104_run0 : Option (Grid 12) := box27919_6_gram104_run0Rows.map Grid.ofRows
private theorem box27919_6_gram104_run0_eq : (box27919_6_gram103_left.bind (run row27919Orientation.signs 17 0xb397b753b781b397b175b753b397b785b75340319783987385738273817353714371)) = box27919_6_gram104_run0 := by decide +kernel

private theorem box27919_6_gram104_run : box27919_6_gram103_left.bind (run row27919Orientation.signs 17 0xb397b753b781b397b175b753b397b785b75340319783987385738273817353714371) = box27919_6_gram104_run0 :=
  box27919_6_gram104_run0_eq

private def box27919_6_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram104_run0 0 0 1 7 (-84108110911345) false).map Grid.toRows)
private def box27919_6_gram104_left : Option (Grid 12) := box27919_6_gram104_leftRows.map Grid.ofRows
private theorem box27919_6_gram104_left_eq : splitChild? row27919Orientation.signs box27919_6_gram104_run0 0 0 1 7 (-84108110911345) false = box27919_6_gram104_left := by decide +kernel

private def box27919_6_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram104_run0 0 0 1 7 (-84108110911345) true).map Grid.toRows)
private def box27919_6_gram104_right : Option (Grid 12) := box27919_6_gram104_rightRows.map Grid.ofRows
private theorem box27919_6_gram104_right_eq : splitChild? row27919Orientation.signs box27919_6_gram104_run0 0 0 1 7 (-84108110911345) true = box27919_6_gram104_right := by decide +kernel

private def box27919_6_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram104_left.bind (run row27919Orientation.signs 20 0x21b661736182b1526152b28121306320b1756084827381738073b753658285718471827132717031))).map Grid.toRows)
private def box27919_6_gram105_run0 : Option (Grid 12) := box27919_6_gram105_run0Rows.map Grid.ofRows
private theorem box27919_6_gram105_run0_eq : (box27919_6_gram104_left.bind (run row27919Orientation.signs 20 0x21b661736182b1526152b28121306320b1756084827381738073b753658285718471827132717031)) = box27919_6_gram105_run0 := by decide +kernel

private theorem box27919_6_gram105_run : box27919_6_gram104_left.bind (run row27919Orientation.signs 20 0x21b661736182b1526152b28121306320b1756084827381738073b753658285718471827132717031) = box27919_6_gram105_run0 :=
  box27919_6_gram105_run0_eq

def box27919_6_gram105 : Tree 12 := .close 20 0x21b661736182b1526152b28121306320b1756084827381738073b753658285718471827132717031
private theorem box27919_6_gram105_checked : box27919_6_gram105.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram104_left = true :=
  Tree.checkToFrom_close_eq box27919_6_gram105_run (by decide +kernel)

private def box27919_6_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram104_right.bind (run row27919Orientation.signs 32 0x80628271826161802130329792a6a29596a4a5746174a764a2649673648280627632a79160816371643164806320a1b661826152605284714031948091738173807397539253504365828571847154715371437142717031))).map Grid.toRows)
private def box27919_6_gram106_run0 : Option (Grid 12) := box27919_6_gram106_run0Rows.map Grid.ofRows
private theorem box27919_6_gram106_run0_eq : (box27919_6_gram104_right.bind (run row27919Orientation.signs 32 0x80628271826161802130329792a6a29596a4a5746174a764a2649673648280627632a79160816371643164806320a1b661826152605284714031948091738173807397539253504365828571847154715371437142717031)) = box27919_6_gram106_run0 := by decide +kernel

private def box27919_6_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram106_run0.bind (run row27919Orientation.signs 12 0x80628271826161802130329792a6a29596a4a5746174a764))).map Grid.toRows)
private def box27919_6_gram106_run32 : Option (Grid 12) := box27919_6_gram106_run32Rows.map Grid.ofRows
private theorem box27919_6_gram106_run32_eq : (box27919_6_gram106_run0.bind (run row27919Orientation.signs 12 0x80628271826161802130329792a6a29596a4a5746174a764)) = box27919_6_gram106_run32 := by decide +kernel

private theorem box27919_6_gram106_run : box27919_6_gram104_right.bind (run row27919Orientation.signs 44 0x80628271826161802130329792a6a29596a4a5746174a764a2649673648280627632a79160816371643164806320a1b661826152605284714031948091738173807397539253504365828571847154715371437142717031) = box27919_6_gram106_run32 :=
  run_from_eq row27919Orientation.signs 32 12 0x80628271826161802130329792a6a29596a4a5746174a764a2649673648280627632a79160816371643164806320a1b661826152605284714031948091738173807397539253504365828571847154715371437142717031 box27919_6_gram106_run0_eq (box27919_6_gram106_run32_eq)

def box27919_6_gram106 : Tree 12 := .close 44 0x80628271826161802130329792a6a29596a4a5746174a764a2649673648280627632a79160816371643164806320a1b661826152605284714031948091738173807397539253504365828571847154715371437142717031
private theorem box27919_6_gram106_checked : box27919_6_gram106.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram104_right = true :=
  Tree.checkToFrom_close_eq box27919_6_gram106_run (by decide +kernel)

def box27919_6_gram104 : Tree 12 := .split 17 0xb397b753b781b397b175b753b397b785b75340319783987385738273817353714371 1 7 (-84108110911345) box27919_6_gram105 box27919_6_gram106
private theorem box27919_6_gram104_checked : box27919_6_gram104.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram103_left = true :=
  Tree.checkToFrom_split_eq box27919_6_gram104_run box27919_6_gram104_left_eq box27919_6_gram104_right_eq box27919_6_gram105_checked box27919_6_gram106_checked

private def box27919_6_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram103_right.bind (run row27919Orientation.signs 32 0x108660b5b084617350436582618260826152813285718471527140514350213063203210b097b4758193978398738273917321738073b7535043605270325032437132717031))).map Grid.toRows)
private def box27919_6_gram107_run0 : Option (Grid 12) := box27919_6_gram107_run0Rows.map Grid.ofRows
private theorem box27919_6_gram107_run0_eq : (box27919_6_gram103_right.bind (run row27919Orientation.signs 32 0x108660b5b084617350436582618260826152813285718471527140514350213063203210b097b4758193978398738273917321738073b7535043605270325032437132717031)) = box27919_6_gram107_run0 := by decide +kernel

private def box27919_6_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram107_run0.bind (run row27919Orientation.signs 3 0x108660b5b084))).map Grid.toRows)
private def box27919_6_gram107_run32 : Option (Grid 12) := box27919_6_gram107_run32Rows.map Grid.ofRows
private theorem box27919_6_gram107_run32_eq : (box27919_6_gram107_run0.bind (run row27919Orientation.signs 3 0x108660b5b084)) = box27919_6_gram107_run32 := by decide +kernel

private theorem box27919_6_gram107_run : box27919_6_gram103_right.bind (run row27919Orientation.signs 35 0x108660b5b084617350436582618260826152813285718471527140514350213063203210b097b4758193978398738273917321738073b7535043605270325032437132717031) = box27919_6_gram107_run32 :=
  run_from_eq row27919Orientation.signs 32 3 0x108660b5b084617350436582618260826152813285718471527140514350213063203210b097b4758193978398738273917321738073b7535043605270325032437132717031 box27919_6_gram107_run0_eq (box27919_6_gram107_run32_eq)

def box27919_6_gram107 : Tree 12 := .close 35 0x108660b5b084617350436582618260826152813285718471527140514350213063203210b097b4758193978398738273917321738073b7535043605270325032437132717031
private theorem box27919_6_gram107_checked : box27919_6_gram107.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram103_right = true :=
  Tree.checkToFrom_close_eq box27919_6_gram107_run (by decide +kernel)

def box27919_6_gram103 : Tree 12 := .split 11 0x32105271435021303210502121309175547182713271 3 7 (101574657136443) box27919_6_gram104 box27919_6_gram107
private theorem box27919_6_gram103_checked : box27919_6_gram103.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram102_left = true :=
  Tree.checkToFrom_split_eq box27919_6_gram103_run box27919_6_gram103_left_eq box27919_6_gram103_right_eq box27919_6_gram104_checked box27919_6_gram107_checked

private def box27919_6_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram102_right.bind (run row27919Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27919_6_gram108_run0 : Option (Grid 12) := box27919_6_gram108_run0Rows.map Grid.ofRows
private theorem box27919_6_gram108_run0_eq : (box27919_6_gram102_right.bind (run row27919Orientation.signs 1 0x5471)) = box27919_6_gram108_run0 := by decide +kernel

private theorem box27919_6_gram108_run : box27919_6_gram102_right.bind (run row27919Orientation.signs 1 0x5471) = box27919_6_gram108_run0 :=
  box27919_6_gram108_run0_eq

private def box27919_6_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram108_run0 0 0 3 7 (101574657136443) false).map Grid.toRows)
private def box27919_6_gram108_left : Option (Grid 12) := box27919_6_gram108_leftRows.map Grid.ofRows
private theorem box27919_6_gram108_left_eq : splitChild? row27919Orientation.signs box27919_6_gram108_run0 0 0 3 7 (101574657136443) false = box27919_6_gram108_left := by decide +kernel

private def box27919_6_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram108_run0 0 0 3 7 (101574657136443) true).map Grid.toRows)
private def box27919_6_gram108_right : Option (Grid 12) := box27919_6_gram108_rightRows.map Grid.ofRows
private theorem box27919_6_gram108_right_eq : splitChild? row27919Orientation.signs box27919_6_gram108_run0 0 0 3 7 (101574657136443) true = box27919_6_gram108_right := by decide +kernel

private def box27919_6_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram108_left.bind (run row27919Orientation.signs 5 0x21808273817380737031))).map Grid.toRows)
private def box27919_6_gram109_run0 : Option (Grid 12) := box27919_6_gram109_run0Rows.map Grid.ofRows
private theorem box27919_6_gram109_run0_eq : (box27919_6_gram108_left.bind (run row27919Orientation.signs 5 0x21808273817380737031)) = box27919_6_gram109_run0 := by decide +kernel

private theorem box27919_6_gram109_run : box27919_6_gram108_left.bind (run row27919Orientation.signs 5 0x21808273817380737031) = box27919_6_gram109_run0 :=
  box27919_6_gram109_run0_eq

private def box27919_6_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram109_run0 0 0 1 7 (-72463746761279) false).map Grid.toRows)
private def box27919_6_gram109_left : Option (Grid 12) := box27919_6_gram109_leftRows.map Grid.ofRows
private theorem box27919_6_gram109_left_eq : splitChild? row27919Orientation.signs box27919_6_gram109_run0 0 0 1 7 (-72463746761279) false = box27919_6_gram109_left := by decide +kernel

private def box27919_6_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram109_run0 0 0 1 7 (-72463746761279) true).map Grid.toRows)
private def box27919_6_gram109_right : Option (Grid 12) := box27919_6_gram109_rightRows.map Grid.ofRows
private theorem box27919_6_gram109_right_eq : splitChild? row27919Orientation.signs box27919_6_gram109_run0 0 0 1 7 (-72463746761279) true = box27919_6_gram109_right := by decide +kernel

private def box27919_6_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram109_left.bind (run row27919Orientation.signs 23 0x70627681762161802180608280626081618261b5b17565827642827142712180b785618481738073857182717031))).map Grid.toRows)
private def box27919_6_gram110_run0 : Option (Grid 12) := box27919_6_gram110_run0Rows.map Grid.ofRows
private theorem box27919_6_gram110_run0_eq : (box27919_6_gram109_left.bind (run row27919Orientation.signs 23 0x70627681762161802180608280626081618261b5b17565827642827142712180b785618481738073857182717031)) = box27919_6_gram110_run0 := by decide +kernel

private theorem box27919_6_gram110_run : box27919_6_gram109_left.bind (run row27919Orientation.signs 23 0x70627681762161802180608280626081618261b5b17565827642827142712180b785618481738073857182717031) = box27919_6_gram110_run0 :=
  box27919_6_gram110_run0_eq

def box27919_6_gram110 : Tree 12 := .close 23 0x70627681762161802180608280626081618261b5b17565827642827142712180b785618481738073857182717031
private theorem box27919_6_gram110_checked : box27919_6_gram110.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram109_left = true :=
  Tree.checkToFrom_close_eq box27919_6_gram110_run (by decide +kernel)

private def box27919_6_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram109_right.bind (run row27919Orientation.signs 19 0x7062768161808620608280626081618461826152827152712180817380736582857182717031))).map Grid.toRows)
private def box27919_6_gram111_run0 : Option (Grid 12) := box27919_6_gram111_run0Rows.map Grid.ofRows
private theorem box27919_6_gram111_run0_eq : (box27919_6_gram109_right.bind (run row27919Orientation.signs 19 0x7062768161808620608280626081618461826152827152712180817380736582857182717031)) = box27919_6_gram111_run0 := by decide +kernel

private theorem box27919_6_gram111_run : box27919_6_gram109_right.bind (run row27919Orientation.signs 19 0x7062768161808620608280626081618461826152827152712180817380736582857182717031) = box27919_6_gram111_run0 :=
  box27919_6_gram111_run0_eq

def box27919_6_gram111 : Tree 12 := .close 19 0x7062768161808620608280626081618461826152827152712180817380736582857182717031
private theorem box27919_6_gram111_checked : box27919_6_gram111.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram109_right = true :=
  Tree.checkToFrom_close_eq box27919_6_gram111_run (by decide +kernel)

def box27919_6_gram109 : Tree 12 := .split 5 0x21808273817380737031 1 7 (-72463746761279) box27919_6_gram110 box27919_6_gram111
private theorem box27919_6_gram109_checked : box27919_6_gram109.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram108_left = true :=
  Tree.checkToFrom_split_eq box27919_6_gram109_run box27919_6_gram109_left_eq box27919_6_gram109_right_eq box27919_6_gram110_checked box27919_6_gram111_checked

private def box27919_6_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram108_right.bind (run row27919Orientation.signs 32 0xb162b1526132b281827121306320321052a95297329721b6b2a660b592a5b175b084a5939273b753ba43a54365826182a3523210b397b097b38761b5a395a295b475b175a574a27492738273b7536582a791b78152714271502121303210b397b175a1948273b753b781403121303210b397b7859475b175819395739173b7538571847143712130b397b7854375917597839873857381738073b7539753925350435371437132717031))).map Grid.toRows)
private def box27919_6_gram112_run0 : Option (Grid 12) := box27919_6_gram112_run0Rows.map Grid.ofRows
private theorem box27919_6_gram112_run0_eq : (box27919_6_gram108_right.bind (run row27919Orientation.signs 32 0xb162b1526132b281827121306320321052a95297329721b6b2a660b592a5b175b084a5939273b753ba43a54365826182a3523210b397b097b38761b5a395a295b475b175a574a27492738273b7536582a791b78152714271502121303210b397b175a1948273b753b781403121303210b397b7859475b175819395739173b7538571847143712130b397b7854375917597839873857381738073b7539753925350435371437132717031)) = box27919_6_gram112_run0 := by decide +kernel

private def box27919_6_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram112_run0.bind (run row27919Orientation.signs 32 0xb162b1526132b281827121306320321052a95297329721b6b2a660b592a5b175b084a5939273b753ba43a54365826182a3523210b397b097b38761b5a395a295b475b175a574a27492738273b7536582a791b78152714271502121303210b397b175a1948273b753b781))).map Grid.toRows)
private def box27919_6_gram112_run32 : Option (Grid 12) := box27919_6_gram112_run32Rows.map Grid.ofRows
private theorem box27919_6_gram112_run32_eq : (box27919_6_gram112_run0.bind (run row27919Orientation.signs 32 0xb162b1526132b281827121306320321052a95297329721b6b2a660b592a5b175b084a5939273b753ba43a54365826182a3523210b397b097b38761b5a395a295b475b175a574a27492738273b7536582a791b78152714271502121303210b397b175a1948273b753b781)) = box27919_6_gram112_run32 := by decide +kernel

private def box27919_6_gram112_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram112_run32.bind (run row27919Orientation.signs 21 0xb162b1526132b281827121306320321052a95297329721b6b2a660b592a5b175b084a5939273b753ba43))).map Grid.toRows)
private def box27919_6_gram112_run64 : Option (Grid 12) := box27919_6_gram112_run64Rows.map Grid.ofRows
private theorem box27919_6_gram112_run64_eq : (box27919_6_gram112_run32.bind (run row27919Orientation.signs 21 0xb162b1526132b281827121306320321052a95297329721b6b2a660b592a5b175b084a5939273b753ba43)) = box27919_6_gram112_run64 := by decide +kernel

private theorem box27919_6_gram112_run : box27919_6_gram108_right.bind (run row27919Orientation.signs 85 0xb162b1526132b281827121306320321052a95297329721b6b2a660b592a5b175b084a5939273b753ba43a54365826182a3523210b397b097b38761b5a395a295b475b175a574a27492738273b7536582a791b78152714271502121303210b397b175a1948273b753b781403121303210b397b7859475b175819395739173b7538571847143712130b397b7854375917597839873857381738073b7539753925350435371437132717031) = box27919_6_gram112_run64 :=
  run_from_eq row27919Orientation.signs 32 53 0xb162b1526132b281827121306320321052a95297329721b6b2a660b592a5b175b084a5939273b753ba43a54365826182a3523210b397b097b38761b5a395a295b475b175a574a27492738273b7536582a791b78152714271502121303210b397b175a1948273b753b781403121303210b397b7859475b175819395739173b7538571847143712130b397b7854375917597839873857381738073b7539753925350435371437132717031 box27919_6_gram112_run0_eq (run_from_eq row27919Orientation.signs 32 21 0xb162b1526132b281827121306320321052a95297329721b6b2a660b592a5b175b084a5939273b753ba43a54365826182a3523210b397b097b38761b5a395a295b475b175a574a27492738273b7536582a791b78152714271502121303210b397b175a1948273b753b781 box27919_6_gram112_run32_eq (box27919_6_gram112_run64_eq))

def box27919_6_gram112 : Tree 12 := .close 85 0xb162b1526132b281827121306320321052a95297329721b6b2a660b592a5b175b084a5939273b753ba43a54365826182a3523210b397b097b38761b5a395a295b475b175a574a27492738273b7536582a791b78152714271502121303210b397b175a1948273b753b781403121303210b397b7859475b175819395739173b7538571847143712130b397b7854375917597839873857381738073b7539753925350435371437132717031
private theorem box27919_6_gram112_checked : box27919_6_gram112.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram108_right = true :=
  Tree.checkToFrom_close_eq box27919_6_gram112_run (by decide +kernel)

def box27919_6_gram108 : Tree 12 := .split 1 0x5471 3 7 (101574657136443) box27919_6_gram109 box27919_6_gram112
private theorem box27919_6_gram108_checked : box27919_6_gram108.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram102_right = true :=
  Tree.checkToFrom_split_eq box27919_6_gram108_run box27919_6_gram108_left_eq box27919_6_gram108_right_eq box27919_6_gram109_checked box27919_6_gram112_checked

def box27919_6_gram102 : Tree 12 := .split 10 0x4251321021303210978321309875978397533271 1 7 (-78285928836312) box27919_6_gram103 box27919_6_gram108
private theorem box27919_6_gram102_checked : box27919_6_gram102.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram82_right = true :=
  Tree.checkToFrom_split_eq box27919_6_gram102_run box27919_6_gram102_left_eq box27919_6_gram102_right_eq box27919_6_gram103_checked box27919_6_gram108_checked

def box27919_6_gram82 : Tree 12 := .split 3 0x857185415471 3 7 (89930292986377) box27919_6_gram83 box27919_6_gram102
theorem box27919_6_gram82_checked : box27919_6_gram82.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram66_right = true :=
  Tree.checkToFrom_split_eq box27919_6_gram82_run box27919_6_gram82_left_eq box27919_6_gram82_right_eq box27919_6_gram83_checked box27919_6_gram102_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
