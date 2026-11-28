module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box07.Bounds

/-! # Gram checks for row 27919 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27919_7_gram93_run : box27919_7_gram92_left.bind (run row27919Orientation.signs 0 0x0) = box27919_7_gram92_left :=
  run_from_zero row27919Orientation.signs 0 box27919_7_gram92_left

private def box27919_7_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram92_left 0 0 1 7 (-79145591760654) false).map Grid.toRows)
private def box27919_7_gram93_left : Option (Grid 12) := box27919_7_gram93_leftRows.map Grid.ofRows
private theorem box27919_7_gram93_left_eq : splitChild? row27919Orientation.signs box27919_7_gram92_left 0 0 1 7 (-79145591760654) false = box27919_7_gram93_left := by decide +kernel

private def box27919_7_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram92_left 0 0 1 7 (-79145591760654) true).map Grid.toRows)
private def box27919_7_gram93_right : Option (Grid 12) := box27919_7_gram93_rightRows.map Grid.ofRows
private theorem box27919_7_gram93_right_eq : splitChild? row27919Orientation.signs box27919_7_gram92_left 0 0 1 7 (-79145591760654) true = box27919_7_gram93_right := by decide +kernel

private def box27919_7_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram93_left.bind (run row27919Orientation.signs 4 0x4375547153713271))).map Grid.toRows)
private def box27919_7_gram94_run0 : Option (Grid 12) := box27919_7_gram94_run0Rows.map Grid.ofRows
private theorem box27919_7_gram94_run0_eq : (box27919_7_gram93_left.bind (run row27919Orientation.signs 4 0x4375547153713271)) = box27919_7_gram94_run0 := by decide +kernel

private theorem box27919_7_gram94_run : box27919_7_gram93_left.bind (run row27919Orientation.signs 4 0x4375547153713271) = box27919_7_gram94_run0 :=
  box27919_7_gram94_run0_eq

private def box27919_7_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram94_run0 0 0 3 7 (79145591760653) false).map Grid.toRows)
private def box27919_7_gram94_left : Option (Grid 12) := box27919_7_gram94_leftRows.map Grid.ofRows
private theorem box27919_7_gram94_left_eq : splitChild? row27919Orientation.signs box27919_7_gram94_run0 0 0 3 7 (79145591760653) false = box27919_7_gram94_left := by decide +kernel

private def box27919_7_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram94_run0 0 0 3 7 (79145591760653) true).map Grid.toRows)
private def box27919_7_gram94_right : Option (Grid 12) := box27919_7_gram94_rightRows.map Grid.ofRows
private theorem box27919_7_gram94_right_eq : splitChild? row27919Orientation.signs box27919_7_gram94_run0 0 0 3 7 (79145591760653) true = box27919_7_gram94_right := by decide +kernel

private def box27919_7_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram94_left.bind (run row27919Orientation.signs 10 0x9783987397535341987097838073975343717031))).map Grid.toRows)
private def box27919_7_gram95_run0 : Option (Grid 12) := box27919_7_gram95_run0Rows.map Grid.ofRows
private theorem box27919_7_gram95_run0_eq : (box27919_7_gram94_left.bind (run row27919Orientation.signs 10 0x9783987397535341987097838073975343717031)) = box27919_7_gram95_run0 := by decide +kernel

private theorem box27919_7_gram95_run : box27919_7_gram94_left.bind (run row27919Orientation.signs 10 0x9783987397535341987097838073975343717031) = box27919_7_gram95_run0 :=
  box27919_7_gram95_run0_eq

private def box27919_7_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram95_run0 0 0 1 7 (-84945490789442) false).map Grid.toRows)
private def box27919_7_gram95_left : Option (Grid 12) := box27919_7_gram95_leftRows.map Grid.ofRows
private theorem box27919_7_gram95_left_eq : splitChild? row27919Orientation.signs box27919_7_gram95_run0 0 0 1 7 (-84945490789442) false = box27919_7_gram95_left := by decide +kernel

private def box27919_7_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram95_run0 0 0 1 7 (-84945490789442) true).map Grid.toRows)
private def box27919_7_gram95_right : Option (Grid 12) := box27919_7_gram95_rightRows.map Grid.ofRows
private theorem box27919_7_gram95_right_eq : splitChild? row27919Orientation.signs box27919_7_gram95_run0 0 0 1 7 (-84945490789442) true = box27919_7_gram95_right := by decide +kernel

private def box27919_7_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram95_left.bind (run row27919Orientation.signs 25 0xa593a543a352a395a295a593a2539253a543a352a394a57452739453a79153413270a1949173945354715371437132717031))).map Grid.toRows)
private def box27919_7_gram96_run0 : Option (Grid 12) := box27919_7_gram96_run0Rows.map Grid.ofRows
private theorem box27919_7_gram96_run0_eq : (box27919_7_gram95_left.bind (run row27919Orientation.signs 25 0xa593a543a352a395a295a593a2539253a543a352a394a57452739453a79153413270a1949173945354715371437132717031)) = box27919_7_gram96_run0 := by decide +kernel

private theorem box27919_7_gram96_run : box27919_7_gram95_left.bind (run row27919Orientation.signs 25 0xa593a543a352a395a295a593a2539253a543a352a394a57452739453a79153413270a1949173945354715371437132717031) = box27919_7_gram96_run0 :=
  box27919_7_gram96_run0_eq

def box27919_7_gram96 : Tree 12 := .close 25 0xa593a543a352a395a295a593a2539253a543a352a394a57452739453a79153413270a1949173945354715371437132717031
private theorem box27919_7_gram96_checked : box27919_7_gram96.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram95_left = true :=
  Tree.checkToFrom_close_eq box27919_7_gram96_run (by decide +kernel)

private def box27919_7_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram95_right.bind (run row27919Orientation.signs 32 0xa143a152a53252713271213032a5a395a295a574a793a593a253a352a593a2539253a543a352a57452739753a79153413270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_7_gram97_run0 : Option (Grid 12) := box27919_7_gram97_run0Rows.map Grid.ofRows
private theorem box27919_7_gram97_run0_eq : (box27919_7_gram95_right.bind (run row27919Orientation.signs 32 0xa143a152a53252713271213032a5a395a295a574a793a593a253a352a593a2539253a543a352a57452739753a79153413270a1949173975394535471537143717031)) = box27919_7_gram97_run0 := by decide +kernel

private def box27919_7_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram97_run0.bind (run row27919Orientation.signs 1 0xa143))).map Grid.toRows)
private def box27919_7_gram97_run32 : Option (Grid 12) := box27919_7_gram97_run32Rows.map Grid.ofRows
private theorem box27919_7_gram97_run32_eq : (box27919_7_gram97_run0.bind (run row27919Orientation.signs 1 0xa143)) = box27919_7_gram97_run32 := by decide +kernel

private theorem box27919_7_gram97_run : box27919_7_gram95_right.bind (run row27919Orientation.signs 33 0xa143a152a53252713271213032a5a395a295a574a793a593a253a352a593a2539253a543a352a57452739753a79153413270a1949173975394535471537143717031) = box27919_7_gram97_run32 :=
  run_from_eq row27919Orientation.signs 32 1 0xa143a152a53252713271213032a5a395a295a574a793a593a253a352a593a2539253a543a352a57452739753a79153413270a1949173975394535471537143717031 box27919_7_gram97_run0_eq (box27919_7_gram97_run32_eq)

def box27919_7_gram97 : Tree 12 := .close 33 0xa143a152a53252713271213032a5a395a295a574a793a593a253a352a593a2539253a543a352a57452739753a79153413270a1949173975394535471537143717031
private theorem box27919_7_gram97_checked : box27919_7_gram97.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram95_right = true :=
  Tree.checkToFrom_close_eq box27919_7_gram97_run (by decide +kernel)

def box27919_7_gram95 : Tree 12 := .split 10 0x9783987397535341987097838073975343717031 1 7 (-84945490789442) box27919_7_gram96 box27919_7_gram97
private theorem box27919_7_gram95_checked : box27919_7_gram95.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram94_left = true :=
  Tree.checkToFrom_split_eq box27919_7_gram95_run box27919_7_gram95_left_eq box27919_7_gram95_right_eq box27919_7_gram96_checked box27919_7_gram97_checked

private def box27919_7_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram94_right.bind (run row27919Orientation.signs 6 0x978398759783857397533271))).map Grid.toRows)
private def box27919_7_gram98_run0 : Option (Grid 12) := box27919_7_gram98_run0Rows.map Grid.ofRows
private theorem box27919_7_gram98_run0_eq : (box27919_7_gram94_right.bind (run row27919Orientation.signs 6 0x978398759783857397533271)) = box27919_7_gram98_run0 := by decide +kernel

private theorem box27919_7_gram98_run : box27919_7_gram94_right.bind (run row27919Orientation.signs 6 0x978398759783857397533271) = box27919_7_gram98_run0 :=
  box27919_7_gram98_run0_eq

private def box27919_7_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram98_run0 0 0 1 7 (-84945490789442) false).map Grid.toRows)
private def box27919_7_gram98_left : Option (Grid 12) := box27919_7_gram98_leftRows.map Grid.ofRows
private theorem box27919_7_gram98_left_eq : splitChild? row27919Orientation.signs box27919_7_gram98_run0 0 0 1 7 (-84945490789442) false = box27919_7_gram98_left := by decide +kernel

private def box27919_7_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram98_run0 0 0 1 7 (-84945490789442) true).map Grid.toRows)
private def box27919_7_gram98_right : Option (Grid 12) := box27919_7_gram98_rightRows.map Grid.ofRows
private theorem box27919_7_gram98_right_eq : splitChild? row27919Orientation.signs box27919_7_gram98_run0 0 0 1 7 (-84945490789442) true = box27919_7_gram98_right := by decide +kernel

private def box27919_7_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram98_left.bind (run row27919Orientation.signs 16 0x3210b175b781827121303210b175b78585718471403121308173547143713271))).map Grid.toRows)
private def box27919_7_gram99_run0 : Option (Grid 12) := box27919_7_gram99_run0Rows.map Grid.ofRows
private theorem box27919_7_gram99_run0_eq : (box27919_7_gram98_left.bind (run row27919Orientation.signs 16 0x3210b175b781827121303210b175b78585718471403121308173547143713271)) = box27919_7_gram99_run0 := by decide +kernel

private theorem box27919_7_gram99_run : box27919_7_gram98_left.bind (run row27919Orientation.signs 16 0x3210b175b781827121303210b175b78585718471403121308173547143713271) = box27919_7_gram99_run0 :=
  box27919_7_gram99_run0_eq

private def box27919_7_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram99_run0 0 0 3 7 (84945490789440) false).map Grid.toRows)
private def box27919_7_gram99_left : Option (Grid 12) := box27919_7_gram99_leftRows.map Grid.ofRows
private theorem box27919_7_gram99_left_eq : splitChild? row27919Orientation.signs box27919_7_gram99_run0 0 0 3 7 (84945490789440) false = box27919_7_gram99_left := by decide +kernel

private def box27919_7_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram99_run0 0 0 3 7 (84945490789440) true).map Grid.toRows)
private def box27919_7_gram99_right : Option (Grid 12) := box27919_7_gram99_rightRows.map Grid.ofRows
private theorem box27919_7_gram99_right_eq : splitChild? row27919Orientation.signs box27919_7_gram99_run0 0 0 3 7 (84945490789440) true = box27919_7_gram99_right := by decide +kernel

private def box27919_7_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram99_left.bind (run row27919Orientation.signs 32 0xa593a543a352a590a395a543a062a291a2818271a841a5415341a041218092703270a8b952875087a394a1946084987382739173817390738073975394539253537143717031))).map Grid.toRows)
private def box27919_7_gram100_run0 : Option (Grid 12) := box27919_7_gram100_run0Rows.map Grid.ofRows
private theorem box27919_7_gram100_run0_eq : (box27919_7_gram99_left.bind (run row27919Orientation.signs 32 0xa593a543a352a590a395a543a062a291a2818271a841a5415341a041218092703270a8b952875087a394a1946084987382739173817390738073975394539253537143717031)) = box27919_7_gram100_run0 := by decide +kernel

private def box27919_7_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram100_run0.bind (run row27919Orientation.signs 3 0xa593a543a352))).map Grid.toRows)
private def box27919_7_gram100_run32 : Option (Grid 12) := box27919_7_gram100_run32Rows.map Grid.ofRows
private theorem box27919_7_gram100_run32_eq : (box27919_7_gram100_run0.bind (run row27919Orientation.signs 3 0xa593a543a352)) = box27919_7_gram100_run32 := by decide +kernel

private theorem box27919_7_gram100_run : box27919_7_gram99_left.bind (run row27919Orientation.signs 35 0xa593a543a352a590a395a543a062a291a2818271a841a5415341a041218092703270a8b952875087a394a1946084987382739173817390738073975394539253537143717031) = box27919_7_gram100_run32 :=
  run_from_eq row27919Orientation.signs 32 3 0xa593a543a352a590a395a543a062a291a2818271a841a5415341a041218092703270a8b952875087a394a1946084987382739173817390738073975394539253537143717031 box27919_7_gram100_run0_eq (box27919_7_gram100_run32_eq)

def box27919_7_gram100 : Tree 12 := .close 35 0xa593a543a352a590a395a543a062a291a2818271a841a5415341a041218092703270a8b952875087a394a1946084987382739173817390738073975394539253537143717031
private theorem box27919_7_gram100_checked : box27919_7_gram100.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram99_left = true :=
  Tree.checkToFrom_close_eq box27919_7_gram100_run (by decide +kernel)

private def box27919_7_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram99_right.bind (run row27919Orientation.signs 29 0x32a5a395a593a543a352321052b6a395a394a5746582a791b281827152712180a194978385738273917381738073975394535371437132717031))).map Grid.toRows)
private def box27919_7_gram101_run0 : Option (Grid 12) := box27919_7_gram101_run0Rows.map Grid.ofRows
private theorem box27919_7_gram101_run0_eq : (box27919_7_gram99_right.bind (run row27919Orientation.signs 29 0x32a5a395a593a543a352321052b6a395a394a5746582a791b281827152712180a194978385738273917381738073975394535371437132717031)) = box27919_7_gram101_run0 := by decide +kernel

private theorem box27919_7_gram101_run : box27919_7_gram99_right.bind (run row27919Orientation.signs 29 0x32a5a395a593a543a352321052b6a395a394a5746582a791b281827152712180a194978385738273917381738073975394535371437132717031) = box27919_7_gram101_run0 :=
  box27919_7_gram101_run0_eq

def box27919_7_gram101 : Tree 12 := .close 29 0x32a5a395a593a543a352321052b6a395a394a5746582a791b281827152712180a194978385738273917381738073975394535371437132717031
private theorem box27919_7_gram101_checked : box27919_7_gram101.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram99_right = true :=
  Tree.checkToFrom_close_eq box27919_7_gram101_run (by decide +kernel)

def box27919_7_gram99 : Tree 12 := .split 16 0x3210b175b781827121303210b175b78585718471403121308173547143713271 3 7 (84945490789440) box27919_7_gram100 box27919_7_gram101
private theorem box27919_7_gram99_checked : box27919_7_gram99.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram98_left = true :=
  Tree.checkToFrom_split_eq box27919_7_gram99_run box27919_7_gram99_left_eq box27919_7_gram99_right_eq box27919_7_gram100_checked box27919_7_gram101_checked

private def box27919_7_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram98_right.bind (run row27919Orientation.signs 10 0x8271b175b781b175b78585713270817354717031))).map Grid.toRows)
private def box27919_7_gram102_run0 : Option (Grid 12) := box27919_7_gram102_run0Rows.map Grid.ofRows
private theorem box27919_7_gram102_run0_eq : (box27919_7_gram98_right.bind (run row27919Orientation.signs 10 0x8271b175b781b175b78585713270817354717031)) = box27919_7_gram102_run0 := by decide +kernel

private theorem box27919_7_gram102_run : box27919_7_gram98_right.bind (run row27919Orientation.signs 10 0x8271b175b781b175b78585713270817354717031) = box27919_7_gram102_run0 :=
  box27919_7_gram102_run0_eq

private def box27919_7_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram102_run0 0 0 3 7 (84945490789440) false).map Grid.toRows)
private def box27919_7_gram102_left : Option (Grid 12) := box27919_7_gram102_leftRows.map Grid.ofRows
private theorem box27919_7_gram102_left_eq : splitChild? row27919Orientation.signs box27919_7_gram102_run0 0 0 3 7 (84945490789440) false = box27919_7_gram102_left := by decide +kernel

private def box27919_7_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram102_run0 0 0 3 7 (84945490789440) true).map Grid.toRows)
private def box27919_7_gram102_right : Option (Grid 12) := box27919_7_gram102_rightRows.map Grid.ofRows
private theorem box27919_7_gram102_right_eq : splitChild? row27919Orientation.signs box27919_7_gram102_run0 0 0 3 7 (84945490789440) true = box27919_7_gram102_right := by decide +kernel

private def box27919_7_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram102_left.bind (run row27919Orientation.signs 25 0xa154a593a193a543a143a352a395a574a27452739173a791534142803270a194978382739173807397539453537143717031))).map Grid.toRows)
private def box27919_7_gram103_run0 : Option (Grid 12) := box27919_7_gram103_run0Rows.map Grid.ofRows
private theorem box27919_7_gram103_run0_eq : (box27919_7_gram102_left.bind (run row27919Orientation.signs 25 0xa154a593a193a543a143a352a395a574a27452739173a791534142803270a194978382739173807397539453537143717031)) = box27919_7_gram103_run0 := by decide +kernel

private theorem box27919_7_gram103_run : box27919_7_gram102_left.bind (run row27919Orientation.signs 25 0xa154a593a193a543a143a352a395a574a27452739173a791534142803270a194978382739173807397539453537143717031) = box27919_7_gram103_run0 :=
  box27919_7_gram103_run0_eq

def box27919_7_gram103 : Tree 12 := .close 25 0xa154a593a193a543a143a352a395a574a27452739173a791534142803270a194978382739173807397539453537143717031
private theorem box27919_7_gram103_checked : box27919_7_gram103.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram102_left = true :=
  Tree.checkToFrom_close_eq box27919_7_gram103_run (by decide +kernel)

private def box27919_7_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram102_right.bind (run row27919Orientation.signs 32 0xa154a593a193a543a352a521218052b6a395a574a274a1746582a791b28185718271428021803270a194978382735273917381738073975394535371437132717031))).map Grid.toRows)
private def box27919_7_gram104_run0 : Option (Grid 12) := box27919_7_gram104_run0Rows.map Grid.ofRows
private theorem box27919_7_gram104_run0_eq : (box27919_7_gram102_right.bind (run row27919Orientation.signs 32 0xa154a593a193a543a352a521218052b6a395a574a274a1746582a791b28185718271428021803270a194978382735273917381738073975394535371437132717031)) = box27919_7_gram104_run0 := by decide +kernel

private def box27919_7_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram104_run0.bind (run row27919Orientation.signs 1 0xa154))).map Grid.toRows)
private def box27919_7_gram104_run32 : Option (Grid 12) := box27919_7_gram104_run32Rows.map Grid.ofRows
private theorem box27919_7_gram104_run32_eq : (box27919_7_gram104_run0.bind (run row27919Orientation.signs 1 0xa154)) = box27919_7_gram104_run32 := by decide +kernel

private theorem box27919_7_gram104_run : box27919_7_gram102_right.bind (run row27919Orientation.signs 33 0xa154a593a193a543a352a521218052b6a395a574a274a1746582a791b28185718271428021803270a194978382735273917381738073975394535371437132717031) = box27919_7_gram104_run32 :=
  run_from_eq row27919Orientation.signs 32 1 0xa154a593a193a543a352a521218052b6a395a574a274a1746582a791b28185718271428021803270a194978382735273917381738073975394535371437132717031 box27919_7_gram104_run0_eq (box27919_7_gram104_run32_eq)

def box27919_7_gram104 : Tree 12 := .close 33 0xa154a593a193a543a352a521218052b6a395a574a274a1746582a791b28185718271428021803270a194978382735273917381738073975394535371437132717031
private theorem box27919_7_gram104_checked : box27919_7_gram104.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram102_right = true :=
  Tree.checkToFrom_close_eq box27919_7_gram104_run (by decide +kernel)

def box27919_7_gram102 : Tree 12 := .split 10 0x8271b175b781b175b78585713270817354717031 3 7 (84945490789440) box27919_7_gram103 box27919_7_gram104
private theorem box27919_7_gram102_checked : box27919_7_gram102.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram98_right = true :=
  Tree.checkToFrom_split_eq box27919_7_gram102_run box27919_7_gram102_left_eq box27919_7_gram102_right_eq box27919_7_gram103_checked box27919_7_gram104_checked

def box27919_7_gram98 : Tree 12 := .split 6 0x978398759783857397533271 1 7 (-84945490789442) box27919_7_gram99 box27919_7_gram102
private theorem box27919_7_gram98_checked : box27919_7_gram98.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram94_right = true :=
  Tree.checkToFrom_split_eq box27919_7_gram98_run box27919_7_gram98_left_eq box27919_7_gram98_right_eq box27919_7_gram99_checked box27919_7_gram102_checked

def box27919_7_gram94 : Tree 12 := .split 4 0x4375547153713271 3 7 (79145591760653) box27919_7_gram95 box27919_7_gram98
private theorem box27919_7_gram94_checked : box27919_7_gram94.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram93_left = true :=
  Tree.checkToFrom_split_eq box27919_7_gram94_run box27919_7_gram94_left_eq box27919_7_gram94_right_eq box27919_7_gram95_checked box27919_7_gram98_checked

private def box27919_7_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram93_right.bind (run row27919Orientation.signs 11 0x91739753534143714375978381739853857153717031))).map Grid.toRows)
private def box27919_7_gram105_run0 : Option (Grid 12) := box27919_7_gram105_run0Rows.map Grid.ofRows
private theorem box27919_7_gram105_run0_eq : (box27919_7_gram93_right.bind (run row27919Orientation.signs 11 0x91739753534143714375978381739853857153717031)) = box27919_7_gram105_run0 := by decide +kernel

private theorem box27919_7_gram105_run : box27919_7_gram93_right.bind (run row27919Orientation.signs 11 0x91739753534143714375978381739853857153717031) = box27919_7_gram105_run0 :=
  box27919_7_gram105_run0_eq

private def box27919_7_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram105_run0 0 0 3 7 (79145591760653) false).map Grid.toRows)
private def box27919_7_gram105_left : Option (Grid 12) := box27919_7_gram105_leftRows.map Grid.ofRows
private theorem box27919_7_gram105_left_eq : splitChild? row27919Orientation.signs box27919_7_gram105_run0 0 0 3 7 (79145591760653) false = box27919_7_gram105_left := by decide +kernel

private def box27919_7_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram105_run0 0 0 3 7 (79145591760653) true).map Grid.toRows)
private def box27919_7_gram105_right : Option (Grid 12) := box27919_7_gram105_rightRows.map Grid.ofRows
private theorem box27919_7_gram105_right_eq : splitChild? row27919Orientation.signs box27919_7_gram105_run0 0 0 3 7 (79145591760653) true = box27919_7_gram105_right := by decide +kernel

private def box27919_7_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram105_left.bind (run row27919Orientation.signs 1 0x9871))).map Grid.toRows)
private def box27919_7_gram106_run0 : Option (Grid 12) := box27919_7_gram106_run0Rows.map Grid.ofRows
private theorem box27919_7_gram106_run0_eq : (box27919_7_gram105_left.bind (run row27919Orientation.signs 1 0x9871)) = box27919_7_gram106_run0 := by decide +kernel

private theorem box27919_7_gram106_run : box27919_7_gram105_left.bind (run row27919Orientation.signs 1 0x9871) = box27919_7_gram106_run0 :=
  box27919_7_gram106_run0_eq

private def box27919_7_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram106_run0 0 0 1 7 (-73345692731867) false).map Grid.toRows)
private def box27919_7_gram106_left : Option (Grid 12) := box27919_7_gram106_leftRows.map Grid.ofRows
private theorem box27919_7_gram106_left_eq : splitChild? row27919Orientation.signs box27919_7_gram106_run0 0 0 1 7 (-73345692731867) false = box27919_7_gram106_left := by decide +kernel

private def box27919_7_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram106_run0 0 0 1 7 (-73345692731867) true).map Grid.toRows)
private def box27919_7_gram106_right : Option (Grid 12) := box27919_7_gram106_rightRows.map Grid.ofRows
private theorem box27919_7_gram106_right_eq : splitChild? row27919Orientation.signs box27919_7_gram106_run0 0 0 1 7 (-73345692731867) true = box27919_7_gram106_right := by decide +kernel

private def box27919_7_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram106_left.bind (run row27919Orientation.signs 26 0x76536372b37576536372b781968161b8b785b17561849873917397538571847153413270b7858573817354715371437132717031))).map Grid.toRows)
private def box27919_7_gram107_run0 : Option (Grid 12) := box27919_7_gram107_run0Rows.map Grid.ofRows
private theorem box27919_7_gram107_run0_eq : (box27919_7_gram106_left.bind (run row27919Orientation.signs 26 0x76536372b37576536372b781968161b8b785b17561849873917397538571847153413270b7858573817354715371437132717031)) = box27919_7_gram107_run0 := by decide +kernel

private theorem box27919_7_gram107_run : box27919_7_gram106_left.bind (run row27919Orientation.signs 26 0x76536372b37576536372b781968161b8b785b17561849873917397538571847153413270b7858573817354715371437132717031) = box27919_7_gram107_run0 :=
  box27919_7_gram107_run0_eq

private def box27919_7_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram107_run0 0 0 3 7 (73345692731866) false).map Grid.toRows)
private def box27919_7_gram107_left : Option (Grid 12) := box27919_7_gram107_leftRows.map Grid.ofRows
private theorem box27919_7_gram107_left_eq : splitChild? row27919Orientation.signs box27919_7_gram107_run0 0 0 3 7 (73345692731866) false = box27919_7_gram107_left := by decide +kernel

private def box27919_7_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram107_run0 0 0 3 7 (73345692731866) true).map Grid.toRows)
private def box27919_7_gram107_right : Option (Grid 12) := box27919_7_gram107_rightRows.map Grid.ofRows
private theorem box27919_7_gram107_right_eq : splitChild? row27919Orientation.signs box27919_7_gram107_run0 0 0 3 7 (73345692731866) true = box27919_7_gram107_right := by decide +kernel

private def box27919_7_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram107_left.bind (run row27919Orientation.signs 32 0x53a2a59252a992b6a395a295b285a574a2749683857382735273b25392536372a79153414231327063b9b387b785a194857352739173217397537653945363725371437170313270))).map Grid.toRows)
private def box27919_7_gram108_run0 : Option (Grid 12) := box27919_7_gram108_run0Rows.map Grid.ofRows
private theorem box27919_7_gram108_run0_eq : (box27919_7_gram107_left.bind (run row27919Orientation.signs 32 0x53a2a59252a992b6a395a295b285a574a2749683857382735273b25392536372a79153414231327063b9b387b785a194857352739173217397537653945363725371437170313270)) = box27919_7_gram108_run0 := by decide +kernel

private def box27919_7_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram108_run0.bind (run row27919Orientation.signs 4 0x53a2a59252a992b6))).map Grid.toRows)
private def box27919_7_gram108_run32 : Option (Grid 12) := box27919_7_gram108_run32Rows.map Grid.ofRows
private theorem box27919_7_gram108_run32_eq : (box27919_7_gram108_run0.bind (run row27919Orientation.signs 4 0x53a2a59252a992b6)) = box27919_7_gram108_run32 := by decide +kernel

private theorem box27919_7_gram108_run : box27919_7_gram107_left.bind (run row27919Orientation.signs 36 0x53a2a59252a992b6a395a295b285a574a2749683857382735273b25392536372a79153414231327063b9b387b785a194857352739173217397537653945363725371437170313270) = box27919_7_gram108_run32 :=
  run_from_eq row27919Orientation.signs 32 4 0x53a2a59252a992b6a395a295b285a574a2749683857382735273b25392536372a79153414231327063b9b387b785a194857352739173217397537653945363725371437170313270 box27919_7_gram108_run0_eq (box27919_7_gram108_run32_eq)

def box27919_7_gram108 : Tree 12 := .close 36 0x53a2a59252a992b6a395a295b285a574a2749683857382735273b25392536372a79153414231327063b9b387b785a194857352739173217397537653945363725371437170313270
private theorem box27919_7_gram108_checked : box27919_7_gram108.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram107_left = true :=
  Tree.checkToFrom_close_eq box27919_7_gram108_run (by decide +kernel)

private def box27919_7_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram107_right.bind (run row27919Orientation.signs 19 0xa593a543a352a395a574a2745273a79142313270a19497839173217397539453537143717031))).map Grid.toRows)
private def box27919_7_gram109_run0 : Option (Grid 12) := box27919_7_gram109_run0Rows.map Grid.ofRows
private theorem box27919_7_gram109_run0_eq : (box27919_7_gram107_right.bind (run row27919Orientation.signs 19 0xa593a543a352a395a574a2745273a79142313270a19497839173217397539453537143717031)) = box27919_7_gram109_run0 := by decide +kernel

private theorem box27919_7_gram109_run : box27919_7_gram107_right.bind (run row27919Orientation.signs 19 0xa593a543a352a395a574a2745273a79142313270a19497839173217397539453537143717031) = box27919_7_gram109_run0 :=
  box27919_7_gram109_run0_eq

def box27919_7_gram109 : Tree 12 := .close 19 0xa593a543a352a395a574a2745273a79142313270a19497839173217397539453537143717031
private theorem box27919_7_gram109_checked : box27919_7_gram109.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram107_right = true :=
  Tree.checkToFrom_close_eq box27919_7_gram109_run (by decide +kernel)

def box27919_7_gram107 : Tree 12 := .split 26 0x76536372b37576536372b781968161b8b785b17561849873917397538571847153413270b7858573817354715371437132717031 3 7 (73345692731866) box27919_7_gram108 box27919_7_gram109
private theorem box27919_7_gram107_checked : box27919_7_gram107.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram106_left = true :=
  Tree.checkToFrom_split_eq box27919_7_gram107_run box27919_7_gram107_left_eq box27919_7_gram107_right_eq box27919_7_gram108_checked box27919_7_gram109_checked

private def box27919_7_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram106_right.bind (run row27919Orientation.signs 5 0x61845341547143717031))).map Grid.toRows)
private def box27919_7_gram110_run0 : Option (Grid 12) := box27919_7_gram110_run0Rows.map Grid.ofRows
private theorem box27919_7_gram110_run0_eq : (box27919_7_gram106_right.bind (run row27919Orientation.signs 5 0x61845341547143717031)) = box27919_7_gram110_run0 := by decide +kernel

private theorem box27919_7_gram110_run : box27919_7_gram106_right.bind (run row27919Orientation.signs 5 0x61845341547143717031) = box27919_7_gram110_run0 :=
  box27919_7_gram110_run0_eq

private def box27919_7_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram110_run0 0 0 3 7 (73345692731866) false).map Grid.toRows)
private def box27919_7_gram110_left : Option (Grid 12) := box27919_7_gram110_leftRows.map Grid.ofRows
private theorem box27919_7_gram110_left_eq : splitChild? row27919Orientation.signs box27919_7_gram110_run0 0 0 3 7 (73345692731866) false = box27919_7_gram110_left := by decide +kernel

private def box27919_7_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram110_run0 0 0 3 7 (73345692731866) true).map Grid.toRows)
private def box27919_7_gram110_right : Option (Grid 12) := box27919_7_gram110_rightRows.map Grid.ofRows
private theorem box27919_7_gram110_right_eq : splitChild? row27919Orientation.signs box27919_7_gram110_run0 0 0 3 7 (73345692731866) true = box27919_7_gram110_right := by decide +kernel

private def box27919_7_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram110_left.bind (run row27919Orientation.signs 23 0xa5323271213052a932a5a395a295a574a2749253a791534142313270a19452739173217397539453437170313270))).map Grid.toRows)
private def box27919_7_gram111_run0 : Option (Grid 12) := box27919_7_gram111_run0Rows.map Grid.ofRows
private theorem box27919_7_gram111_run0_eq : (box27919_7_gram110_left.bind (run row27919Orientation.signs 23 0xa5323271213052a932a5a395a295a574a2749253a791534142313270a19452739173217397539453437170313270)) = box27919_7_gram111_run0 := by decide +kernel

private theorem box27919_7_gram111_run : box27919_7_gram110_left.bind (run row27919Orientation.signs 23 0xa5323271213052a932a5a395a295a574a2749253a791534142313270a19452739173217397539453437170313270) = box27919_7_gram111_run0 :=
  box27919_7_gram111_run0_eq

def box27919_7_gram111 : Tree 12 := .close 23 0xa5323271213052a932a5a395a295a574a2749253a791534142313270a19452739173217397539453437170313270
private theorem box27919_7_gram111_checked : box27919_7_gram111.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram110_left = true :=
  Tree.checkToFrom_close_eq box27919_7_gram111_run (by decide +kernel)

private def box27919_7_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram110_right.bind (run row27919Orientation.signs 32 0xa592a53252a992b632a5a395a295b285a574a2748573827352739253a7919681534142313270a19497839873527391738173217397539453b25353714371327170313270))).map Grid.toRows)
private def box27919_7_gram112_run0 : Option (Grid 12) := box27919_7_gram112_run0Rows.map Grid.ofRows
private theorem box27919_7_gram112_run0_eq : (box27919_7_gram110_right.bind (run row27919Orientation.signs 32 0xa592a53252a992b632a5a395a295b285a574a2748573827352739253a7919681534142313270a19497839873527391738173217397539453b25353714371327170313270)) = box27919_7_gram112_run0 := by decide +kernel

private def box27919_7_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram112_run0.bind (run row27919Orientation.signs 2 0xa592a532))).map Grid.toRows)
private def box27919_7_gram112_run32 : Option (Grid 12) := box27919_7_gram112_run32Rows.map Grid.ofRows
private theorem box27919_7_gram112_run32_eq : (box27919_7_gram112_run0.bind (run row27919Orientation.signs 2 0xa592a532)) = box27919_7_gram112_run32 := by decide +kernel

private theorem box27919_7_gram112_run : box27919_7_gram110_right.bind (run row27919Orientation.signs 34 0xa592a53252a992b632a5a395a295b285a574a2748573827352739253a7919681534142313270a19497839873527391738173217397539453b25353714371327170313270) = box27919_7_gram112_run32 :=
  run_from_eq row27919Orientation.signs 32 2 0xa592a53252a992b632a5a395a295b285a574a2748573827352739253a7919681534142313270a19497839873527391738173217397539453b25353714371327170313270 box27919_7_gram112_run0_eq (box27919_7_gram112_run32_eq)

def box27919_7_gram112 : Tree 12 := .close 34 0xa592a53252a992b632a5a395a295b285a574a2748573827352739253a7919681534142313270a19497839873527391738173217397539453b25353714371327170313270
private theorem box27919_7_gram112_checked : box27919_7_gram112.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram110_right = true :=
  Tree.checkToFrom_close_eq box27919_7_gram112_run (by decide +kernel)

def box27919_7_gram110 : Tree 12 := .split 5 0x61845341547143717031 3 7 (73345692731866) box27919_7_gram111 box27919_7_gram112
private theorem box27919_7_gram110_checked : box27919_7_gram110.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram106_right = true :=
  Tree.checkToFrom_split_eq box27919_7_gram110_run box27919_7_gram110_left_eq box27919_7_gram110_right_eq box27919_7_gram111_checked box27919_7_gram112_checked

def box27919_7_gram106 : Tree 12 := .split 1 0x9871 1 7 (-73345692731867) box27919_7_gram107 box27919_7_gram110
private theorem box27919_7_gram106_checked : box27919_7_gram106.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram105_left = true :=
  Tree.checkToFrom_split_eq box27919_7_gram106_run box27919_7_gram106_left_eq box27919_7_gram106_right_eq box27919_7_gram107_checked box27919_7_gram110_checked

private def box27919_7_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram105_right.bind (run row27919Orientation.signs 8 0x97839873975342539871437132713270))).map Grid.toRows)
private def box27919_7_gram113_run0 : Option (Grid 12) := box27919_7_gram113_run0Rows.map Grid.ofRows
private theorem box27919_7_gram113_run0_eq : (box27919_7_gram105_right.bind (run row27919Orientation.signs 8 0x97839873975342539871437132713270)) = box27919_7_gram113_run0 := by decide +kernel

private theorem box27919_7_gram113_run : box27919_7_gram105_right.bind (run row27919Orientation.signs 8 0x97839873975342539871437132713270) = box27919_7_gram113_run0 :=
  box27919_7_gram113_run0_eq

private def box27919_7_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram113_run0 0 0 1 7 (-73345692731867) false).map Grid.toRows)
private def box27919_7_gram113_left : Option (Grid 12) := box27919_7_gram113_leftRows.map Grid.ofRows
private theorem box27919_7_gram113_left_eq : splitChild? row27919Orientation.signs box27919_7_gram113_run0 0 0 1 7 (-73345692731867) false = box27919_7_gram113_left := by decide +kernel

private def box27919_7_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram113_run0 0 0 1 7 (-73345692731867) true).map Grid.toRows)
private def box27919_7_gram113_right : Option (Grid 12) := box27919_7_gram113_rightRows.map Grid.ofRows
private theorem box27919_7_gram113_right_eq : splitChild? row27919Orientation.signs box27919_7_gram113_run0 0 0 1 7 (-73345692731867) true = box27919_7_gram113_right := by decide +kernel

private def box27919_7_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram113_left.bind (run row27919Orientation.signs 12 0x82712180b475b175b7858571827381738073547132717031))).map Grid.toRows)
private def box27919_7_gram114_run0 : Option (Grid 12) := box27919_7_gram114_run0Rows.map Grid.ofRows
private theorem box27919_7_gram114_run0_eq : (box27919_7_gram113_left.bind (run row27919Orientation.signs 12 0x82712180b475b175b7858571827381738073547132717031)) = box27919_7_gram114_run0 := by decide +kernel

private theorem box27919_7_gram114_run : box27919_7_gram113_left.bind (run row27919Orientation.signs 12 0x82712180b475b175b7858571827381738073547132717031) = box27919_7_gram114_run0 :=
  box27919_7_gram114_run0_eq

private def box27919_7_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram114_run0 0 0 3 7 (84945490789440) false).map Grid.toRows)
private def box27919_7_gram114_left : Option (Grid 12) := box27919_7_gram114_leftRows.map Grid.ofRows
private theorem box27919_7_gram114_left_eq : splitChild? row27919Orientation.signs box27919_7_gram114_run0 0 0 3 7 (84945490789440) false = box27919_7_gram114_left := by decide +kernel

private def box27919_7_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram114_run0 0 0 3 7 (84945490789440) true).map Grid.toRows)
private def box27919_7_gram114_right : Option (Grid 12) := box27919_7_gram114_rightRows.map Grid.ofRows
private theorem box27919_7_gram114_right_eq : splitChild? row27919Orientation.signs box27919_7_gram114_run0 0 0 3 7 (84945490789440) true = box27919_7_gram114_right := by decide +kernel

private def box27919_7_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram114_left.bind (run row27919Orientation.signs 32 0xa983a862a352a8918271a8212180a840862052b660b5a395a295a095b28592a4b084a574a274a1748273527392536582a891a7918571847182714271a0414031218032705087a1949783827352739173817380735073975394535371437170313270))).map Grid.toRows)
private def box27919_7_gram115_run0 : Option (Grid 12) := box27919_7_gram115_run0Rows.map Grid.ofRows
private theorem box27919_7_gram115_run0_eq : (box27919_7_gram114_left.bind (run row27919Orientation.signs 32 0xa983a862a352a8918271a8212180a840862052b660b5a395a295a095b28592a4b084a574a274a1748273527392536582a891a7918571847182714271a0414031218032705087a1949783827352739173817380735073975394535371437170313270)) = box27919_7_gram115_run0 := by decide +kernel

private def box27919_7_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram115_run0.bind (run row27919Orientation.signs 17 0xa983a862a352a8918271a8212180a840862052b660b5a395a295a095b28592a4b084))).map Grid.toRows)
private def box27919_7_gram115_run32 : Option (Grid 12) := box27919_7_gram115_run32Rows.map Grid.ofRows
private theorem box27919_7_gram115_run32_eq : (box27919_7_gram115_run0.bind (run row27919Orientation.signs 17 0xa983a862a352a8918271a8212180a840862052b660b5a395a295a095b28592a4b084)) = box27919_7_gram115_run32 := by decide +kernel

private theorem box27919_7_gram115_run : box27919_7_gram114_left.bind (run row27919Orientation.signs 49 0xa983a862a352a8918271a8212180a840862052b660b5a395a295a095b28592a4b084a574a274a1748273527392536582a891a7918571847182714271a0414031218032705087a1949783827352739173817380735073975394535371437170313270) = box27919_7_gram115_run32 :=
  run_from_eq row27919Orientation.signs 32 17 0xa983a862a352a8918271a8212180a840862052b660b5a395a295a095b28592a4b084a574a274a1748273527392536582a891a7918571847182714271a0414031218032705087a1949783827352739173817380735073975394535371437170313270 box27919_7_gram115_run0_eq (box27919_7_gram115_run32_eq)

def box27919_7_gram115 : Tree 12 := .close 49 0xa983a862a352a8918271a8212180a840862052b660b5a395a295a095b28592a4b084a574a274a1748273527392536582a891a7918571847182714271a0414031218032705087a1949783827352739173817380735073975394535371437170313270
private theorem box27919_7_gram115_checked : box27919_7_gram115.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram114_left = true :=
  Tree.checkToFrom_close_eq box27919_7_gram115_run (by decide +kernel)

private def box27919_7_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram114_right.bind (run row27919Orientation.signs 14 0x21b6b285618452736182857182712180327061b88173807353717031))).map Grid.toRows)
private def box27919_7_gram116_run0 : Option (Grid 12) := box27919_7_gram116_run0Rows.map Grid.ofRows
private theorem box27919_7_gram116_run0_eq : (box27919_7_gram114_right.bind (run row27919Orientation.signs 14 0x21b6b285618452736182857182712180327061b88173807353717031)) = box27919_7_gram116_run0 := by decide +kernel

private theorem box27919_7_gram116_run : box27919_7_gram114_right.bind (run row27919Orientation.signs 14 0x21b6b285618452736182857182712180327061b88173807353717031) = box27919_7_gram116_run0 :=
  box27919_7_gram116_run0_eq

def box27919_7_gram116 : Tree 12 := .close 14 0x21b6b285618452736182857182712180327061b88173807353717031
private theorem box27919_7_gram116_checked : box27919_7_gram116.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram114_right = true :=
  Tree.checkToFrom_close_eq box27919_7_gram116_run (by decide +kernel)

def box27919_7_gram114 : Tree 12 := .split 12 0x82712180b475b175b7858571827381738073547132717031 3 7 (84945490789440) box27919_7_gram115 box27919_7_gram116
private theorem box27919_7_gram114_checked : box27919_7_gram114.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram113_left = true :=
  Tree.checkToFrom_split_eq box27919_7_gram114_run box27919_7_gram114_left_eq box27919_7_gram114_right_eq box27919_7_gram115_checked box27919_7_gram116_checked

private def box27919_7_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram113_right.bind (run row27919Orientation.signs 32 0xa432a281a87143718271427132712130732032a5a395a574a174a893a793a593a753a253a543a352a395a574a274a593a352a79142712180a574a174a793a593a352a593a253a543a352a253a543a352a253a543a574a791a194827352739173975394535341327081738073547143717031))).map Grid.toRows)
private def box27919_7_gram117_run0 : Option (Grid 12) := box27919_7_gram117_run0Rows.map Grid.ofRows
private theorem box27919_7_gram117_run0_eq : (box27919_7_gram113_right.bind (run row27919Orientation.signs 32 0xa432a281a87143718271427132712130732032a5a395a574a174a893a793a593a753a253a543a352a395a574a274a593a352a79142712180a574a174a793a593a352a593a253a543a352a253a543a352a253a543a574a791a194827352739173975394535341327081738073547143717031)) = box27919_7_gram117_run0 := by decide +kernel

private def box27919_7_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram117_run0.bind (run row27919Orientation.signs 25 0xa432a281a87143718271427132712130732032a5a395a574a174a893a793a593a753a253a543a352a395a574a274a593a352))).map Grid.toRows)
private def box27919_7_gram117_run32 : Option (Grid 12) := box27919_7_gram117_run32Rows.map Grid.ofRows
private theorem box27919_7_gram117_run32_eq : (box27919_7_gram117_run0.bind (run row27919Orientation.signs 25 0xa432a281a87143718271427132712130732032a5a395a574a174a893a793a593a753a253a543a352a395a574a274a593a352)) = box27919_7_gram117_run32 := by decide +kernel

private theorem box27919_7_gram117_run : box27919_7_gram113_right.bind (run row27919Orientation.signs 57 0xa432a281a87143718271427132712130732032a5a395a574a174a893a793a593a753a253a543a352a395a574a274a593a352a79142712180a574a174a793a593a352a593a253a543a352a253a543a352a253a543a574a791a194827352739173975394535341327081738073547143717031) = box27919_7_gram117_run32 :=
  run_from_eq row27919Orientation.signs 32 25 0xa432a281a87143718271427132712130732032a5a395a574a174a893a793a593a753a253a543a352a395a574a274a593a352a79142712180a574a174a793a593a352a593a253a543a352a253a543a352a253a543a574a791a194827352739173975394535341327081738073547143717031 box27919_7_gram117_run0_eq (box27919_7_gram117_run32_eq)

def box27919_7_gram117 : Tree 12 := .close 57 0xa432a281a87143718271427132712130732032a5a395a574a174a893a793a593a753a253a543a352a395a574a274a593a352a79142712180a574a174a793a593a352a593a253a543a352a253a543a352a253a543a574a791a194827352739173975394535341327081738073547143717031
private theorem box27919_7_gram117_checked : box27919_7_gram117.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram113_right = true :=
  Tree.checkToFrom_close_eq box27919_7_gram117_run (by decide +kernel)

def box27919_7_gram113 : Tree 12 := .split 8 0x97839873975342539871437132713270 1 7 (-73345692731867) box27919_7_gram114 box27919_7_gram117
private theorem box27919_7_gram113_checked : box27919_7_gram113.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram105_right = true :=
  Tree.checkToFrom_split_eq box27919_7_gram113_run box27919_7_gram113_left_eq box27919_7_gram113_right_eq box27919_7_gram114_checked box27919_7_gram117_checked

def box27919_7_gram105 : Tree 12 := .split 11 0x91739753534143714375978381739853857153717031 3 7 (79145591760653) box27919_7_gram106 box27919_7_gram113
private theorem box27919_7_gram105_checked : box27919_7_gram105.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram93_right = true :=
  Tree.checkToFrom_split_eq box27919_7_gram105_run box27919_7_gram105_left_eq box27919_7_gram105_right_eq box27919_7_gram106_checked box27919_7_gram113_checked

def box27919_7_gram93 : Tree 12 := .split 0 0x0 1 7 (-79145591760654) box27919_7_gram94 box27919_7_gram105
theorem box27919_7_gram93_checked : box27919_7_gram93.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram92_left = true :=
  Tree.checkToFrom_split_eq box27919_7_gram93_run box27919_7_gram93_left_eq box27919_7_gram93_right_eq box27919_7_gram94_checked box27919_7_gram105_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
