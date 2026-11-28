module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram90_left.bind (run row27686Orientation.signs 2 0x75a3a073))).map Grid.toRows)
private def box27686_14_gram91_run0 : Option (Grid 12) := box27686_14_gram91_run0Rows.map Grid.ofRows
private theorem box27686_14_gram91_run0_eq : (box27686_14_gram90_left.bind (run row27686Orientation.signs 2 0x75a3a073)) = box27686_14_gram91_run0 := by decide +kernel

private theorem box27686_14_gram91_run : box27686_14_gram90_left.bind (run row27686Orientation.signs 2 0x75a3a073) = box27686_14_gram91_run0 :=
  box27686_14_gram91_run0_eq

private def box27686_14_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram91_run0 0 0 1 10 (160205639698576) false).map Grid.toRows)
private def box27686_14_gram91_left : Option (Grid 12) := box27686_14_gram91_leftRows.map Grid.ofRows
private theorem box27686_14_gram91_left_eq : splitChild? row27686Orientation.signs box27686_14_gram91_run0 0 0 1 10 (160205639698576) false = box27686_14_gram91_left := by decide +kernel

private def box27686_14_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram91_run0 0 0 1 10 (160205639698576) true).map Grid.toRows)
private def box27686_14_gram91_right : Option (Grid 12) := box27686_14_gram91_rightRows.map Grid.ofRows
private theorem box27686_14_gram91_right_eq : splitChild? row27686Orientation.signs box27686_14_gram91_run0 0 0 1 10 (160205639698576) true = box27686_14_gram91_right := by decide +kernel

private theorem box27686_14_gram92_run : box27686_14_gram91_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram91_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram91_left

private def box27686_14_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram91_left 0 0 1 7 (-160205639698577) false).map Grid.toRows)
private def box27686_14_gram92_left : Option (Grid 12) := box27686_14_gram92_leftRows.map Grid.ofRows
private theorem box27686_14_gram92_left_eq : splitChild? row27686Orientation.signs box27686_14_gram91_left 0 0 1 7 (-160205639698577) false = box27686_14_gram92_left := by decide +kernel

private def box27686_14_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram91_left 0 0 1 7 (-160205639698577) true).map Grid.toRows)
private def box27686_14_gram92_right : Option (Grid 12) := box27686_14_gram92_rightRows.map Grid.ofRows
private theorem box27686_14_gram92_right_eq : splitChild? row27686Orientation.signs box27686_14_gram91_left 0 0 1 7 (-160205639698577) true = box27686_14_gram92_right := by decide +kernel

private def box27686_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram92_left.bind (run row27686Orientation.signs 5 0x91744351547175417031))).map Grid.toRows)
private def box27686_14_gram93_run0 : Option (Grid 12) := box27686_14_gram93_run0Rows.map Grid.ofRows
private theorem box27686_14_gram93_run0_eq : (box27686_14_gram92_left.bind (run row27686Orientation.signs 5 0x91744351547175417031)) = box27686_14_gram93_run0 := by decide +kernel

private theorem box27686_14_gram93_run : box27686_14_gram92_left.bind (run row27686Orientation.signs 5 0x91744351547175417031) = box27686_14_gram93_run0 :=
  box27686_14_gram93_run0_eq

private def box27686_14_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram93_run0 0 0 3 7 (-56688963394325) false).map Grid.toRows)
private def box27686_14_gram93_left : Option (Grid 12) := box27686_14_gram93_leftRows.map Grid.ofRows
private theorem box27686_14_gram93_left_eq : splitChild? row27686Orientation.signs box27686_14_gram93_run0 0 0 3 7 (-56688963394325) false = box27686_14_gram93_left := by decide +kernel

private def box27686_14_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram93_run0 0 0 3 7 (-56688963394325) true).map Grid.toRows)
private def box27686_14_gram93_right : Option (Grid 12) := box27686_14_gram93_rightRows.map Grid.ofRows
private theorem box27686_14_gram93_right_eq : splitChild? row27686Orientation.signs box27686_14_gram93_run0 0 0 3 7 (-56688963394325) true = box27686_14_gram93_right := by decide +kernel

private def box27686_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram93_left.bind (run row27686Orientation.signs 32 0x41734371713073a887937341703198709740713087a380a39073407380917341a04170314031a470a370914071309173a07343717341a04170314031a470713043717341a041437097407130435170317130a07354a1a47170317130))).map Grid.toRows)
private def box27686_14_gram94_run0 : Option (Grid 12) := box27686_14_gram94_run0Rows.map Grid.ofRows
private theorem box27686_14_gram94_run0_eq : (box27686_14_gram93_left.bind (run row27686Orientation.signs 32 0x41734371713073a887937341703198709740713087a380a39073407380917341a04170314031a470a370914071309173a07343717341a04170314031a470713043717341a041437097407130435170317130a07354a1a47170317130)) = box27686_14_gram94_run0 := by decide +kernel

private def box27686_14_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram94_run0.bind (run row27686Orientation.signs 14 0x41734371713073a887937341703198709740713087a380a390734073))).map Grid.toRows)
private def box27686_14_gram94_run32 : Option (Grid 12) := box27686_14_gram94_run32Rows.map Grid.ofRows
private theorem box27686_14_gram94_run32_eq : (box27686_14_gram94_run0.bind (run row27686Orientation.signs 14 0x41734371713073a887937341703198709740713087a380a390734073)) = box27686_14_gram94_run32 := by decide +kernel

private theorem box27686_14_gram94_run : box27686_14_gram93_left.bind (run row27686Orientation.signs 46 0x41734371713073a887937341703198709740713087a380a39073407380917341a04170314031a470a370914071309173a07343717341a04170314031a470713043717341a041437097407130435170317130a07354a1a47170317130) = box27686_14_gram94_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x41734371713073a887937341703198709740713087a380a39073407380917341a04170314031a470a370914071309173a07343717341a04170314031a470713043717341a041437097407130435170317130a07354a1a47170317130 box27686_14_gram94_run0_eq (box27686_14_gram94_run32_eq)

def box27686_14_gram94 : Tree 12 := .close 46 0x41734371713073a887937341703198709740713087a380a39073407380917341a04170314031a470a370914071309173a07343717341a04170314031a470713043717341a041437097407130435170317130a07354a1a47170317130
private theorem box27686_14_gram94_checked : box27686_14_gram94.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram93_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram94_run (by decide +kernel)

private def box27686_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram93_right.bind (run row27686Orientation.signs 20 0x8091a471437197407130917390737031403197407130907343717031403143709740713070317130))).map Grid.toRows)
private def box27686_14_gram95_run0 : Option (Grid 12) := box27686_14_gram95_run0Rows.map Grid.ofRows
private theorem box27686_14_gram95_run0_eq : (box27686_14_gram93_right.bind (run row27686Orientation.signs 20 0x8091a471437197407130917390737031403197407130907343717031403143709740713070317130)) = box27686_14_gram95_run0 := by decide +kernel

private theorem box27686_14_gram95_run : box27686_14_gram93_right.bind (run row27686Orientation.signs 20 0x8091a471437197407130917390737031403197407130907343717031403143709740713070317130) = box27686_14_gram95_run0 :=
  box27686_14_gram95_run0_eq

private def box27686_14_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram95_run0 0 0 1 10 (137029133327610) false).map Grid.toRows)
private def box27686_14_gram95_left : Option (Grid 12) := box27686_14_gram95_leftRows.map Grid.ofRows
private theorem box27686_14_gram95_left_eq : splitChild? row27686Orientation.signs box27686_14_gram95_run0 0 0 1 10 (137029133327610) false = box27686_14_gram95_left := by decide +kernel

private def box27686_14_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram95_run0 0 0 1 10 (137029133327610) true).map Grid.toRows)
private def box27686_14_gram95_right : Option (Grid 12) := box27686_14_gram95_rightRows.map Grid.ofRows
private theorem box27686_14_gram95_right_eq : splitChild? row27686Orientation.signs box27686_14_gram95_run0 0 0 1 10 (137029133327610) true = box27686_14_gram95_right := by decide +kernel

private def box27686_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram95_left.bind (run row27686Orientation.signs 22 0x73a88793a3419870974073a887a3879390738073437170319870713073a88793987087a380a3a341a041a471))).map Grid.toRows)
private def box27686_14_gram96_run0 : Option (Grid 12) := box27686_14_gram96_run0Rows.map Grid.ofRows
private theorem box27686_14_gram96_run0_eq : (box27686_14_gram95_left.bind (run row27686Orientation.signs 22 0x73a88793a3419870974073a887a3879390738073437170319870713073a88793987087a380a3a341a041a471)) = box27686_14_gram96_run0 := by decide +kernel

private theorem box27686_14_gram96_run : box27686_14_gram95_left.bind (run row27686Orientation.signs 22 0x73a88793a3419870974073a887a3879390738073437170319870713073a88793987087a380a3a341a041a471) = box27686_14_gram96_run0 :=
  box27686_14_gram96_run0_eq

def box27686_14_gram96 : Tree 12 := .close 22 0x73a88793a3419870974073a887a3879390738073437170319870713073a88793987087a380a3a341a041a471
private theorem box27686_14_gram96_checked : box27686_14_gram96.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram95_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram96_run (by decide +kernel)

private def box27686_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram95_right.bind (run row27686Orientation.signs 17 0x73a88793974073a88793703173a8879373a8879373a88793987087a380a3a341a041))).map Grid.toRows)
private def box27686_14_gram97_run0 : Option (Grid 12) := box27686_14_gram97_run0Rows.map Grid.ofRows
private theorem box27686_14_gram97_run0_eq : (box27686_14_gram95_right.bind (run row27686Orientation.signs 17 0x73a88793974073a88793703173a8879373a8879373a88793987087a380a3a341a041)) = box27686_14_gram97_run0 := by decide +kernel

private theorem box27686_14_gram97_run : box27686_14_gram95_right.bind (run row27686Orientation.signs 17 0x73a88793974073a88793703173a8879373a8879373a88793987087a380a3a341a041) = box27686_14_gram97_run0 :=
  box27686_14_gram97_run0_eq

def box27686_14_gram97 : Tree 12 := .close 17 0x73a88793974073a88793703173a8879373a8879373a88793987087a380a3a341a041
private theorem box27686_14_gram97_checked : box27686_14_gram97.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram95_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram97_run (by decide +kernel)

def box27686_14_gram95 : Tree 12 := .split 20 0x8091a471437197407130917390737031403197407130907343717031403143709740713070317130 1 10 (137029133327610) box27686_14_gram96 box27686_14_gram97
private theorem box27686_14_gram95_checked : box27686_14_gram95.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram93_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram95_run box27686_14_gram95_left_eq box27686_14_gram95_right_eq box27686_14_gram96_checked box27686_14_gram97_checked

def box27686_14_gram93 : Tree 12 := .split 5 0x91744351547175417031 3 7 (-56688963394325) box27686_14_gram94 box27686_14_gram95
private theorem box27686_14_gram93_checked : box27686_14_gram93.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram92_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram93_run box27686_14_gram93_left_eq box27686_14_gram93_right_eq box27686_14_gram94_checked box27686_14_gram95_checked

private def box27686_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram92_right.bind (run row27686Orientation.signs 5 0x9541437575a154a1a471))).map Grid.toRows)
private def box27686_14_gram98_run0 : Option (Grid 12) := box27686_14_gram98_run0Rows.map Grid.ofRows
private theorem box27686_14_gram98_run0_eq : (box27686_14_gram92_right.bind (run row27686Orientation.signs 5 0x9541437575a154a1a471)) = box27686_14_gram98_run0 := by decide +kernel

private theorem box27686_14_gram98_run : box27686_14_gram92_right.bind (run row27686Orientation.signs 5 0x9541437575a154a1a471) = box27686_14_gram98_run0 :=
  box27686_14_gram98_run0_eq

private def box27686_14_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram98_run0 0 0 1 7 (-137029133327611) false).map Grid.toRows)
private def box27686_14_gram98_left : Option (Grid 12) := box27686_14_gram98_leftRows.map Grid.ofRows
private theorem box27686_14_gram98_left_eq : splitChild? row27686Orientation.signs box27686_14_gram98_run0 0 0 1 7 (-137029133327611) false = box27686_14_gram98_left := by decide +kernel

private def box27686_14_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram98_run0 0 0 1 7 (-137029133327611) true).map Grid.toRows)
private def box27686_14_gram98_right : Option (Grid 12) := box27686_14_gram98_rightRows.map Grid.ofRows
private theorem box27686_14_gram98_right_eq : splitChild? row27686Orientation.signs box27686_14_gram98_run0 0 0 1 7 (-137029133327611) true = box27686_14_gram98_right := by decide +kernel

private def box27686_14_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram98_left.bind (run row27686Orientation.signs 9 0x983191409173907397407031403143717341))).map Grid.toRows)
private def box27686_14_gram99_run0 : Option (Grid 12) := box27686_14_gram99_run0Rows.map Grid.ofRows
private theorem box27686_14_gram99_run0_eq : (box27686_14_gram98_left.bind (run row27686Orientation.signs 9 0x983191409173907397407031403143717341)) = box27686_14_gram99_run0 := by decide +kernel

private theorem box27686_14_gram99_run : box27686_14_gram98_left.bind (run row27686Orientation.signs 9 0x983191409173907397407031403143717341) = box27686_14_gram99_run0 :=
  box27686_14_gram99_run0_eq

private def box27686_14_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram99_run0 0 0 1 10 (137029133327610) false).map Grid.toRows)
private def box27686_14_gram99_left : Option (Grid 12) := box27686_14_gram99_leftRows.map Grid.ofRows
private theorem box27686_14_gram99_left_eq : splitChild? row27686Orientation.signs box27686_14_gram99_run0 0 0 1 10 (137029133327610) false = box27686_14_gram99_left := by decide +kernel

private def box27686_14_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram99_run0 0 0 1 10 (137029133327610) true).map Grid.toRows)
private def box27686_14_gram99_right : Option (Grid 12) := box27686_14_gram99_rightRows.map Grid.ofRows
private theorem box27686_14_gram99_right_eq : splitChild? row27686Orientation.signs box27686_14_gram99_run0 0 0 1 10 (137029133327610) true = box27686_14_gram99_right := by decide +kernel

private def box27686_14_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram99_left.bind (run row27686Orientation.signs 4 0x73a88793a341a471))).map Grid.toRows)
private def box27686_14_gram100_run0 : Option (Grid 12) := box27686_14_gram100_run0Rows.map Grid.ofRows
private theorem box27686_14_gram100_run0_eq : (box27686_14_gram99_left.bind (run row27686Orientation.signs 4 0x73a88793a341a471)) = box27686_14_gram100_run0 := by decide +kernel

private theorem box27686_14_gram100_run : box27686_14_gram99_left.bind (run row27686Orientation.signs 4 0x73a88793a341a471) = box27686_14_gram100_run0 :=
  box27686_14_gram100_run0_eq

def box27686_14_gram100 : Tree 12 := .close 4 0x73a88793a341a471
private theorem box27686_14_gram100_checked : box27686_14_gram100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram99_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram100_run (by decide +kernel)

private def box27686_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram99_right.bind (run row27686Orientation.signs 9 0x9840847187a380a387938493a341a041a471))).map Grid.toRows)
private def box27686_14_gram101_run0 : Option (Grid 12) := box27686_14_gram101_run0Rows.map Grid.ofRows
private theorem box27686_14_gram101_run0_eq : (box27686_14_gram99_right.bind (run row27686Orientation.signs 9 0x9840847187a380a387938493a341a041a471)) = box27686_14_gram101_run0 := by decide +kernel

private theorem box27686_14_gram101_run : box27686_14_gram99_right.bind (run row27686Orientation.signs 9 0x9840847187a380a387938493a341a041a471) = box27686_14_gram101_run0 :=
  box27686_14_gram101_run0_eq

private def box27686_14_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram101_run0 0 0 1 7 (-148617386513094) false).map Grid.toRows)
private def box27686_14_gram101_left : Option (Grid 12) := box27686_14_gram101_leftRows.map Grid.ofRows
private theorem box27686_14_gram101_left_eq : splitChild? row27686Orientation.signs box27686_14_gram101_run0 0 0 1 7 (-148617386513094) false = box27686_14_gram101_left := by decide +kernel

private def box27686_14_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram101_run0 0 0 1 7 (-148617386513094) true).map Grid.toRows)
private def box27686_14_gram101_right : Option (Grid 12) := box27686_14_gram101_rightRows.map Grid.ofRows
private theorem box27686_14_gram101_right_eq : splitChild? row27686Orientation.signs box27686_14_gram101_run0 0 0 1 7 (-148617386513094) true = box27686_14_gram101_right := by decide +kernel

private def box27686_14_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram101_left.bind (run row27686Orientation.signs 20 0x985385b995b885a4849398739573857354719870974087a3879375a1a471a3714371754173417031))).map Grid.toRows)
private def box27686_14_gram102_run0 : Option (Grid 12) := box27686_14_gram102_run0Rows.map Grid.ofRows
private theorem box27686_14_gram102_run0_eq : (box27686_14_gram101_left.bind (run row27686Orientation.signs 20 0x985385b995b885a4849398739573857354719870974087a3879375a1a471a3714371754173417031)) = box27686_14_gram102_run0 := by decide +kernel

private theorem box27686_14_gram102_run : box27686_14_gram101_left.bind (run row27686Orientation.signs 20 0x985385b995b885a4849398739573857354719870974087a3879375a1a471a3714371754173417031) = box27686_14_gram102_run0 :=
  box27686_14_gram102_run0_eq

def box27686_14_gram102 : Tree 12 := .close 20 0x985385b995b885a4849398739573857354719870974087a3879375a1a471a3714371754173417031
private theorem box27686_14_gram102_checked : box27686_14_gram102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram101_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram102_run (by decide +kernel)

private def box27686_14_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram101_right.bind (run row27686Orientation.signs 13 0x817487a373a884a7a38787a3879384939743a471a37143717341))).map Grid.toRows)
private def box27686_14_gram103_run0 : Option (Grid 12) := box27686_14_gram103_run0Rows.map Grid.ofRows
private theorem box27686_14_gram103_run0_eq : (box27686_14_gram101_right.bind (run row27686Orientation.signs 13 0x817487a373a884a7a38787a3879384939743a471a37143717341)) = box27686_14_gram103_run0 := by decide +kernel

private theorem box27686_14_gram103_run : box27686_14_gram101_right.bind (run row27686Orientation.signs 13 0x817487a373a884a7a38787a3879384939743a471a37143717341) = box27686_14_gram103_run0 :=
  box27686_14_gram103_run0_eq

def box27686_14_gram103 : Tree 12 := .close 13 0x817487a373a884a7a38787a3879384939743a471a37143717341
private theorem box27686_14_gram103_checked : box27686_14_gram103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram101_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram103_run (by decide +kernel)

def box27686_14_gram101 : Tree 12 := .split 9 0x9840847187a380a387938493a341a041a471 1 7 (-148617386513094) box27686_14_gram102 box27686_14_gram103
private theorem box27686_14_gram101_checked : box27686_14_gram101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram99_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram101_run box27686_14_gram101_left_eq box27686_14_gram101_right_eq box27686_14_gram102_checked box27686_14_gram103_checked

def box27686_14_gram99 : Tree 12 := .split 9 0x983191409173907397407031403143717341 1 10 (137029133327610) box27686_14_gram100 box27686_14_gram101
private theorem box27686_14_gram99_checked : box27686_14_gram99.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram98_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram99_run box27686_14_gram99_left_eq box27686_14_gram99_right_eq box27686_14_gram100_checked box27686_14_gram101_checked

private def box27686_14_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram98_right.bind (run row27686Orientation.signs 3 0x417343717341))).map Grid.toRows)
private def box27686_14_gram104_run0 : Option (Grid 12) := box27686_14_gram104_run0Rows.map Grid.ofRows
private theorem box27686_14_gram104_run0_eq : (box27686_14_gram98_right.bind (run row27686Orientation.signs 3 0x417343717341)) = box27686_14_gram104_run0 := by decide +kernel

private theorem box27686_14_gram104_run : box27686_14_gram98_right.bind (run row27686Orientation.signs 3 0x417343717341) = box27686_14_gram104_run0 :=
  box27686_14_gram104_run0_eq

def box27686_14_gram104 : Tree 12 := .close 3 0x417343717341
private theorem box27686_14_gram104_checked : box27686_14_gram104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram98_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram104_run (by decide +kernel)

def box27686_14_gram98 : Tree 12 := .split 5 0x9541437575a154a1a471 1 7 (-137029133327611) box27686_14_gram99 box27686_14_gram104
private theorem box27686_14_gram98_checked : box27686_14_gram98.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram92_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram98_run box27686_14_gram98_left_eq box27686_14_gram98_right_eq box27686_14_gram99_checked box27686_14_gram104_checked

def box27686_14_gram92 : Tree 12 := .split 0 0x0 1 7 (-160205639698577) box27686_14_gram93 box27686_14_gram98
private theorem box27686_14_gram92_checked : box27686_14_gram92.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram91_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram92_run box27686_14_gram92_left_eq box27686_14_gram92_right_eq box27686_14_gram93_checked box27686_14_gram98_checked

private def box27686_14_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram91_right.bind (run row27686Orientation.signs 6 0xa03187a375a3a451a351a931))).map Grid.toRows)
private def box27686_14_gram105_run0 : Option (Grid 12) := box27686_14_gram105_run0Rows.map Grid.ofRows
private theorem box27686_14_gram105_run0_eq : (box27686_14_gram91_right.bind (run row27686Orientation.signs 6 0xa03187a375a3a451a351a931)) = box27686_14_gram105_run0 := by decide +kernel

private theorem box27686_14_gram105_run : box27686_14_gram91_right.bind (run row27686Orientation.signs 6 0xa03187a375a3a451a351a931) = box27686_14_gram105_run0 :=
  box27686_14_gram105_run0_eq

private def box27686_14_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram105_run0 0 0 1 7 (-160205639698577) false).map Grid.toRows)
private def box27686_14_gram105_left : Option (Grid 12) := box27686_14_gram105_leftRows.map Grid.ofRows
private theorem box27686_14_gram105_left_eq : splitChild? row27686Orientation.signs box27686_14_gram105_run0 0 0 1 7 (-160205639698577) false = box27686_14_gram105_left := by decide +kernel

private def box27686_14_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram105_run0 0 0 1 7 (-160205639698577) true).map Grid.toRows)
private def box27686_14_gram105_right : Option (Grid 12) := box27686_14_gram105_rightRows.map Grid.ofRows
private theorem box27686_14_gram105_right_eq : splitChild? row27686Orientation.signs box27686_14_gram105_run0 0 0 1 7 (-160205639698577) true = box27686_14_gram105_right := by decide +kernel

private def box27686_14_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram105_left.bind (run row27686Orientation.signs 10 0x9870917480a3a470a94097404375a47154717031))).map Grid.toRows)
private def box27686_14_gram106_run0 : Option (Grid 12) := box27686_14_gram106_run0Rows.map Grid.ofRows
private theorem box27686_14_gram106_run0_eq : (box27686_14_gram105_left.bind (run row27686Orientation.signs 10 0x9870917480a3a470a94097404375a47154717031)) = box27686_14_gram106_run0 := by decide +kernel

private theorem box27686_14_gram106_run : box27686_14_gram105_left.bind (run row27686Orientation.signs 10 0x9870917480a3a470a94097404375a47154717031) = box27686_14_gram106_run0 :=
  box27686_14_gram106_run0_eq

private def box27686_14_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram106_run0 0 0 3 7 (-56688963394325) false).map Grid.toRows)
private def box27686_14_gram106_left : Option (Grid 12) := box27686_14_gram106_leftRows.map Grid.ofRows
private theorem box27686_14_gram106_left_eq : splitChild? row27686Orientation.signs box27686_14_gram106_run0 0 0 3 7 (-56688963394325) false = box27686_14_gram106_left := by decide +kernel

private def box27686_14_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram106_run0 0 0 3 7 (-56688963394325) true).map Grid.toRows)
private def box27686_14_gram106_right : Option (Grid 12) := box27686_14_gram106_rightRows.map Grid.ofRows
private theorem box27686_14_gram106_right_eq : splitChild? row27686Orientation.signs box27686_14_gram106_run0 0 0 3 7 (-56688963394325) true = box27686_14_gram106_right := by decide +kernel

private def box27686_14_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram106_left.bind (run row27686Orientation.signs 11 0x73a8a3744371a470713073a88793a073734170317130))).map Grid.toRows)
private def box27686_14_gram107_run0 : Option (Grid 12) := box27686_14_gram107_run0Rows.map Grid.ofRows
private theorem box27686_14_gram107_run0_eq : (box27686_14_gram106_left.bind (run row27686Orientation.signs 11 0x73a8a3744371a470713073a88793a073734170317130)) = box27686_14_gram107_run0 := by decide +kernel

private theorem box27686_14_gram107_run : box27686_14_gram106_left.bind (run row27686Orientation.signs 11 0x73a8a3744371a470713073a88793a073734170317130) = box27686_14_gram107_run0 :=
  box27686_14_gram107_run0_eq

def box27686_14_gram107 : Tree 12 := .close 11 0x73a8a3744371a470713073a88793a073734170317130
private theorem box27686_14_gram107_checked : box27686_14_gram107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram106_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram107_run (by decide +kernel)

private def box27686_14_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram106_right.bind (run row27686Orientation.signs 30 0x73a9a9b8ba81b198b193a9739873917397409140713073a8b39887939873403198709740437587a375a380a3879390737541a0417031403143707130))).map Grid.toRows)
private def box27686_14_gram108_run0 : Option (Grid 12) := box27686_14_gram108_run0Rows.map Grid.ofRows
private theorem box27686_14_gram108_run0_eq : (box27686_14_gram106_right.bind (run row27686Orientation.signs 30 0x73a9a9b8ba81b198b193a9739873917397409140713073a8b39887939873403198709740437587a375a380a3879390737541a0417031403143707130)) = box27686_14_gram108_run0 := by decide +kernel

private theorem box27686_14_gram108_run : box27686_14_gram106_right.bind (run row27686Orientation.signs 30 0x73a9a9b8ba81b198b193a9739873917397409140713073a8b39887939873403198709740437587a375a380a3879390737541a0417031403143707130) = box27686_14_gram108_run0 :=
  box27686_14_gram108_run0_eq

def box27686_14_gram108 : Tree 12 := .close 30 0x73a9a9b8ba81b198b193a9739873917397409140713073a8b39887939873403198709740437587a375a380a3879390737541a0417031403143707130
private theorem box27686_14_gram108_checked : box27686_14_gram108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram106_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram108_run (by decide +kernel)

def box27686_14_gram106 : Tree 12 := .split 10 0x9870917480a3a470a94097404375a47154717031 3 7 (-56688963394325) box27686_14_gram107 box27686_14_gram108
private theorem box27686_14_gram106_checked : box27686_14_gram106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram105_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram106_run box27686_14_gram106_left_eq box27686_14_gram106_right_eq box27686_14_gram107_checked box27686_14_gram108_checked

private def box27686_14_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram105_right.bind (run row27686Orientation.signs 11 0x80919173974097417031403191434371734143755471))).map Grid.toRows)
private def box27686_14_gram109_run0 : Option (Grid 12) := box27686_14_gram109_run0Rows.map Grid.ofRows
private theorem box27686_14_gram109_run0_eq : (box27686_14_gram105_right.bind (run row27686Orientation.signs 11 0x80919173974097417031403191434371734143755471)) = box27686_14_gram109_run0 := by decide +kernel

private theorem box27686_14_gram109_run : box27686_14_gram105_right.bind (run row27686Orientation.signs 11 0x80919173974097417031403191434371734143755471) = box27686_14_gram109_run0 :=
  box27686_14_gram109_run0_eq

private def box27686_14_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram109_run0 0 0 1 10 (183382146069542) false).map Grid.toRows)
private def box27686_14_gram109_left : Option (Grid 12) := box27686_14_gram109_leftRows.map Grid.ofRows
private theorem box27686_14_gram109_left_eq : splitChild? row27686Orientation.signs box27686_14_gram109_run0 0 0 1 10 (183382146069542) false = box27686_14_gram109_left := by decide +kernel

private def box27686_14_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram109_run0 0 0 1 10 (183382146069542) true).map Grid.toRows)
private def box27686_14_gram109_right : Option (Grid 12) := box27686_14_gram109_rightRows.map Grid.ofRows
private theorem box27686_14_gram109_right_eq : splitChild? row27686Orientation.signs box27686_14_gram109_run0 0 0 1 10 (183382146069542) true = box27686_14_gram109_right := by decide +kernel

private def box27686_14_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram109_left.bind (run row27686Orientation.signs 3 0x80a3a931a031))).map Grid.toRows)
private def box27686_14_gram110_run0 : Option (Grid 12) := box27686_14_gram110_run0Rows.map Grid.ofRows
private theorem box27686_14_gram110_run0_eq : (box27686_14_gram109_left.bind (run row27686Orientation.signs 3 0x80a3a931a031)) = box27686_14_gram110_run0 := by decide +kernel

private theorem box27686_14_gram110_run : box27686_14_gram109_left.bind (run row27686Orientation.signs 3 0x80a3a931a031) = box27686_14_gram110_run0 :=
  box27686_14_gram110_run0_eq

private def box27686_14_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram110_run0 0 0 1 7 (-137029133327611) false).map Grid.toRows)
private def box27686_14_gram110_left : Option (Grid 12) := box27686_14_gram110_leftRows.map Grid.ofRows
private theorem box27686_14_gram110_left_eq : splitChild? row27686Orientation.signs box27686_14_gram110_run0 0 0 1 7 (-137029133327611) false = box27686_14_gram110_left := by decide +kernel

private def box27686_14_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram110_run0 0 0 1 7 (-137029133327611) true).map Grid.toRows)
private def box27686_14_gram110_right : Option (Grid 12) := box27686_14_gram110_rightRows.map Grid.ofRows
private theorem box27686_14_gram110_right_eq : splitChild? row27686Orientation.signs box27686_14_gram110_run0 0 0 1 7 (-137029133327611) true = box27686_14_gram110_right := by decide +kernel

private def box27686_14_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram110_left.bind (run row27686Orientation.signs 22 0x73a9a9b8ba81b193a973987391739740b39887a39873a341703140319870974087a390739743437173417031))).map Grid.toRows)
private def box27686_14_gram111_run0 : Option (Grid 12) := box27686_14_gram111_run0Rows.map Grid.ofRows
private theorem box27686_14_gram111_run0_eq : (box27686_14_gram110_left.bind (run row27686Orientation.signs 22 0x73a9a9b8ba81b193a973987391739740b39887a39873a341703140319870974087a390739743437173417031)) = box27686_14_gram111_run0 := by decide +kernel

private theorem box27686_14_gram111_run : box27686_14_gram110_left.bind (run row27686Orientation.signs 22 0x73a9a9b8ba81b193a973987391739740b39887a39873a341703140319870974087a390739743437173417031) = box27686_14_gram111_run0 :=
  box27686_14_gram111_run0_eq

def box27686_14_gram111 : Tree 12 := .close 22 0x73a9a9b8ba81b193a973987391739740b39887a39873a341703140319870974087a390739743437173417031
private theorem box27686_14_gram111_checked : box27686_14_gram111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram110_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram111_run (by decide +kernel)

private def box27686_14_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram110_right.bind (run row27686Orientation.signs 3 0x417371434371))).map Grid.toRows)
private def box27686_14_gram112_run0 : Option (Grid 12) := box27686_14_gram112_run0Rows.map Grid.ofRows
private theorem box27686_14_gram112_run0_eq : (box27686_14_gram110_right.bind (run row27686Orientation.signs 3 0x417371434371)) = box27686_14_gram112_run0 := by decide +kernel

private theorem box27686_14_gram112_run : box27686_14_gram110_right.bind (run row27686Orientation.signs 3 0x417371434371) = box27686_14_gram112_run0 :=
  box27686_14_gram112_run0_eq

def box27686_14_gram112 : Tree 12 := .close 3 0x417371434371
private theorem box27686_14_gram112_checked : box27686_14_gram112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram110_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram112_run (by decide +kernel)

def box27686_14_gram110 : Tree 12 := .split 3 0x80a3a931a031 1 7 (-137029133327611) box27686_14_gram111 box27686_14_gram112
private theorem box27686_14_gram110_checked : box27686_14_gram110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram109_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram110_run box27686_14_gram110_left_eq box27686_14_gram110_right_eq box27686_14_gram111_checked box27686_14_gram112_checked

private def box27686_14_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram109_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_14_gram113_run0 : Option (Grid 12) := box27686_14_gram113_run0Rows.map Grid.ofRows
private theorem box27686_14_gram113_run0_eq : (box27686_14_gram109_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_14_gram113_run0 := by decide +kernel

private theorem box27686_14_gram113_run : box27686_14_gram109_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_14_gram113_run0 :=
  box27686_14_gram113_run0_eq

def box27686_14_gram113 : Tree 12 := .close 1 0xa031
private theorem box27686_14_gram113_checked : box27686_14_gram113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram109_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram113_run (by decide +kernel)

def box27686_14_gram109 : Tree 12 := .split 11 0x80919173974097417031403191434371734143755471 1 10 (183382146069542) box27686_14_gram110 box27686_14_gram113
private theorem box27686_14_gram109_checked : box27686_14_gram109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram105_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram109_run box27686_14_gram109_left_eq box27686_14_gram109_right_eq box27686_14_gram110_checked box27686_14_gram113_checked

def box27686_14_gram105 : Tree 12 := .split 6 0xa03187a375a3a451a351a931 1 7 (-160205639698577) box27686_14_gram106 box27686_14_gram109
private theorem box27686_14_gram105_checked : box27686_14_gram105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram91_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram105_run box27686_14_gram105_left_eq box27686_14_gram105_right_eq box27686_14_gram106_checked box27686_14_gram109_checked

def box27686_14_gram91 : Tree 12 := .split 2 0x75a3a073 1 10 (160205639698576) box27686_14_gram92 box27686_14_gram105
theorem box27686_14_gram91_checked : box27686_14_gram91.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram90_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram91_run box27686_14_gram91_left_eq box27686_14_gram91_right_eq box27686_14_gram92_checked box27686_14_gram105_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
