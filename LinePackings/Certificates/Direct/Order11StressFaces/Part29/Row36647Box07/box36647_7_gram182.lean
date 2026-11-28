module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

/-! # Gram checks for row 36647 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_7_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram126_right.bind (run row36647Orientation.signs 3 0x42a621a66194))).map Grid.toRows)
private def box36647_7_gram182_run0 : Option (Grid 11) := box36647_7_gram182_run0Rows.map Grid.ofRows
private theorem box36647_7_gram182_run0_eq : (box36647_7_gram126_right.bind (run row36647Orientation.signs 3 0x42a621a66194)) = box36647_7_gram182_run0 := by decide +kernel

private theorem box36647_7_gram182_run : box36647_7_gram126_right.bind (run row36647Orientation.signs 3 0x42a621a66194) = box36647_7_gram182_run0 :=
  box36647_7_gram182_run0_eq

private def box36647_7_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram182_run0 0 0 4 5 (20257553397646) false).map Grid.toRows)
private def box36647_7_gram182_left : Option (Grid 11) := box36647_7_gram182_leftRows.map Grid.ofRows
private theorem box36647_7_gram182_left_eq : splitChild? row36647Orientation.signs box36647_7_gram182_run0 0 0 4 5 (20257553397646) false = box36647_7_gram182_left := by decide +kernel

private def box36647_7_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram182_run0 0 0 4 5 (20257553397646) true).map Grid.toRows)
private def box36647_7_gram182_right : Option (Grid 11) := box36647_7_gram182_rightRows.map Grid.ofRows
private theorem box36647_7_gram182_right_eq : splitChild? row36647Orientation.signs box36647_7_gram182_run0 0 0 4 5 (20257553397646) true = box36647_7_gram182_right := by decide +kernel

private def box36647_7_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram182_left.bind (run row36647Orientation.signs 7 0x615221a6615221a661949154a451))).map Grid.toRows)
private def box36647_7_gram183_run0 : Option (Grid 11) := box36647_7_gram183_run0Rows.map Grid.ofRows
private theorem box36647_7_gram183_run0_eq : (box36647_7_gram182_left.bind (run row36647Orientation.signs 7 0x615221a6615221a661949154a451)) = box36647_7_gram183_run0 := by decide +kernel

private theorem box36647_7_gram183_run : box36647_7_gram182_left.bind (run row36647Orientation.signs 7 0x615221a6615221a661949154a451) = box36647_7_gram183_run0 :=
  box36647_7_gram183_run0_eq

private def box36647_7_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram183_run0 0 0 4 6 (-121628468289458) false).map Grid.toRows)
private def box36647_7_gram183_left : Option (Grid 11) := box36647_7_gram183_leftRows.map Grid.ofRows
private theorem box36647_7_gram183_left_eq : splitChild? row36647Orientation.signs box36647_7_gram183_run0 0 0 4 6 (-121628468289458) false = box36647_7_gram183_left := by decide +kernel

private def box36647_7_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram183_run0 0 0 4 6 (-121628468289458) true).map Grid.toRows)
private def box36647_7_gram183_right : Option (Grid 11) := box36647_7_gram183_rightRows.map Grid.ofRows
private theorem box36647_7_gram183_right_eq : splitChild? row36647Orientation.signs box36647_7_gram183_run0 0 0 4 6 (-121628468289458) true = box36647_7_gram183_right := by decide +kernel

private def box36647_7_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram183_left.bind (run row36647Orientation.signs 7 0x43a821a6a4658194619498649164))).map Grid.toRows)
private def box36647_7_gram184_run0 : Option (Grid 11) := box36647_7_gram184_run0Rows.map Grid.ofRows
private theorem box36647_7_gram184_run0_eq : (box36647_7_gram183_left.bind (run row36647Orientation.signs 7 0x43a821a6a4658194619498649164)) = box36647_7_gram184_run0 := by decide +kernel

private theorem box36647_7_gram184_run : box36647_7_gram183_left.bind (run row36647Orientation.signs 7 0x43a821a6a4658194619498649164) = box36647_7_gram184_run0 :=
  box36647_7_gram184_run0_eq

private def box36647_7_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram184_run0 0 0 5 6 (121628468289456) false).map Grid.toRows)
private def box36647_7_gram184_left : Option (Grid 11) := box36647_7_gram184_leftRows.map Grid.ofRows
private theorem box36647_7_gram184_left_eq : splitChild? row36647Orientation.signs box36647_7_gram184_run0 0 0 5 6 (121628468289456) false = box36647_7_gram184_left := by decide +kernel

private def box36647_7_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram184_run0 0 0 5 6 (121628468289456) true).map Grid.toRows)
private def box36647_7_gram184_right : Option (Grid 11) := box36647_7_gram184_rightRows.map Grid.ofRows
private theorem box36647_7_gram184_right_eq : splitChild? row36647Orientation.signs box36647_7_gram184_run0 0 0 5 6 (121628468289456) true = box36647_7_gram184_right := by decide +kernel

private def box36647_7_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram184_left.bind (run row36647Orientation.signs 8 0x98a2a9829872873232a1a38182303120321082a992a621656194a96431a2a452645232a1a381a361a9808160316031404310a21042103210a09880969086a0849864a062605286a1638150614061904160418160312032108065406550626052506160416384a96486a140515021312042a682a5a465a265a16521658564916481646152))).map Grid.toRows)
private def box36647_7_gram185_run0 : Option (Grid 11) := box36647_7_gram185_run0Rows.map Grid.ofRows
private theorem box36647_7_gram185_run0_eq : (box36647_7_gram184_left.bind (run row36647Orientation.signs 8 0x98a2a9829872873232a1a38182303120321082a992a621656194a96431a2a452645232a1a381a361a9808160316031404310a21042103210a09880969086a0849864a062605286a1638150614061904160418160312032108065406550626052506160416384a96486a140515021312042a682a5a465a265a16521658564916481646152)) = box36647_7_gram185_run0 := by decide +kernel

private def box36647_7_gram185_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram185_run0.bind (run row36647Orientation.signs 8 0x98a2a9829872873232a1a38182303120321082a992a621656194a96431a2a452645232a1a381a361a9808160316031404310a21042103210a09880969086a0849864a062605286a1638150614061904160418160312032108065406550626052506160416384a96486a140515021312042a682a5))).map Grid.toRows)
private def box36647_7_gram185_run8 : Option (Grid 11) := box36647_7_gram185_run8Rows.map Grid.ofRows
private theorem box36647_7_gram185_run8_eq : (box36647_7_gram185_run0.bind (run row36647Orientation.signs 8 0x98a2a9829872873232a1a38182303120321082a992a621656194a96431a2a452645232a1a381a361a9808160316031404310a21042103210a09880969086a0849864a062605286a1638150614061904160418160312032108065406550626052506160416384a96486a140515021312042a682a5)) = box36647_7_gram185_run8 := by decide +kernel

private def box36647_7_gram185_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram185_run8.bind (run row36647Orientation.signs 8 0x98a2a9829872873232a1a38182303120321082a992a621656194a96431a2a452645232a1a381a361a9808160316031404310a21042103210a09880969086a0849864a062605286a163815061406190416041816031203210806540655062605250616041))).map Grid.toRows)
private def box36647_7_gram185_run16 : Option (Grid 11) := box36647_7_gram185_run16Rows.map Grid.ofRows
private theorem box36647_7_gram185_run16_eq : (box36647_7_gram185_run8.bind (run row36647Orientation.signs 8 0x98a2a9829872873232a1a38182303120321082a992a621656194a96431a2a452645232a1a381a361a9808160316031404310a21042103210a09880969086a0849864a062605286a163815061406190416041816031203210806540655062605250616041)) = box36647_7_gram185_run16 := by decide +kernel

private def box36647_7_gram185_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram185_run16.bind (run row36647Orientation.signs 8 0x98a2a9829872873232a1a38182303120321082a992a621656194a96431a2a452645232a1a381a361a9808160316031404310a21042103210a09880969086a0849864a062605286a1638150614061904160418160))).map Grid.toRows)
private def box36647_7_gram185_run24 : Option (Grid 11) := box36647_7_gram185_run24Rows.map Grid.ofRows
private theorem box36647_7_gram185_run24_eq : (box36647_7_gram185_run16.bind (run row36647Orientation.signs 8 0x98a2a9829872873232a1a38182303120321082a992a621656194a96431a2a452645232a1a381a361a9808160316031404310a21042103210a09880969086a0849864a062605286a1638150614061904160418160)) = box36647_7_gram185_run24 := by decide +kernel

private def box36647_7_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram185_run24.bind (run row36647Orientation.signs 8 0x98a2a9829872873232a1a38182303120321082a992a621656194a96431a2a452645232a1a381a361a9808160316031404310a21042103210a09880969086a0849864a062))).map Grid.toRows)
private def box36647_7_gram185_run32 : Option (Grid 11) := box36647_7_gram185_run32Rows.map Grid.ofRows
private theorem box36647_7_gram185_run32_eq : (box36647_7_gram185_run24.bind (run row36647Orientation.signs 8 0x98a2a9829872873232a1a38182303120321082a992a621656194a96431a2a452645232a1a381a361a9808160316031404310a21042103210a09880969086a0849864a062)) = box36647_7_gram185_run32 := by decide +kernel

private def box36647_7_gram185_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram185_run32.bind (run row36647Orientation.signs 8 0x98a2a9829872873232a1a38182303120321082a992a621656194a96431a2a452645232a1a381a361a9808160316031404310a210))).map Grid.toRows)
private def box36647_7_gram185_run40 : Option (Grid 11) := box36647_7_gram185_run40Rows.map Grid.ofRows
private theorem box36647_7_gram185_run40_eq : (box36647_7_gram185_run32.bind (run row36647Orientation.signs 8 0x98a2a9829872873232a1a38182303120321082a992a621656194a96431a2a452645232a1a381a361a9808160316031404310a210)) = box36647_7_gram185_run40 := by decide +kernel

private def box36647_7_gram185_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram185_run40.bind (run row36647Orientation.signs 8 0x98a2a9829872873232a1a38182303120321082a992a621656194a96431a2a452645232a1))).map Grid.toRows)
private def box36647_7_gram185_run48 : Option (Grid 11) := box36647_7_gram185_run48Rows.map Grid.ofRows
private theorem box36647_7_gram185_run48_eq : (box36647_7_gram185_run40.bind (run row36647Orientation.signs 8 0x98a2a9829872873232a1a38182303120321082a992a621656194a96431a2a452645232a1)) = box36647_7_gram185_run48 := by decide +kernel

private def box36647_7_gram185_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram185_run48.bind (run row36647Orientation.signs 8 0x98a2a9829872873232a1a38182303120321082a9))).map Grid.toRows)
private def box36647_7_gram185_run56 : Option (Grid 11) := box36647_7_gram185_run56Rows.map Grid.ofRows
private theorem box36647_7_gram185_run56_eq : (box36647_7_gram185_run48.bind (run row36647Orientation.signs 8 0x98a2a9829872873232a1a38182303120321082a9)) = box36647_7_gram185_run56 := by decide +kernel

private def box36647_7_gram185_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram185_run56.bind (run row36647Orientation.signs 2 0x98a2a982))).map Grid.toRows)
private def box36647_7_gram185_run64 : Option (Grid 11) := box36647_7_gram185_run64Rows.map Grid.ofRows
private theorem box36647_7_gram185_run64_eq : (box36647_7_gram185_run56.bind (run row36647Orientation.signs 2 0x98a2a982)) = box36647_7_gram185_run64 := by decide +kernel

private theorem box36647_7_gram185_run : box36647_7_gram184_left.bind (run row36647Orientation.signs 66 0x98a2a9829872873232a1a38182303120321082a992a621656194a96431a2a452645232a1a381a361a9808160316031404310a21042103210a09880969086a0849864a062605286a1638150614061904160418160312032108065406550626052506160416384a96486a140515021312042a682a5a465a265a16521658564916481646152) = box36647_7_gram185_run64 :=
  run_from_eq row36647Orientation.signs 8 58 0x98a2a9829872873232a1a38182303120321082a992a621656194a96431a2a452645232a1a381a361a9808160316031404310a21042103210a09880969086a0849864a062605286a1638150614061904160418160312032108065406550626052506160416384a96486a140515021312042a682a5a465a265a16521658564916481646152 box36647_7_gram185_run0_eq (run_from_eq row36647Orientation.signs 8 50 0x98a2a9829872873232a1a38182303120321082a992a621656194a96431a2a452645232a1a381a361a9808160316031404310a21042103210a09880969086a0849864a062605286a1638150614061904160418160312032108065406550626052506160416384a96486a140515021312042a682a5 box36647_7_gram185_run8_eq (run_from_eq row36647Orientation.signs 8 42 0x98a2a9829872873232a1a38182303120321082a992a621656194a96431a2a452645232a1a381a361a9808160316031404310a21042103210a09880969086a0849864a062605286a163815061406190416041816031203210806540655062605250616041 box36647_7_gram185_run16_eq (run_from_eq row36647Orientation.signs 8 34 0x98a2a9829872873232a1a38182303120321082a992a621656194a96431a2a452645232a1a381a361a9808160316031404310a21042103210a09880969086a0849864a062605286a1638150614061904160418160 box36647_7_gram185_run24_eq (run_from_eq row36647Orientation.signs 8 26 0x98a2a9829872873232a1a38182303120321082a992a621656194a96431a2a452645232a1a381a361a9808160316031404310a21042103210a09880969086a0849864a062 box36647_7_gram185_run32_eq (run_from_eq row36647Orientation.signs 8 18 0x98a2a9829872873232a1a38182303120321082a992a621656194a96431a2a452645232a1a381a361a9808160316031404310a210 box36647_7_gram185_run40_eq (run_from_eq row36647Orientation.signs 8 10 0x98a2a9829872873232a1a38182303120321082a992a621656194a96431a2a452645232a1 box36647_7_gram185_run48_eq (run_from_eq row36647Orientation.signs 8 2 0x98a2a9829872873232a1a38182303120321082a9 box36647_7_gram185_run56_eq (box36647_7_gram185_run64_eq))))))))

def box36647_7_gram185 : Tree 11 := .close 66 0x98a2a9829872873232a1a38182303120321082a992a621656194a96431a2a452645232a1a381a361a9808160316031404310a21042103210a09880969086a0849864a062605286a1638150614061904160418160312032108065406550626052506160416384a96486a140515021312042a682a5a465a265a16521658564916481646152
private theorem box36647_7_gram185_checked : box36647_7_gram185.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram184_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram185_run (by decide +kernel)

private def box36647_7_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram184_right.bind (run row36647Orientation.signs 8 0xa065a0736542703232a1a3818160316063204210321040a88096a0625062605286a15061904160413120321040656384986491648164a7526152605286a1a061506150213120a2654265216581646152))).map Grid.toRows)
private def box36647_7_gram186_run0 : Option (Grid 11) := box36647_7_gram186_run0Rows.map Grid.ofRows
private theorem box36647_7_gram186_run0_eq : (box36647_7_gram184_right.bind (run row36647Orientation.signs 8 0xa065a0736542703232a1a3818160316063204210321040a88096a0625062605286a15061904160413120321040656384986491648164a7526152605286a1a061506150213120a2654265216581646152)) = box36647_7_gram186_run0 := by decide +kernel

private def box36647_7_gram186_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram186_run0.bind (run row36647Orientation.signs 8 0xa065a0736542703232a1a3818160316063204210321040a88096a0625062605286a15061904160413120321040656384986491648164a7526152605286a1a061))).map Grid.toRows)
private def box36647_7_gram186_run8 : Option (Grid 11) := box36647_7_gram186_run8Rows.map Grid.ofRows
private theorem box36647_7_gram186_run8_eq : (box36647_7_gram186_run0.bind (run row36647Orientation.signs 8 0xa065a0736542703232a1a3818160316063204210321040a88096a0625062605286a15061904160413120321040656384986491648164a7526152605286a1a061)) = box36647_7_gram186_run8 := by decide +kernel

private def box36647_7_gram186_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram186_run8.bind (run row36647Orientation.signs 8 0xa065a0736542703232a1a3818160316063204210321040a88096a0625062605286a15061904160413120321040656384))).map Grid.toRows)
private def box36647_7_gram186_run16 : Option (Grid 11) := box36647_7_gram186_run16Rows.map Grid.ofRows
private theorem box36647_7_gram186_run16_eq : (box36647_7_gram186_run8.bind (run row36647Orientation.signs 8 0xa065a0736542703232a1a3818160316063204210321040a88096a0625062605286a15061904160413120321040656384)) = box36647_7_gram186_run16 := by decide +kernel

private def box36647_7_gram186_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram186_run16.bind (run row36647Orientation.signs 8 0xa065a0736542703232a1a3818160316063204210321040a88096a06250626052))).map Grid.toRows)
private def box36647_7_gram186_run24 : Option (Grid 11) := box36647_7_gram186_run24Rows.map Grid.ofRows
private theorem box36647_7_gram186_run24_eq : (box36647_7_gram186_run16.bind (run row36647Orientation.signs 8 0xa065a0736542703232a1a3818160316063204210321040a88096a06250626052)) = box36647_7_gram186_run24 := by decide +kernel

private def box36647_7_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram186_run24.bind (run row36647Orientation.signs 8 0xa065a0736542703232a1a38181603160))).map Grid.toRows)
private def box36647_7_gram186_run32 : Option (Grid 11) := box36647_7_gram186_run32Rows.map Grid.ofRows
private theorem box36647_7_gram186_run32_eq : (box36647_7_gram186_run24.bind (run row36647Orientation.signs 8 0xa065a0736542703232a1a38181603160)) = box36647_7_gram186_run32 := by decide +kernel

private theorem box36647_7_gram186_run : box36647_7_gram184_right.bind (run row36647Orientation.signs 40 0xa065a0736542703232a1a3818160316063204210321040a88096a0625062605286a15061904160413120321040656384986491648164a7526152605286a1a061506150213120a2654265216581646152) = box36647_7_gram186_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0xa065a0736542703232a1a3818160316063204210321040a88096a0625062605286a15061904160413120321040656384986491648164a7526152605286a1a061506150213120a2654265216581646152 box36647_7_gram186_run0_eq (run_from_eq row36647Orientation.signs 8 24 0xa065a0736542703232a1a3818160316063204210321040a88096a0625062605286a15061904160413120321040656384986491648164a7526152605286a1a061 box36647_7_gram186_run8_eq (run_from_eq row36647Orientation.signs 8 16 0xa065a0736542703232a1a3818160316063204210321040a88096a0625062605286a15061904160413120321040656384 box36647_7_gram186_run16_eq (run_from_eq row36647Orientation.signs 8 8 0xa065a0736542703232a1a3818160316063204210321040a88096a06250626052 box36647_7_gram186_run24_eq (box36647_7_gram186_run32_eq))))

def box36647_7_gram186 : Tree 11 := .close 40 0xa065a0736542703232a1a3818160316063204210321040a88096a0625062605286a15061904160413120321040656384986491648164a7526152605286a1a061506150213120a2654265216581646152
private theorem box36647_7_gram186_checked : box36647_7_gram186.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram184_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram186_run (by decide +kernel)

def box36647_7_gram184 : Tree 11 := .split 7 0x43a821a6a4658194619498649164 5 6 (121628468289456) box36647_7_gram185 box36647_7_gram186
private theorem box36647_7_gram184_checked : box36647_7_gram184.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram183_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram184_run box36647_7_gram184_left_eq box36647_7_gram184_right_eq box36647_7_gram185_checked box36647_7_gram186_checked

private def box36647_7_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram183_right.bind (run row36647Orientation.signs 8 0x1065605454625062615265426041421050614061604140655062605250616098986486a19051904191648164615286a1405150214265216586a481946194986495649164a461))).map Grid.toRows)
private def box36647_7_gram187_run0 : Option (Grid 11) := box36647_7_gram187_run0Rows.map Grid.ofRows
private theorem box36647_7_gram187_run0_eq : (box36647_7_gram183_right.bind (run row36647Orientation.signs 8 0x1065605454625062615265426041421050614061604140655062605250616098986486a19051904191648164615286a1405150214265216586a481946194986495649164a461)) = box36647_7_gram187_run0 := by decide +kernel

private def box36647_7_gram187_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram187_run0.bind (run row36647Orientation.signs 8 0x1065605454625062615265426041421050614061604140655062605250616098986486a19051904191648164615286a1405150214265))).map Grid.toRows)
private def box36647_7_gram187_run8 : Option (Grid 11) := box36647_7_gram187_run8Rows.map Grid.ofRows
private theorem box36647_7_gram187_run8_eq : (box36647_7_gram187_run0.bind (run row36647Orientation.signs 8 0x1065605454625062615265426041421050614061604140655062605250616098986486a19051904191648164615286a1405150214265)) = box36647_7_gram187_run8 := by decide +kernel

private def box36647_7_gram187_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram187_run8.bind (run row36647Orientation.signs 8 0x1065605454625062615265426041421050614061604140655062605250616098986486a19051))).map Grid.toRows)
private def box36647_7_gram187_run16 : Option (Grid 11) := box36647_7_gram187_run16Rows.map Grid.ofRows
private theorem box36647_7_gram187_run16_eq : (box36647_7_gram187_run8.bind (run row36647Orientation.signs 8 0x1065605454625062615265426041421050614061604140655062605250616098986486a19051)) = box36647_7_gram187_run16 := by decide +kernel

private def box36647_7_gram187_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram187_run16.bind (run row36647Orientation.signs 8 0x10656054546250626152654260414210506140616041))).map Grid.toRows)
private def box36647_7_gram187_run24 : Option (Grid 11) := box36647_7_gram187_run24Rows.map Grid.ofRows
private theorem box36647_7_gram187_run24_eq : (box36647_7_gram187_run16.bind (run row36647Orientation.signs 8 0x10656054546250626152654260414210506140616041)) = box36647_7_gram187_run24 := by decide +kernel

private def box36647_7_gram187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram187_run24.bind (run row36647Orientation.signs 3 0x106560545462))).map Grid.toRows)
private def box36647_7_gram187_run32 : Option (Grid 11) := box36647_7_gram187_run32Rows.map Grid.ofRows
private theorem box36647_7_gram187_run32_eq : (box36647_7_gram187_run24.bind (run row36647Orientation.signs 3 0x106560545462)) = box36647_7_gram187_run32 := by decide +kernel

private theorem box36647_7_gram187_run : box36647_7_gram183_right.bind (run row36647Orientation.signs 35 0x1065605454625062615265426041421050614061604140655062605250616098986486a19051904191648164615286a1405150214265216586a481946194986495649164a461) = box36647_7_gram187_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x1065605454625062615265426041421050614061604140655062605250616098986486a19051904191648164615286a1405150214265216586a481946194986495649164a461 box36647_7_gram187_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x1065605454625062615265426041421050614061604140655062605250616098986486a19051904191648164615286a1405150214265 box36647_7_gram187_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x1065605454625062615265426041421050614061604140655062605250616098986486a19051 box36647_7_gram187_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x10656054546250626152654260414210506140616041 box36647_7_gram187_run24_eq (box36647_7_gram187_run32_eq))))

def box36647_7_gram187 : Tree 11 := .close 35 0x1065605454625062615265426041421050614061604140655062605250616098986486a19051904191648164615286a1405150214265216586a481946194986495649164a461
private theorem box36647_7_gram187_checked : box36647_7_gram187.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram183_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram187_run (by decide +kernel)

def box36647_7_gram183 : Tree 11 := .split 7 0x615221a6615221a661949154a451 4 6 (-121628468289458) box36647_7_gram184 box36647_7_gram187
private theorem box36647_7_gram183_checked : box36647_7_gram183.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram182_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram183_run box36647_7_gram183_left_eq box36647_7_gram183_right_eq box36647_7_gram184_checked box36647_7_gram187_checked

private def box36647_7_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram182_right.bind (run row36647Orientation.signs 8 0x6542425121a642656194915464524251))).map Grid.toRows)
private def box36647_7_gram188_run0 : Option (Grid 11) := box36647_7_gram188_run0Rows.map Grid.ofRows
private theorem box36647_7_gram188_run0_eq : (box36647_7_gram182_right.bind (run row36647Orientation.signs 8 0x6542425121a642656194915464524251)) = box36647_7_gram188_run0 := by decide +kernel

private theorem box36647_7_gram188_run : box36647_7_gram182_right.bind (run row36647Orientation.signs 8 0x6542425121a642656194915464524251) = box36647_7_gram188_run0 :=
  box36647_7_gram188_run0_eq

def box36647_7_gram188 : Tree 11 := .close 8 0x6542425121a642656194915464524251
private theorem box36647_7_gram188_checked : box36647_7_gram188.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram182_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram188_run (by decide +kernel)

def box36647_7_gram182 : Tree 11 := .split 3 0x42a621a66194 4 5 (20257553397646) box36647_7_gram183 box36647_7_gram188
theorem box36647_7_gram182_checked : box36647_7_gram182.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram126_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram182_run box36647_7_gram182_left_eq box36647_7_gram182_right_eq box36647_7_gram183_checked box36647_7_gram188_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
