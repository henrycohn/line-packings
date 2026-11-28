module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12587 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12587_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12587Pattern row12587Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box12587_0_start : Option (Grid 12) := box12587_0_startRows.map Grid.ofRows
private theorem box12587_0_start_eq : (some (angleStart row12587Pattern row12587Cuts (203787883138514, 204157319045446))) = box12587_0_start := by decide +kernel

private def box12587_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_0_start.bind (run row12587Orientation.signs 10 0x3210213032102130321042a5a265b38465a24381))).map Grid.toRows)
private def box12587_0_gram0_run0 : Option (Grid 12) := box12587_0_gram0_run0Rows.map Grid.ofRows
private theorem box12587_0_gram0_run0_eq : (box12587_0_start.bind (run row12587Orientation.signs 10 0x3210213032102130321042a5a265b38465a24381)) = box12587_0_gram0_run0 := by decide +kernel

private theorem box12587_0_gram0_run : box12587_0_start.bind (run row12587Orientation.signs 10 0x3210213032102130321042a5a265b38465a24381) = box12587_0_gram0_run0 :=
  box12587_0_gram0_run0_eq

private def box12587_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_0_gram0_run0 0 0 3 10 (-111320701832466) false).map Grid.toRows)
private def box12587_0_gram0_left : Option (Grid 12) := box12587_0_gram0_leftRows.map Grid.ofRows
private theorem box12587_0_gram0_left_eq : splitChild? row12587Orientation.signs box12587_0_gram0_run0 0 0 3 10 (-111320701832466) false = box12587_0_gram0_left := by decide +kernel

private def box12587_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_0_gram0_run0 0 0 3 10 (-111320701832466) true).map Grid.toRows)
private def box12587_0_gram0_right : Option (Grid 12) := box12587_0_gram0_rightRows.map Grid.ofRows
private theorem box12587_0_gram0_right_eq : splitChild? row12587Orientation.signs box12587_0_gram0_run0 0 0 3 10 (-111320701832466) true = box12587_0_gram0_right := by decide +kernel

private theorem box12587_0_gram1_run : box12587_0_gram0_left.bind (run row12587Orientation.signs 0 0x0) = box12587_0_gram0_left :=
  run_from_zero row12587Orientation.signs 0 box12587_0_gram0_left

private def box12587_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_0_gram0_left 0 0 3 4 (75900152713972) false).map Grid.toRows)
private def box12587_0_gram1_left : Option (Grid 12) := box12587_0_gram1_leftRows.map Grid.ofRows
private theorem box12587_0_gram1_left_eq : splitChild? row12587Orientation.signs box12587_0_gram0_left 0 0 3 4 (75900152713972) false = box12587_0_gram1_left := by decide +kernel

private def box12587_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_0_gram0_left 0 0 3 4 (75900152713972) true).map Grid.toRows)
private def box12587_0_gram1_right : Option (Grid 12) := box12587_0_gram1_rightRows.map Grid.ofRows
private theorem box12587_0_gram1_right_eq : splitChild? row12587Orientation.signs box12587_0_gram0_left 0 0 3 4 (75900152713972) true = box12587_0_gram1_right := by decide +kernel

private def box12587_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_0_gram1_left.bind (run row12587Orientation.signs 1 0x8143))).map Grid.toRows)
private def box12587_0_gram2_run0 : Option (Grid 12) := box12587_0_gram2_run0Rows.map Grid.ofRows
private theorem box12587_0_gram2_run0_eq : (box12587_0_gram1_left.bind (run row12587Orientation.signs 1 0x8143)) = box12587_0_gram2_run0 := by decide +kernel

private theorem box12587_0_gram2_run : box12587_0_gram1_left.bind (run row12587Orientation.signs 1 0x8143) = box12587_0_gram2_run0 :=
  box12587_0_gram2_run0_eq

private def box12587_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_0_gram2_run0 0 0 3 10 (-157739010438956) false).map Grid.toRows)
private def box12587_0_gram2_left : Option (Grid 12) := box12587_0_gram2_leftRows.map Grid.ofRows
private theorem box12587_0_gram2_left_eq : splitChild? row12587Orientation.signs box12587_0_gram2_run0 0 0 3 10 (-157739010438956) false = box12587_0_gram2_left := by decide +kernel

private def box12587_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_0_gram2_run0 0 0 3 10 (-157739010438956) true).map Grid.toRows)
private def box12587_0_gram2_right : Option (Grid 12) := box12587_0_gram2_rightRows.map Grid.ofRows
private theorem box12587_0_gram2_right_eq : splitChild? row12587Orientation.signs box12587_0_gram2_run0 0 0 3 10 (-157739010438956) true = box12587_0_gram2_right := by decide +kernel

private def box12587_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_0_gram2_left.bind (run row12587Orientation.signs 10 0x64a542a5a26565978173a073708196ba87a3a943))).map Grid.toRows)
private def box12587_0_gram3_run0 : Option (Grid 12) := box12587_0_gram3_run0Rows.map Grid.ofRows
private theorem box12587_0_gram3_run0_eq : (box12587_0_gram2_left.bind (run row12587Orientation.signs 10 0x64a542a5a26565978173a073708196ba87a3a943)) = box12587_0_gram3_run0 := by decide +kernel

private theorem box12587_0_gram3_run : box12587_0_gram2_left.bind (run row12587Orientation.signs 10 0x64a542a5a26565978173a073708196ba87a3a943) = box12587_0_gram3_run0 :=
  box12587_0_gram3_run0_eq

private def box12587_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_0_gram3_run0 0 0 3 4 (44755015393941) false).map Grid.toRows)
private def box12587_0_gram3_left : Option (Grid 12) := box12587_0_gram3_leftRows.map Grid.ofRows
private theorem box12587_0_gram3_left_eq : splitChild? row12587Orientation.signs box12587_0_gram3_run0 0 0 3 4 (44755015393941) false = box12587_0_gram3_left := by decide +kernel

private def box12587_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_0_gram3_run0 0 0 3 4 (44755015393941) true).map Grid.toRows)
private def box12587_0_gram3_right : Option (Grid 12) := box12587_0_gram3_rightRows.map Grid.ofRows
private theorem box12587_0_gram3_right_eq : splitChild? row12587Orientation.signs box12587_0_gram3_run0 0 0 3 4 (44755015393941) true = box12587_0_gram3_right := by decide +kernel

private def box12587_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_0_gram3_left.bind (run row12587Orientation.signs 10 0x61522130708187313240b3987183984381434031))).map Grid.toRows)
private def box12587_0_gram4_run0 : Option (Grid 12) := box12587_0_gram4_run0Rows.map Grid.ofRows
private theorem box12587_0_gram4_run0_eq : (box12587_0_gram3_left.bind (run row12587Orientation.signs 10 0x61522130708187313240b3987183984381434031)) = box12587_0_gram4_run0 := by decide +kernel

private theorem box12587_0_gram4_run : box12587_0_gram3_left.bind (run row12587Orientation.signs 10 0x61522130708187313240b3987183984381434031) = box12587_0_gram4_run0 :=
  box12587_0_gram4_run0_eq

private def box12587_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_0_gram4_run0 0 0 3 10 (-180948164742201) false).map Grid.toRows)
private def box12587_0_gram4_left : Option (Grid 12) := box12587_0_gram4_leftRows.map Grid.ofRows
private theorem box12587_0_gram4_left_eq : splitChild? row12587Orientation.signs box12587_0_gram4_run0 0 0 3 10 (-180948164742201) false = box12587_0_gram4_left := by decide +kernel

private def box12587_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_0_gram4_run0 0 0 3 10 (-180948164742201) true).map Grid.toRows)
private def box12587_0_gram4_right : Option (Grid 12) := box12587_0_gram4_rightRows.map Grid.ofRows
private theorem box12587_0_gram4_right_eq : splitChild? row12587Orientation.signs box12587_0_gram4_run0 0 0 3 10 (-180948164742201) true = box12587_0_gram4_right := by decide +kernel

private def box12587_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_0_gram4_left.bind (run row12587Orientation.signs 19 0x64306320649774a3605260a13240743096ba659795a450a461a340a3a173a073a94370a1a031))).map Grid.toRows)
private def box12587_0_gram5_run0 : Option (Grid 12) := box12587_0_gram5_run0Rows.map Grid.ofRows
private theorem box12587_0_gram5_run0_eq : (box12587_0_gram4_left.bind (run row12587Orientation.signs 19 0x64306320649774a3605260a13240743096ba659795a450a461a340a3a173a073a94370a1a031)) = box12587_0_gram5_run0 := by decide +kernel

private theorem box12587_0_gram5_run : box12587_0_gram4_left.bind (run row12587Orientation.signs 19 0x64306320649774a3605260a13240743096ba659795a450a461a340a3a173a073a94370a1a031) = box12587_0_gram5_run0 :=
  box12587_0_gram5_run0_eq

def box12587_0_gram5 : Tree 12 := .close 19 0x64306320649774a3605260a13240743096ba659795a450a461a340a3a173a073a94370a1a031
private theorem box12587_0_gram5_checked : box12587_0_gram5.checkToFrom row12587Orientation.signs (fun _ => false) box12587_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box12587_0_gram5_run (by decide +kernel)

private def box12587_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_0_gram4_right.bind (run row12587Orientation.signs 32 0x65326340324053a863a7659740a68593604353626052643296a163a1a67161a0612064b961a750a4b4937183a07391436052708153a885a793a750a487a3a073a043))).map Grid.toRows)
private def box12587_0_gram6_run0 : Option (Grid 12) := box12587_0_gram6_run0Rows.map Grid.ofRows
private theorem box12587_0_gram6_run0_eq : (box12587_0_gram4_right.bind (run row12587Orientation.signs 32 0x65326340324053a863a7659740a68593604353626052643296a163a1a67161a0612064b961a750a4b4937183a07391436052708153a885a793a750a487a3a073a043)) = box12587_0_gram6_run0 := by decide +kernel

private def box12587_0_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_0_gram6_run0.bind (run row12587Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12587_0_gram6_run32 : Option (Grid 12) := box12587_0_gram6_run32Rows.map Grid.ofRows
private theorem box12587_0_gram6_run32_eq : (box12587_0_gram6_run0.bind (run row12587Orientation.signs 1 0x6532)) = box12587_0_gram6_run32 := by decide +kernel

private theorem box12587_0_gram6_run : box12587_0_gram4_right.bind (run row12587Orientation.signs 33 0x65326340324053a863a7659740a68593604353626052643296a163a1a67161a0612064b961a750a4b4937183a07391436052708153a885a793a750a487a3a073a043) = box12587_0_gram6_run32 :=
  run_from_eq row12587Orientation.signs 32 1 0x65326340324053a863a7659740a68593604353626052643296a163a1a67161a0612064b961a750a4b4937183a07391436052708153a885a793a750a487a3a073a043 box12587_0_gram6_run0_eq (box12587_0_gram6_run32_eq)

def box12587_0_gram6 : Tree 12 := .close 33 0x65326340324053a863a7659740a68593604353626052643296a163a1a67161a0612064b961a750a4b4937183a07391436052708153a885a793a750a487a3a073a043
private theorem box12587_0_gram6_checked : box12587_0_gram6.checkToFrom row12587Orientation.signs (fun _ => false) box12587_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box12587_0_gram6_run (by decide +kernel)

def box12587_0_gram4 : Tree 12 := .split 10 0x61522130708187313240b3987183984381434031 3 10 (-180948164742201) box12587_0_gram5 box12587_0_gram6
private theorem box12587_0_gram4_checked : box12587_0_gram4.checkToFrom row12587Orientation.signs (fun _ => false) box12587_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box12587_0_gram4_run box12587_0_gram4_left_eq box12587_0_gram4_right_eq box12587_0_gram5_checked box12587_0_gram6_checked

private def box12587_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_0_gram3_right.bind (run row12587Orientation.signs 2 0xa0434031))).map Grid.toRows)
private def box12587_0_gram7_run0 : Option (Grid 12) := box12587_0_gram7_run0Rows.map Grid.ofRows
private theorem box12587_0_gram7_run0_eq : (box12587_0_gram3_right.bind (run row12587Orientation.signs 2 0xa0434031)) = box12587_0_gram7_run0 := by decide +kernel

private theorem box12587_0_gram7_run : box12587_0_gram3_right.bind (run row12587Orientation.signs 2 0xa0434031) = box12587_0_gram7_run0 :=
  box12587_0_gram7_run0_eq

def box12587_0_gram7 : Tree 12 := .close 2 0xa0434031
private theorem box12587_0_gram7_checked : box12587_0_gram7.checkToFrom row12587Orientation.signs (fun _ => false) box12587_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box12587_0_gram7_run (by decide +kernel)

def box12587_0_gram3 : Tree 12 := .split 10 0x64a542a5a26565978173a073708196ba87a3a943 3 4 (44755015393941) box12587_0_gram4 box12587_0_gram7
private theorem box12587_0_gram3_checked : box12587_0_gram3.checkToFrom row12587Orientation.signs (fun _ => false) box12587_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box12587_0_gram3_run box12587_0_gram3_left_eq box12587_0_gram3_right_eq box12587_0_gram4_checked box12587_0_gram7_checked

private def box12587_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_0_gram2_right.bind (run row12587Orientation.signs 1 0x63a7))).map Grid.toRows)
private def box12587_0_gram8_run0 : Option (Grid 12) := box12587_0_gram8_run0Rows.map Grid.ofRows
private theorem box12587_0_gram8_run0_eq : (box12587_0_gram2_right.bind (run row12587Orientation.signs 1 0x63a7)) = box12587_0_gram8_run0 := by decide +kernel

private theorem box12587_0_gram8_run : box12587_0_gram2_right.bind (run row12587Orientation.signs 1 0x63a7) = box12587_0_gram8_run0 :=
  box12587_0_gram8_run0_eq

private def box12587_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_0_gram8_run0 0 0 3 4 (44755015393941) false).map Grid.toRows)
private def box12587_0_gram8_left : Option (Grid 12) := box12587_0_gram8_leftRows.map Grid.ofRows
private theorem box12587_0_gram8_left_eq : splitChild? row12587Orientation.signs box12587_0_gram8_run0 0 0 3 4 (44755015393941) false = box12587_0_gram8_left := by decide +kernel

private def box12587_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_0_gram8_run0 0 0 3 4 (44755015393941) true).map Grid.toRows)
private def box12587_0_gram8_right : Option (Grid 12) := box12587_0_gram8_rightRows.map Grid.ofRows
private theorem box12587_0_gram8_right_eq : splitChild? row12587Orientation.signs box12587_0_gram8_run0 0 0 3 4 (44755015393941) true = box12587_0_gram8_right := by decide +kernel

private def box12587_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_0_gram8_left.bind (run row12587Orientation.signs 7 0x21303240b3989843814353414031))).map Grid.toRows)
private def box12587_0_gram9_run0 : Option (Grid 12) := box12587_0_gram9_run0Rows.map Grid.ofRows
private theorem box12587_0_gram9_run0_eq : (box12587_0_gram8_left.bind (run row12587Orientation.signs 7 0x21303240b3989843814353414031)) = box12587_0_gram9_run0 := by decide +kernel

private theorem box12587_0_gram9_run : box12587_0_gram8_left.bind (run row12587Orientation.signs 7 0x21303240b3989843814353414031) = box12587_0_gram9_run0 :=
  box12587_0_gram9_run0_eq

private def box12587_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_0_gram9_run0 0 0 3 10 (-134529856135711) false).map Grid.toRows)
private def box12587_0_gram9_left : Option (Grid 12) := box12587_0_gram9_leftRows.map Grid.ofRows
private theorem box12587_0_gram9_left_eq : splitChild? row12587Orientation.signs box12587_0_gram9_run0 0 0 3 10 (-134529856135711) false = box12587_0_gram9_left := by decide +kernel

private def box12587_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_0_gram9_run0 0 0 3 10 (-134529856135711) true).map Grid.toRows)
private def box12587_0_gram9_right : Option (Grid 12) := box12587_0_gram9_rightRows.map Grid.ofRows
private theorem box12587_0_gram9_right_eq : splitChild? row12587Orientation.signs box12587_0_gram9_run0 0 0 3 10 (-134529856135711) true = box12587_0_gram9_right := by decide +kernel

private def box12587_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_0_gram9_left.bind (run row12587Orientation.signs 32 0x60436052603263406320659740a6605296a160a1612064b96597605296a1612064a550a4a0736052708161a750a4b49371838173a0739143708193a76597968787a3a943))).map Grid.toRows)
private def box12587_0_gram10_run0 : Option (Grid 12) := box12587_0_gram10_run0Rows.map Grid.ofRows
private theorem box12587_0_gram10_run0_eq : (box12587_0_gram9_left.bind (run row12587Orientation.signs 32 0x60436052603263406320659740a6605296a160a1612064b96597605296a1612064a550a4a0736052708161a750a4b49371838173a0739143708193a76597968787a3a943)) = box12587_0_gram10_run0 := by decide +kernel

private def box12587_0_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_0_gram10_run0.bind (run row12587Orientation.signs 2 0x60436052))).map Grid.toRows)
private def box12587_0_gram10_run32 : Option (Grid 12) := box12587_0_gram10_run32Rows.map Grid.ofRows
private theorem box12587_0_gram10_run32_eq : (box12587_0_gram10_run0.bind (run row12587Orientation.signs 2 0x60436052)) = box12587_0_gram10_run32 := by decide +kernel

private theorem box12587_0_gram10_run : box12587_0_gram9_left.bind (run row12587Orientation.signs 34 0x60436052603263406320659740a6605296a160a1612064b96597605296a1612064a550a4a0736052708161a750a4b49371838173a0739143708193a76597968787a3a943) = box12587_0_gram10_run32 :=
  run_from_eq row12587Orientation.signs 32 2 0x60436052603263406320659740a6605296a160a1612064b96597605296a1612064a550a4a0736052708161a750a4b49371838173a0739143708193a76597968787a3a943 box12587_0_gram10_run0_eq (box12587_0_gram10_run32_eq)

def box12587_0_gram10 : Tree 12 := .close 34 0x60436052603263406320659740a6605296a160a1612064b96597605296a1612064a550a4a0736052708161a750a4b49371838173a0739143708193a76597968787a3a943
private theorem box12587_0_gram10_checked : box12587_0_gram10.checkToFrom row12587Orientation.signs (fun _ => false) box12587_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box12587_0_gram10_run (by decide +kernel)

private def box12587_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_0_gram9_right.bind (run row12587Orientation.signs 8 0x5362635253a963a853a8659796a3a943))).map Grid.toRows)
private def box12587_0_gram11_run0 : Option (Grid 12) := box12587_0_gram11_run0Rows.map Grid.ofRows
private theorem box12587_0_gram11_run0_eq : (box12587_0_gram9_right.bind (run row12587Orientation.signs 8 0x5362635253a963a853a8659796a3a943)) = box12587_0_gram11_run0 := by decide +kernel

private theorem box12587_0_gram11_run : box12587_0_gram9_right.bind (run row12587Orientation.signs 8 0x5362635253a963a853a8659796a3a943) = box12587_0_gram11_run0 :=
  box12587_0_gram11_run0_eq

def box12587_0_gram11 : Tree 12 := .close 8 0x5362635253a963a853a8659796a3a943
private theorem box12587_0_gram11_checked : box12587_0_gram11.checkToFrom row12587Orientation.signs (fun _ => false) box12587_0_gram9_right = true :=
  Tree.checkToFrom_close_eq box12587_0_gram11_run (by decide +kernel)

def box12587_0_gram9 : Tree 12 := .split 7 0x21303240b3989843814353414031 3 10 (-134529856135711) box12587_0_gram10 box12587_0_gram11
private theorem box12587_0_gram9_checked : box12587_0_gram9.checkToFrom row12587Orientation.signs (fun _ => false) box12587_0_gram8_left = true :=
  Tree.checkToFrom_split_eq box12587_0_gram9_run box12587_0_gram9_left_eq box12587_0_gram9_right_eq box12587_0_gram10_checked box12587_0_gram11_checked

private def box12587_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_0_gram8_right.bind (run row12587Orientation.signs 9 0x80747483804387a187314031432081434031))).map Grid.toRows)
private def box12587_0_gram12_run0 : Option (Grid 12) := box12587_0_gram12_run0Rows.map Grid.ofRows
private theorem box12587_0_gram12_run0_eq : (box12587_0_gram8_right.bind (run row12587Orientation.signs 9 0x80747483804387a187314031432081434031)) = box12587_0_gram12_run0 := by decide +kernel

private theorem box12587_0_gram12_run : box12587_0_gram8_right.bind (run row12587Orientation.signs 9 0x80747483804387a187314031432081434031) = box12587_0_gram12_run0 :=
  box12587_0_gram12_run0_eq

def box12587_0_gram12 : Tree 12 := .close 9 0x80747483804387a187314031432081434031
private theorem box12587_0_gram12_checked : box12587_0_gram12.checkToFrom row12587Orientation.signs (fun _ => false) box12587_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box12587_0_gram12_run (by decide +kernel)

def box12587_0_gram8 : Tree 12 := .split 1 0x63a7 3 4 (44755015393941) box12587_0_gram9 box12587_0_gram12
private theorem box12587_0_gram8_checked : box12587_0_gram8.checkToFrom row12587Orientation.signs (fun _ => false) box12587_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box12587_0_gram8_run box12587_0_gram8_left_eq box12587_0_gram8_right_eq box12587_0_gram9_checked box12587_0_gram12_checked

def box12587_0_gram2 : Tree 12 := .split 1 0x8143 3 10 (-157739010438956) box12587_0_gram3 box12587_0_gram8
private theorem box12587_0_gram2_checked : box12587_0_gram2.checkToFrom row12587Orientation.signs (fun _ => false) box12587_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box12587_0_gram2_run box12587_0_gram2_left_eq box12587_0_gram2_right_eq box12587_0_gram3_checked box12587_0_gram8_checked

private def box12587_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_0_gram1_right.bind (run row12587Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12587_0_gram13_run0 : Option (Grid 12) := box12587_0_gram13_run0Rows.map Grid.ofRows
private theorem box12587_0_gram13_run0_eq : (box12587_0_gram1_right.bind (run row12587Orientation.signs 2 0x43204031)) = box12587_0_gram13_run0 := by decide +kernel

private theorem box12587_0_gram13_run : box12587_0_gram1_right.bind (run row12587Orientation.signs 2 0x43204031) = box12587_0_gram13_run0 :=
  box12587_0_gram13_run0_eq

def box12587_0_gram13 : Tree 12 := .close 2 0x43204031
private theorem box12587_0_gram13_checked : box12587_0_gram13.checkToFrom row12587Orientation.signs (fun _ => false) box12587_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box12587_0_gram13_run (by decide +kernel)

def box12587_0_gram1 : Tree 12 := .split 0 0x0 3 4 (75900152713972) box12587_0_gram2 box12587_0_gram13
private theorem box12587_0_gram1_checked : box12587_0_gram1.checkToFrom row12587Orientation.signs (fun _ => false) box12587_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box12587_0_gram1_run box12587_0_gram1_left_eq box12587_0_gram1_right_eq box12587_0_gram2_checked box12587_0_gram13_checked

private def box12587_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_0_gram0_right.bind (run row12587Orientation.signs 20 0x934191a743a5a953536253a86597a38695a496a38573a953536263a863a753a7659787a396a3a983))).map Grid.toRows)
private def box12587_0_gram14_run0 : Option (Grid 12) := box12587_0_gram14_run0Rows.map Grid.ofRows
private theorem box12587_0_gram14_run0_eq : (box12587_0_gram0_right.bind (run row12587Orientation.signs 20 0x934191a743a5a953536253a86597a38695a496a38573a953536263a863a753a7659787a396a3a983)) = box12587_0_gram14_run0 := by decide +kernel

private theorem box12587_0_gram14_run : box12587_0_gram0_right.bind (run row12587Orientation.signs 20 0x934191a743a5a953536253a86597a38695a496a38573a953536263a863a753a7659787a396a3a983) = box12587_0_gram14_run0 :=
  box12587_0_gram14_run0_eq

def box12587_0_gram14 : Tree 12 := .close 20 0x934191a743a5a953536253a86597a38695a496a38573a953536263a863a753a7659787a396a3a983
private theorem box12587_0_gram14_checked : box12587_0_gram14.checkToFrom row12587Orientation.signs (fun _ => false) box12587_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box12587_0_gram14_run (by decide +kernel)

def box12587_0_gram0 : Tree 12 := .split 10 0x3210213032102130321042a5a265b38465a24381 3 10 (-111320701832466) box12587_0_gram1 box12587_0_gram14
private theorem box12587_0_gram0_checked : box12587_0_gram0.checkToFrom row12587Orientation.signs (fun _ => false) box12587_0_start = true :=
  Tree.checkToFrom_split_eq box12587_0_gram0_run box12587_0_gram0_left_eq box12587_0_gram0_right_eq box12587_0_gram1_checked box12587_0_gram14_checked

def box12587_0 : CoherenceTree 12 := .box box12587_0_gram0

theorem box12587_0_checked : box12587_0.withAngles row12587Pattern row12587Orientation.signs row12587Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12587Pattern) (s := row12587Orientation.signs) (cuts := row12587Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box12587_0_gram0)
    box12587_0_start_eq box12587_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
