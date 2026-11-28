module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_12_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram300_left.bind (run row27686Orientation.signs 9 0x9741914095314031a9749143a47143719741))).map Grid.toRows)
private def box27686_12_gram301_run0 : Option (Grid 12) := box27686_12_gram301_run0Rows.map Grid.ofRows
private theorem box27686_12_gram301_run0_eq : (box27686_12_gram300_left.bind (run row27686Orientation.signs 9 0x9741914095314031a9749143a47143719741)) = box27686_12_gram301_run0 := by decide +kernel

private theorem box27686_12_gram301_run : box27686_12_gram300_left.bind (run row27686Orientation.signs 9 0x9741914095314031a9749143a47143719741) = box27686_12_gram301_run0 :=
  box27686_12_gram301_run0_eq

private def box27686_12_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram301_run0 0 0 1 10 (136392300865726) false).map Grid.toRows)
private def box27686_12_gram301_left : Option (Grid 12) := box27686_12_gram301_leftRows.map Grid.ofRows
private theorem box27686_12_gram301_left_eq : splitChild? row27686Orientation.signs box27686_12_gram301_run0 0 0 1 10 (136392300865726) false = box27686_12_gram301_left := by decide +kernel

private def box27686_12_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram301_run0 0 0 1 10 (136392300865726) true).map Grid.toRows)
private def box27686_12_gram301_right : Option (Grid 12) := box27686_12_gram301_rightRows.map Grid.ofRows
private theorem box27686_12_gram301_right_eq : splitChild? row27686Orientation.signs box27686_12_gram301_run0 0 0 1 10 (136392300865726) true = box27686_12_gram301_right := by decide +kernel

private theorem box27686_12_gram302_run : box27686_12_gram301_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram301_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram301_left

private def box27686_12_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram301_left 0 0 3 7 (-21694348053361) false).map Grid.toRows)
private def box27686_12_gram302_left : Option (Grid 12) := box27686_12_gram302_leftRows.map Grid.ofRows
private theorem box27686_12_gram302_left_eq : splitChild? row27686Orientation.signs box27686_12_gram301_left 0 0 3 7 (-21694348053361) false = box27686_12_gram302_left := by decide +kernel

private def box27686_12_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram301_left 0 0 3 7 (-21694348053361) true).map Grid.toRows)
private def box27686_12_gram302_right : Option (Grid 12) := box27686_12_gram302_rightRows.map Grid.ofRows
private theorem box27686_12_gram302_right_eq : splitChild? row27686Orientation.signs box27686_12_gram301_left 0 0 3 7 (-21694348053361) true = box27686_12_gram302_right := by decide +kernel

private def box27686_12_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram302_left.bind (run row27686Orientation.signs 7 0x4031974087a39143a37143717031))).map Grid.toRows)
private def box27686_12_gram303_run0 : Option (Grid 12) := box27686_12_gram303_run0Rows.map Grid.ofRows
private theorem box27686_12_gram303_run0_eq : (box27686_12_gram302_left.bind (run row27686Orientation.signs 7 0x4031974087a39143a37143717031)) = box27686_12_gram303_run0 := by decide +kernel

private theorem box27686_12_gram303_run : box27686_12_gram302_left.bind (run row27686Orientation.signs 7 0x4031974087a39143a37143717031) = box27686_12_gram303_run0 :=
  box27686_12_gram303_run0_eq

private def box27686_12_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram303_run0 0 0 1 7 (-101493843031803) false).map Grid.toRows)
private def box27686_12_gram303_left : Option (Grid 12) := box27686_12_gram303_leftRows.map Grid.ofRows
private theorem box27686_12_gram303_left_eq : splitChild? row27686Orientation.signs box27686_12_gram303_run0 0 0 1 7 (-101493843031803) false = box27686_12_gram303_left := by decide +kernel

private def box27686_12_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram303_run0 0 0 1 7 (-101493843031803) true).map Grid.toRows)
private def box27686_12_gram303_right : Option (Grid 12) := box27686_12_gram303_rightRows.map Grid.ofRows
private theorem box27686_12_gram303_right_eq : splitChild? row27686Orientation.signs box27686_12_gram303_run0 0 0 1 7 (-101493843031803) true = box27686_12_gram303_right := by decide +kernel

private def box27686_12_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram303_left.bind (run row27686Orientation.signs 21 0x41a884a781a7a4878174879384939873a490a940974087a3a983a07390439871a471a371437173417031))).map Grid.toRows)
private def box27686_12_gram304_run0 : Option (Grid 12) := box27686_12_gram304_run0Rows.map Grid.ofRows
private theorem box27686_12_gram304_run0_eq : (box27686_12_gram303_left.bind (run row27686Orientation.signs 21 0x41a884a781a7a4878174879384939873a490a940974087a3a983a07390439871a471a371437173417031)) = box27686_12_gram304_run0 := by decide +kernel

private theorem box27686_12_gram304_run : box27686_12_gram303_left.bind (run row27686Orientation.signs 21 0x41a884a781a7a4878174879384939873a490a940974087a3a983a07390439871a471a371437173417031) = box27686_12_gram304_run0 :=
  box27686_12_gram304_run0_eq

def box27686_12_gram304 : Tree 12 := .close 21 0x41a884a781a7a4878174879384939873a490a940974087a3a983a07390439871a471a371437173417031
private theorem box27686_12_gram304_checked : box27686_12_gram304.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram303_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram304_run (by decide +kernel)

private def box27686_12_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram303_right.bind (run row27686Orientation.signs 26 0x52b6b2a3ba83b573a2735273a371327073a8b398a387b7948793b7839783987353717031974087a3879375a19871a37173417031))).map Grid.toRows)
private def box27686_12_gram305_run0 : Option (Grid 12) := box27686_12_gram305_run0Rows.map Grid.ofRows
private theorem box27686_12_gram305_run0_eq : (box27686_12_gram303_right.bind (run row27686Orientation.signs 26 0x52b6b2a3ba83b573a2735273a371327073a8b398a387b7948793b7839783987353717031974087a3879375a19871a37173417031)) = box27686_12_gram305_run0 := by decide +kernel

private theorem box27686_12_gram305_run : box27686_12_gram303_right.bind (run row27686Orientation.signs 26 0x52b6b2a3ba83b573a2735273a371327073a8b398a387b7948793b7839783987353717031974087a3879375a19871a37173417031) = box27686_12_gram305_run0 :=
  box27686_12_gram305_run0_eq

def box27686_12_gram305 : Tree 12 := .close 26 0x52b6b2a3ba83b573a2735273a371327073a8b398a387b7948793b7839783987353717031974087a3879375a19871a37173417031
private theorem box27686_12_gram305_checked : box27686_12_gram305.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram303_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram305_run (by decide +kernel)

def box27686_12_gram303 : Tree 12 := .split 7 0x4031974087a39143a37143717031 1 7 (-101493843031803) box27686_12_gram304 box27686_12_gram305
private theorem box27686_12_gram303_checked : box27686_12_gram303.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram302_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram303_run box27686_12_gram303_left_eq box27686_12_gram303_right_eq box27686_12_gram304_checked box27686_12_gram305_checked

private theorem box27686_12_gram306_run : box27686_12_gram302_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram302_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram302_right

private def box27686_12_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram302_right 0 0 1 7 (-101493843031803) false).map Grid.toRows)
private def box27686_12_gram306_left : Option (Grid 12) := box27686_12_gram306_leftRows.map Grid.ofRows
private theorem box27686_12_gram306_left_eq : splitChild? row27686Orientation.signs box27686_12_gram302_right 0 0 1 7 (-101493843031803) false = box27686_12_gram306_left := by decide +kernel

private def box27686_12_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram302_right 0 0 1 7 (-101493843031803) true).map Grid.toRows)
private def box27686_12_gram306_right : Option (Grid 12) := box27686_12_gram306_rightRows.map Grid.ofRows
private theorem box27686_12_gram306_right_eq : splitChild? row27686Orientation.signs box27686_12_gram302_right 0 0 1 7 (-101493843031803) true = box27686_12_gram306_right := by decide +kernel

private def box27686_12_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram306_left.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031))).map Grid.toRows)
private def box27686_12_gram307_run0 : Option (Grid 12) := box27686_12_gram307_run0Rows.map Grid.ofRows
private theorem box27686_12_gram307_run0_eq : (box27686_12_gram306_left.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031)) = box27686_12_gram307_run0 := by decide +kernel

private theorem box27686_12_gram307_run : box27686_12_gram306_left.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031) = box27686_12_gram307_run0 :=
  box27686_12_gram307_run0_eq

def box27686_12_gram307 : Tree 12 := .close 7 0x73a887939871974087a3a3717031
private theorem box27686_12_gram307_checked : box27686_12_gram307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram306_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram307_run (by decide +kernel)

private def box27686_12_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram306_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7818741b7a8b265b5738173ba81b78184718741b398b198b19398739173817384719740b398b79487938493978398735273987140313270974087a375a375a1a371537143717031))).map Grid.toRows)
private def box27686_12_gram308_run0 : Option (Grid 12) := box27686_12_gram308_run0Rows.map Grid.ofRows
private theorem box27686_12_gram308_run0_eq : (box27686_12_gram306_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7818741b7a8b265b5738173ba81b78184718741b398b198b19398739173817384719740b398b79487938493978398735273987140313270974087a375a375a1a371537143717031)) = box27686_12_gram308_run0 := by decide +kernel

private def box27686_12_gram308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram308_run0.bind (run row27686Orientation.signs 8 0x52b6b573b273b732b7818741b7a8b265))).map Grid.toRows)
private def box27686_12_gram308_run32 : Option (Grid 12) := box27686_12_gram308_run32Rows.map Grid.ofRows
private theorem box27686_12_gram308_run32_eq : (box27686_12_gram308_run0.bind (run row27686Orientation.signs 8 0x52b6b573b273b732b7818741b7a8b265)) = box27686_12_gram308_run32 := by decide +kernel

private theorem box27686_12_gram308_run : box27686_12_gram306_right.bind (run row27686Orientation.signs 40 0x52b6b573b273b732b7818741b7a8b265b5738173ba81b78184718741b398b198b19398739173817384719740b398b79487938493978398735273987140313270974087a375a375a1a371537143717031) = box27686_12_gram308_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x52b6b573b273b732b7818741b7a8b265b5738173ba81b78184718741b398b198b19398739173817384719740b398b79487938493978398735273987140313270974087a375a375a1a371537143717031 box27686_12_gram308_run0_eq (box27686_12_gram308_run32_eq)

def box27686_12_gram308 : Tree 12 := .close 40 0x52b6b573b273b732b7818741b7a8b265b5738173ba81b78184718741b398b198b19398739173817384719740b398b79487938493978398735273987140313270974087a375a375a1a371537143717031
private theorem box27686_12_gram308_checked : box27686_12_gram308.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram306_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram308_run (by decide +kernel)

def box27686_12_gram306 : Tree 12 := .split 0 0x0 1 7 (-101493843031803) box27686_12_gram307 box27686_12_gram308
private theorem box27686_12_gram306_checked : box27686_12_gram306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram302_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram306_run box27686_12_gram306_left_eq box27686_12_gram306_right_eq box27686_12_gram307_checked box27686_12_gram308_checked

def box27686_12_gram302 : Tree 12 := .split 0 0x0 3 7 (-21694348053361) box27686_12_gram303 box27686_12_gram306
private theorem box27686_12_gram302_checked : box27686_12_gram302.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram301_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram302_run box27686_12_gram302_left_eq box27686_12_gram302_right_eq box27686_12_gram303_checked box27686_12_gram306_checked

private def box27686_12_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram301_right.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_12_gram309_run0 : Option (Grid 12) := box27686_12_gram309_run0Rows.map Grid.ofRows
private theorem box27686_12_gram309_run0_eq : (box27686_12_gram301_right.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_12_gram309_run0 := by decide +kernel

private theorem box27686_12_gram309_run : box27686_12_gram301_right.bind (run row27686Orientation.signs 1 0x87a1) = box27686_12_gram309_run0 :=
  box27686_12_gram309_run0_eq

private def box27686_12_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram309_run0 0 0 3 7 (-21694348053361) false).map Grid.toRows)
private def box27686_12_gram309_left : Option (Grid 12) := box27686_12_gram309_leftRows.map Grid.ofRows
private theorem box27686_12_gram309_left_eq : splitChild? row27686Orientation.signs box27686_12_gram309_run0 0 0 3 7 (-21694348053361) false = box27686_12_gram309_left := by decide +kernel

private def box27686_12_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram309_run0 0 0 3 7 (-21694348053361) true).map Grid.toRows)
private def box27686_12_gram309_right : Option (Grid 12) := box27686_12_gram309_rightRows.map Grid.ofRows
private theorem box27686_12_gram309_right_eq : splitChild? row27686Orientation.signs box27686_12_gram309_run0 0 0 3 7 (-21694348053361) true = box27686_12_gram309_right := by decide +kernel

private def box27686_12_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram309_left.bind (run row27686Orientation.signs 17 0x984080a387938493809198718471a041843140313270974087a3a371437197317031))).map Grid.toRows)
private def box27686_12_gram310_run0 : Option (Grid 12) := box27686_12_gram310_run0Rows.map Grid.ofRows
private theorem box27686_12_gram310_run0_eq : (box27686_12_gram309_left.bind (run row27686Orientation.signs 17 0x984080a387938493809198718471a041843140313270974087a3a371437197317031)) = box27686_12_gram310_run0 := by decide +kernel

private theorem box27686_12_gram310_run : box27686_12_gram309_left.bind (run row27686Orientation.signs 17 0x984080a387938493809198718471a041843140313270974087a3a371437197317031) = box27686_12_gram310_run0 :=
  box27686_12_gram310_run0_eq

private def box27686_12_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram310_run0 0 0 1 10 (148025120143701) false).map Grid.toRows)
private def box27686_12_gram310_left : Option (Grid 12) := box27686_12_gram310_leftRows.map Grid.ofRows
private theorem box27686_12_gram310_left_eq : splitChild? row27686Orientation.signs box27686_12_gram310_run0 0 0 1 10 (148025120143701) false = box27686_12_gram310_left := by decide +kernel

private def box27686_12_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram310_run0 0 0 1 10 (148025120143701) true).map Grid.toRows)
private def box27686_12_gram310_right : Option (Grid 12) := box27686_12_gram310_rightRows.map Grid.ofRows
private theorem box27686_12_gram310_right_eq : splitChild? row27686Orientation.signs box27686_12_gram310_run0 0 0 1 10 (148025120143701) true = box27686_12_gram310_right := by decide +kernel

private theorem box27686_12_gram311_run : box27686_12_gram310_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram310_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram310_left

private def box27686_12_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram310_left 0 0 1 7 (-101493843031803) false).map Grid.toRows)
private def box27686_12_gram311_left : Option (Grid 12) := box27686_12_gram311_leftRows.map Grid.ofRows
private theorem box27686_12_gram311_left_eq : splitChild? row27686Orientation.signs box27686_12_gram310_left 0 0 1 7 (-101493843031803) false = box27686_12_gram311_left := by decide +kernel

private def box27686_12_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram310_left 0 0 1 7 (-101493843031803) true).map Grid.toRows)
private def box27686_12_gram311_right : Option (Grid 12) := box27686_12_gram311_rightRows.map Grid.ofRows
private theorem box27686_12_gram311_right_eq : splitChild? row27686Orientation.signs box27686_12_gram310_left 0 0 1 7 (-101493843031803) true = box27686_12_gram311_right := by decide +kernel

private def box27686_12_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram311_left.bind (run row27686Orientation.signs 7 0x73a88793a3419740a47173417031))).map Grid.toRows)
private def box27686_12_gram312_run0 : Option (Grid 12) := box27686_12_gram312_run0Rows.map Grid.ofRows
private theorem box27686_12_gram312_run0_eq : (box27686_12_gram311_left.bind (run row27686Orientation.signs 7 0x73a88793a3419740a47173417031)) = box27686_12_gram312_run0 := by decide +kernel

private theorem box27686_12_gram312_run : box27686_12_gram311_left.bind (run row27686Orientation.signs 7 0x73a88793a3419740a47173417031) = box27686_12_gram312_run0 :=
  box27686_12_gram312_run0_eq

def box27686_12_gram312 : Tree 12 := .close 7 0x73a88793a3419740a47173417031
private theorem box27686_12_gram312_checked : box27686_12_gram312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram311_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram312_run (by decide +kernel)

private def box27686_12_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram311_right.bind (run row27686Orientation.signs 30 0x52b6b265b2a3b573a2735273b78153713270b398b198b79475a38793b19398739731703197409140b39887a3987391439043a3715371437173417031))).map Grid.toRows)
private def box27686_12_gram313_run0 : Option (Grid 12) := box27686_12_gram313_run0Rows.map Grid.ofRows
private theorem box27686_12_gram313_run0_eq : (box27686_12_gram311_right.bind (run row27686Orientation.signs 30 0x52b6b265b2a3b573a2735273b78153713270b398b198b79475a38793b19398739731703197409140b39887a3987391439043a3715371437173417031)) = box27686_12_gram313_run0 := by decide +kernel

private theorem box27686_12_gram313_run : box27686_12_gram311_right.bind (run row27686Orientation.signs 30 0x52b6b265b2a3b573a2735273b78153713270b398b198b79475a38793b19398739731703197409140b39887a3987391439043a3715371437173417031) = box27686_12_gram313_run0 :=
  box27686_12_gram313_run0_eq

def box27686_12_gram313 : Tree 12 := .close 30 0x52b6b265b2a3b573a2735273b78153713270b398b198b79475a38793b19398739731703197409140b39887a3987391439043a3715371437173417031
private theorem box27686_12_gram313_checked : box27686_12_gram313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram311_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram313_run (by decide +kernel)

def box27686_12_gram311 : Tree 12 := .split 0 0x0 1 7 (-101493843031803) box27686_12_gram312 box27686_12_gram313
private theorem box27686_12_gram311_checked : box27686_12_gram311.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram310_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram311_run box27686_12_gram311_left_eq box27686_12_gram311_right_eq box27686_12_gram312_checked box27686_12_gram313_checked

private def box27686_12_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram310_right.bind (run row27686Orientation.signs 9 0x9140b794b783b3988493987387a3a371a041))).map Grid.toRows)
private def box27686_12_gram314_run0 : Option (Grid 12) := box27686_12_gram314_run0Rows.map Grid.ofRows
private theorem box27686_12_gram314_run0_eq : (box27686_12_gram310_right.bind (run row27686Orientation.signs 9 0x9140b794b783b3988493987387a3a371a041)) = box27686_12_gram314_run0 := by decide +kernel

private theorem box27686_12_gram314_run : box27686_12_gram310_right.bind (run row27686Orientation.signs 9 0x9140b794b783b3988493987387a3a371a041) = box27686_12_gram314_run0 :=
  box27686_12_gram314_run0_eq

private def box27686_12_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram314_run0 0 0 1 7 (-101493843031803) false).map Grid.toRows)
private def box27686_12_gram314_left : Option (Grid 12) := box27686_12_gram314_leftRows.map Grid.ofRows
private theorem box27686_12_gram314_left_eq : splitChild? row27686Orientation.signs box27686_12_gram314_run0 0 0 1 7 (-101493843031803) false = box27686_12_gram314_left := by decide +kernel

private def box27686_12_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram314_run0 0 0 1 7 (-101493843031803) true).map Grid.toRows)
private def box27686_12_gram314_right : Option (Grid 12) := box27686_12_gram314_rightRows.map Grid.ofRows
private theorem box27686_12_gram314_right_eq : splitChild? row27686Orientation.signs box27686_12_gram314_run0 0 0 1 7 (-101493843031803) true = box27686_12_gram314_right := by decide +kernel

private def box27686_12_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram314_left.bind (run row27686Orientation.signs 32 0x73b5b79575b3b7a3b5739573ba32b7325371327095b8b398b375b265b79475a3b78397839873b5738573a2735273857153718741703132709740b398b79487a375a38493b783987375a1a37143718741734197317031))).map Grid.toRows)
private def box27686_12_gram315_run0 : Option (Grid 12) := box27686_12_gram315_run0Rows.map Grid.ofRows
private theorem box27686_12_gram315_run0_eq : (box27686_12_gram314_left.bind (run row27686Orientation.signs 32 0x73b5b79575b3b7a3b5739573ba32b7325371327095b8b398b375b265b79475a3b78397839873b5738573a2735273857153718741703132709740b398b79487a375a38493b783987375a1a37143718741734197317031)) = box27686_12_gram315_run0 := by decide +kernel

private def box27686_12_gram315_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram315_run0.bind (run row27686Orientation.signs 11 0x73b5b79575b3b7a3b5739573ba32b7325371327095b8))).map Grid.toRows)
private def box27686_12_gram315_run32 : Option (Grid 12) := box27686_12_gram315_run32Rows.map Grid.ofRows
private theorem box27686_12_gram315_run32_eq : (box27686_12_gram315_run0.bind (run row27686Orientation.signs 11 0x73b5b79575b3b7a3b5739573ba32b7325371327095b8)) = box27686_12_gram315_run32 := by decide +kernel

private theorem box27686_12_gram315_run : box27686_12_gram314_left.bind (run row27686Orientation.signs 43 0x73b5b79575b3b7a3b5739573ba32b7325371327095b8b398b375b265b79475a3b78397839873b5738573a2735273857153718741703132709740b398b79487a375a38493b783987375a1a37143718741734197317031) = box27686_12_gram315_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x73b5b79575b3b7a3b5739573ba32b7325371327095b8b398b375b265b79475a3b78397839873b5738573a2735273857153718741703132709740b398b79487a375a38493b783987375a1a37143718741734197317031 box27686_12_gram315_run0_eq (box27686_12_gram315_run32_eq)

def box27686_12_gram315 : Tree 12 := .close 43 0x73b5b79575b3b7a3b5739573ba32b7325371327095b8b398b375b265b79475a3b78397839873b5738573a2735273857153718741703132709740b398b79487a375a38493b783987375a1a37143718741734197317031
private theorem box27686_12_gram315_checked : box27686_12_gram315.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram314_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram315_run (by decide +kernel)

private def box27686_12_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram314_right.bind (run row27686Orientation.signs 32 0x85b995b89873b57395738573b7928571537192a09270a9409740b398b265b79487a38793a9839873b573a2735273a073904375a1a37153714371734197317031))).map Grid.toRows)
private def box27686_12_gram316_run0 : Option (Grid 12) := box27686_12_gram316_run0Rows.map Grid.ofRows
private theorem box27686_12_gram316_run0_eq : (box27686_12_gram314_right.bind (run row27686Orientation.signs 32 0x85b995b89873b57395738573b7928571537192a09270a9409740b398b265b79487a38793a9839873b573a2735273a073904375a1a37153714371734197317031)) = box27686_12_gram316_run0 := by decide +kernel

private theorem box27686_12_gram316_run : box27686_12_gram314_right.bind (run row27686Orientation.signs 32 0x85b995b89873b57395738573b7928571537192a09270a9409740b398b265b79487a38793a9839873b573a2735273a073904375a1a37153714371734197317031) = box27686_12_gram316_run0 :=
  box27686_12_gram316_run0_eq

def box27686_12_gram316 : Tree 12 := .close 32 0x85b995b89873b57395738573b7928571537192a09270a9409740b398b265b79487a38793a9839873b573a2735273a073904375a1a37153714371734197317031
private theorem box27686_12_gram316_checked : box27686_12_gram316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram314_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram316_run (by decide +kernel)

def box27686_12_gram314 : Tree 12 := .split 9 0x9140b794b783b3988493987387a3a371a041 1 7 (-101493843031803) box27686_12_gram315 box27686_12_gram316
private theorem box27686_12_gram314_checked : box27686_12_gram314.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram310_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram314_run box27686_12_gram314_left_eq box27686_12_gram314_right_eq box27686_12_gram315_checked box27686_12_gram316_checked

def box27686_12_gram310 : Tree 12 := .split 17 0x984080a387938493809198718471a041843140313270974087a3a371437197317031 1 10 (148025120143701) box27686_12_gram311 box27686_12_gram314
private theorem box27686_12_gram310_checked : box27686_12_gram310.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram309_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram310_run box27686_12_gram310_left_eq box27686_12_gram310_right_eq box27686_12_gram311_checked box27686_12_gram314_checked

private def box27686_12_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram309_right.bind (run row27686Orientation.signs 7 0x879398713270974087a3a3717031))).map Grid.toRows)
private def box27686_12_gram317_run0 : Option (Grid 12) := box27686_12_gram317_run0Rows.map Grid.ofRows
private theorem box27686_12_gram317_run0_eq : (box27686_12_gram309_right.bind (run row27686Orientation.signs 7 0x879398713270974087a3a3717031)) = box27686_12_gram317_run0 := by decide +kernel

private theorem box27686_12_gram317_run : box27686_12_gram309_right.bind (run row27686Orientation.signs 7 0x879398713270974087a3a3717031) = box27686_12_gram317_run0 :=
  box27686_12_gram317_run0_eq

private def box27686_12_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram317_run0 0 0 1 10 (148025120143701) false).map Grid.toRows)
private def box27686_12_gram317_left : Option (Grid 12) := box27686_12_gram317_leftRows.map Grid.ofRows
private theorem box27686_12_gram317_left_eq : splitChild? row27686Orientation.signs box27686_12_gram317_run0 0 0 1 10 (148025120143701) false = box27686_12_gram317_left := by decide +kernel

private def box27686_12_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram317_run0 0 0 1 10 (148025120143701) true).map Grid.toRows)
private def box27686_12_gram317_right : Option (Grid 12) := box27686_12_gram317_rightRows.map Grid.ofRows
private theorem box27686_12_gram317_right_eq : splitChild? row27686Orientation.signs box27686_12_gram317_run0 0 0 1 10 (148025120143701) true = box27686_12_gram317_right := by decide +kernel

private def box27686_12_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram317_left.bind (run row27686Orientation.signs 10 0x80418493984080a384938471a04184a775a1a471))).map Grid.toRows)
private def box27686_12_gram318_run0 : Option (Grid 12) := box27686_12_gram318_run0Rows.map Grid.ofRows
private theorem box27686_12_gram318_run0_eq : (box27686_12_gram317_left.bind (run row27686Orientation.signs 10 0x80418493984080a384938471a04184a775a1a471)) = box27686_12_gram318_run0 := by decide +kernel

private theorem box27686_12_gram318_run : box27686_12_gram317_left.bind (run row27686Orientation.signs 10 0x80418493984080a384938471a04184a775a1a471) = box27686_12_gram318_run0 :=
  box27686_12_gram318_run0_eq

private def box27686_12_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram318_run0 0 0 1 7 (-101493843031803) false).map Grid.toRows)
private def box27686_12_gram318_left : Option (Grid 12) := box27686_12_gram318_leftRows.map Grid.ofRows
private theorem box27686_12_gram318_left_eq : splitChild? row27686Orientation.signs box27686_12_gram318_run0 0 0 1 7 (-101493843031803) false = box27686_12_gram318_left := by decide +kernel

private def box27686_12_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram318_run0 0 0 1 7 (-101493843031803) true).map Grid.toRows)
private def box27686_12_gram318_right : Option (Grid 12) := box27686_12_gram318_rightRows.map Grid.ofRows
private theorem box27686_12_gram318_right_eq : splitChild? row27686Orientation.signs box27686_12_gram318_run0 0 0 1 7 (-101493843031803) true = box27686_12_gram318_right := by decide +kernel

private def box27686_12_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram318_left.bind (run row27686Orientation.signs 25 0x52b6b2a3b573b3a9b398b79497a3a983b7839873a273527353718741a3413270a9409840974087a3a07375a1a471a3717031))).map Grid.toRows)
private def box27686_12_gram319_run0 : Option (Grid 12) := box27686_12_gram319_run0Rows.map Grid.ofRows
private theorem box27686_12_gram319_run0_eq : (box27686_12_gram318_left.bind (run row27686Orientation.signs 25 0x52b6b2a3b573b3a9b398b79497a3a983b7839873a273527353718741a3413270a9409840974087a3a07375a1a471a3717031)) = box27686_12_gram319_run0 := by decide +kernel

private theorem box27686_12_gram319_run : box27686_12_gram318_left.bind (run row27686Orientation.signs 25 0x52b6b2a3b573b3a9b398b79497a3a983b7839873a273527353718741a3413270a9409840974087a3a07375a1a471a3717031) = box27686_12_gram319_run0 :=
  box27686_12_gram319_run0_eq

def box27686_12_gram319 : Tree 12 := .close 25 0x52b6b2a3b573b3a9b398b79497a3a983b7839873a273527353718741a3413270a9409840974087a3a07375a1a471a3717031
private theorem box27686_12_gram319_checked : box27686_12_gram319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram318_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram319_run (by decide +kernel)

private def box27686_12_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram318_right.bind (run row27686Orientation.signs 32 0x52b6b573b3a2b792b56292a0a9b8b7a8b2a8b265b573b792ba90b7a8b375b265b573b792b062ba32973192a0a9409140b26590a3b083b5738273b7926052a051503192a0b398b265b79487939873b5735273537150419731a94097409140b398b79497a387a375a392a390a380a3a983b7839873a273927354715371a0518741a341a0415041503140313270a940974087a38493a07375a154a1a4718471a3715371437170319840))).map Grid.toRows)
private def box27686_12_gram320_run0 : Option (Grid 12) := box27686_12_gram320_run0Rows.map Grid.ofRows
private theorem box27686_12_gram320_run0_eq : (box27686_12_gram318_right.bind (run row27686Orientation.signs 32 0x52b6b573b3a2b792b56292a0a9b8b7a8b2a8b265b573b792ba90b7a8b375b265b573b792b062ba32973192a0a9409140b26590a3b083b5738273b7926052a051503192a0b398b265b79487939873b5735273537150419731a94097409140b398b79497a387a375a392a390a380a3a983b7839873a273927354715371a0518741a341a0415041503140313270a940974087a38493a07375a154a1a4718471a3715371437170319840)) = box27686_12_gram320_run0 := by decide +kernel

private def box27686_12_gram320_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram320_run0.bind (run row27686Orientation.signs 32 0x52b6b573b3a2b792b56292a0a9b8b7a8b2a8b265b573b792ba90b7a8b375b265b573b792b062ba32973192a0a9409140b26590a3b083b5738273b7926052a051503192a0b398b265b79487939873b5735273537150419731a94097409140b398b79497a387a375a3))).map Grid.toRows)
private def box27686_12_gram320_run32 : Option (Grid 12) := box27686_12_gram320_run32Rows.map Grid.ofRows
private theorem box27686_12_gram320_run32_eq : (box27686_12_gram320_run0.bind (run row27686Orientation.signs 32 0x52b6b573b3a2b792b56292a0a9b8b7a8b2a8b265b573b792ba90b7a8b375b265b573b792b062ba32973192a0a9409140b26590a3b083b5738273b7926052a051503192a0b398b265b79487939873b5735273537150419731a94097409140b398b79497a387a375a3)) = box27686_12_gram320_run32 := by decide +kernel

private def box27686_12_gram320_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram320_run32.bind (run row27686Orientation.signs 20 0x52b6b573b3a2b792b56292a0a9b8b7a8b2a8b265b573b792ba90b7a8b375b265b573b792b062ba32))).map Grid.toRows)
private def box27686_12_gram320_run64 : Option (Grid 12) := box27686_12_gram320_run64Rows.map Grid.ofRows
private theorem box27686_12_gram320_run64_eq : (box27686_12_gram320_run32.bind (run row27686Orientation.signs 20 0x52b6b573b3a2b792b56292a0a9b8b7a8b2a8b265b573b792ba90b7a8b375b265b573b792b062ba32)) = box27686_12_gram320_run64 := by decide +kernel

private theorem box27686_12_gram320_run : box27686_12_gram318_right.bind (run row27686Orientation.signs 84 0x52b6b573b3a2b792b56292a0a9b8b7a8b2a8b265b573b792ba90b7a8b375b265b573b792b062ba32973192a0a9409140b26590a3b083b5738273b7926052a051503192a0b398b265b79487939873b5735273537150419731a94097409140b398b79497a387a375a392a390a380a3a983b7839873a273927354715371a0518741a341a0415041503140313270a940974087a38493a07375a154a1a4718471a3715371437170319840) = box27686_12_gram320_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0x52b6b573b3a2b792b56292a0a9b8b7a8b2a8b265b573b792ba90b7a8b375b265b573b792b062ba32973192a0a9409140b26590a3b083b5738273b7926052a051503192a0b398b265b79487939873b5735273537150419731a94097409140b398b79497a387a375a392a390a380a3a983b7839873a273927354715371a0518741a341a0415041503140313270a940974087a38493a07375a154a1a4718471a3715371437170319840 box27686_12_gram320_run0_eq (run_from_eq row27686Orientation.signs 32 20 0x52b6b573b3a2b792b56292a0a9b8b7a8b2a8b265b573b792ba90b7a8b375b265b573b792b062ba32973192a0a9409140b26590a3b083b5738273b7926052a051503192a0b398b265b79487939873b5735273537150419731a94097409140b398b79497a387a375a3 box27686_12_gram320_run32_eq (box27686_12_gram320_run64_eq))

def box27686_12_gram320 : Tree 12 := .close 84 0x52b6b573b3a2b792b56292a0a9b8b7a8b2a8b265b573b792ba90b7a8b375b265b573b792b062ba32973192a0a9409140b26590a3b083b5738273b7926052a051503192a0b398b265b79487939873b5735273537150419731a94097409140b398b79497a387a375a392a390a380a3a983b7839873a273927354715371a0518741a341a0415041503140313270a940974087a38493a07375a154a1a4718471a3715371437170319840
private theorem box27686_12_gram320_checked : box27686_12_gram320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram318_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram320_run (by decide +kernel)

def box27686_12_gram318 : Tree 12 := .split 10 0x80418493984080a384938471a04184a775a1a471 1 7 (-101493843031803) box27686_12_gram319 box27686_12_gram320
private theorem box27686_12_gram318_checked : box27686_12_gram318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram317_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram318_run box27686_12_gram318_left_eq box27686_12_gram318_right_eq box27686_12_gram319_checked box27686_12_gram320_checked

private def box27686_12_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram317_right.bind (run row27686Orientation.signs 10 0x984080a384938471a341a04184a787a175a1a471))).map Grid.toRows)
private def box27686_12_gram321_run0 : Option (Grid 12) := box27686_12_gram321_run0Rows.map Grid.ofRows
private theorem box27686_12_gram321_run0_eq : (box27686_12_gram317_right.bind (run row27686Orientation.signs 10 0x984080a384938471a341a04184a787a175a1a471)) = box27686_12_gram321_run0 := by decide +kernel

private theorem box27686_12_gram321_run : box27686_12_gram317_right.bind (run row27686Orientation.signs 10 0x984080a384938471a341a04184a787a175a1a471) = box27686_12_gram321_run0 :=
  box27686_12_gram321_run0_eq

private def box27686_12_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram321_run0 0 0 1 7 (-101493843031803) false).map Grid.toRows)
private def box27686_12_gram321_left : Option (Grid 12) := box27686_12_gram321_leftRows.map Grid.ofRows
private theorem box27686_12_gram321_left_eq : splitChild? row27686Orientation.signs box27686_12_gram321_run0 0 0 1 7 (-101493843031803) false = box27686_12_gram321_left := by decide +kernel

private def box27686_12_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram321_run0 0 0 1 7 (-101493843031803) true).map Grid.toRows)
private def box27686_12_gram321_right : Option (Grid 12) := box27686_12_gram321_rightRows.map Grid.ofRows
private theorem box27686_12_gram321_right_eq : splitChild? row27686Orientation.signs box27686_12_gram321_run0 0 0 1 7 (-101493843031803) true = box27686_12_gram321_right := by decide +kernel

private def box27686_12_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram321_left.bind (run row27686Orientation.signs 32 0x735252b6b2a3b573ba32b732b781b7a8b398b198b375b265b2a3b193ba83b7839873b573527391739740b398b7948793b78397839873a273874140313270974087a375a3849375a1a371537143717031))).map Grid.toRows)
private def box27686_12_gram322_run0 : Option (Grid 12) := box27686_12_gram322_run0Rows.map Grid.ofRows
private theorem box27686_12_gram322_run0_eq : (box27686_12_gram321_left.bind (run row27686Orientation.signs 32 0x735252b6b2a3b573ba32b732b781b7a8b398b198b375b265b2a3b193ba83b7839873b573527391739740b398b7948793b78397839873a273874140313270974087a375a3849375a1a371537143717031)) = box27686_12_gram322_run0 := by decide +kernel

private def box27686_12_gram322_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram322_run0.bind (run row27686Orientation.signs 8 0x735252b6b2a3b573ba32b732b781b7a8))).map Grid.toRows)
private def box27686_12_gram322_run32 : Option (Grid 12) := box27686_12_gram322_run32Rows.map Grid.ofRows
private theorem box27686_12_gram322_run32_eq : (box27686_12_gram322_run0.bind (run row27686Orientation.signs 8 0x735252b6b2a3b573ba32b732b781b7a8)) = box27686_12_gram322_run32 := by decide +kernel

private theorem box27686_12_gram322_run : box27686_12_gram321_left.bind (run row27686Orientation.signs 40 0x735252b6b2a3b573ba32b732b781b7a8b398b198b375b265b2a3b193ba83b7839873b573527391739740b398b7948793b78397839873a273874140313270974087a375a3849375a1a371537143717031) = box27686_12_gram322_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x735252b6b2a3b573ba32b732b781b7a8b398b198b375b265b2a3b193ba83b7839873b573527391739740b398b7948793b78397839873a273874140313270974087a375a3849375a1a371537143717031 box27686_12_gram322_run0_eq (box27686_12_gram322_run32_eq)

def box27686_12_gram322 : Tree 12 := .close 40 0x735252b6b2a3b573ba32b732b781b7a8b398b198b375b265b2a3b193ba83b7839873b573527391739740b398b7948793b78397839873a273874140313270974087a375a3849375a1a371537143717031
private theorem box27686_12_gram322_checked : box27686_12_gram322.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram321_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram322_run (by decide +kernel)

private def box27686_12_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram321_right.bind (run row27686Orientation.signs 32 0x97545493756397536352763232a063b996b895b6b375b794b573a2735273b7929731862192a032a0a94091409610b39861a5b265b79492a390839873b573a27382735273917381732173a65363526052547153718041973132a0a940974091406320b398a675b79475a380a387938493b7839783928390839873a273527360525371a0518741a04180415041503140313270974087a380a38493527375a154a1a4718471a371537143717031))).map Grid.toRows)
private def box27686_12_gram323_run0 : Option (Grid 12) := box27686_12_gram323_run0Rows.map Grid.ofRows
private theorem box27686_12_gram323_run0_eq : (box27686_12_gram321_right.bind (run row27686Orientation.signs 32 0x97545493756397536352763232a063b996b895b6b375b794b573a2735273b7929731862192a032a0a94091409610b39861a5b265b79492a390839873b573a27382735273917381732173a65363526052547153718041973132a0a940974091406320b398a675b79475a380a387938493b7839783928390839873a273527360525371a0518741a04180415041503140313270974087a380a38493527375a154a1a4718471a371537143717031)) = box27686_12_gram323_run0 := by decide +kernel

private def box27686_12_gram323_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram323_run0.bind (run row27686Orientation.signs 32 0x97545493756397536352763232a063b996b895b6b375b794b573a2735273b7929731862192a032a0a94091409610b39861a5b265b79492a390839873b573a27382735273917381732173a65363526052547153718041973132a0a940974091406320b398a675b79475a380a3))).map Grid.toRows)
private def box27686_12_gram323_run32 : Option (Grid 12) := box27686_12_gram323_run32Rows.map Grid.ofRows
private theorem box27686_12_gram323_run32_eq : (box27686_12_gram323_run0.bind (run row27686Orientation.signs 32 0x97545493756397536352763232a063b996b895b6b375b794b573a2735273b7929731862192a032a0a94091409610b39861a5b265b79492a390839873b573a27382735273917381732173a65363526052547153718041973132a0a940974091406320b398a675b79475a380a3)) = box27686_12_gram323_run32 := by decide +kernel

private def box27686_12_gram323_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram323_run32.bind (run row27686Orientation.signs 22 0x97545493756397536352763232a063b996b895b6b375b794b573a2735273b7929731862192a032a0a9409140))).map Grid.toRows)
private def box27686_12_gram323_run64 : Option (Grid 12) := box27686_12_gram323_run64Rows.map Grid.ofRows
private theorem box27686_12_gram323_run64_eq : (box27686_12_gram323_run32.bind (run row27686Orientation.signs 22 0x97545493756397536352763232a063b996b895b6b375b794b573a2735273b7929731862192a032a0a9409140)) = box27686_12_gram323_run64 := by decide +kernel

private theorem box27686_12_gram323_run : box27686_12_gram321_right.bind (run row27686Orientation.signs 86 0x97545493756397536352763232a063b996b895b6b375b794b573a2735273b7929731862192a032a0a94091409610b39861a5b265b79492a390839873b573a27382735273917381732173a65363526052547153718041973132a0a940974091406320b398a675b79475a380a387938493b7839783928390839873a273527360525371a0518741a04180415041503140313270974087a380a38493527375a154a1a4718471a371537143717031) = box27686_12_gram323_run64 :=
  run_from_eq row27686Orientation.signs 32 54 0x97545493756397536352763232a063b996b895b6b375b794b573a2735273b7929731862192a032a0a94091409610b39861a5b265b79492a390839873b573a27382735273917381732173a65363526052547153718041973132a0a940974091406320b398a675b79475a380a387938493b7839783928390839873a273527360525371a0518741a04180415041503140313270974087a380a38493527375a154a1a4718471a371537143717031 box27686_12_gram323_run0_eq (run_from_eq row27686Orientation.signs 32 22 0x97545493756397536352763232a063b996b895b6b375b794b573a2735273b7929731862192a032a0a94091409610b39861a5b265b79492a390839873b573a27382735273917381732173a65363526052547153718041973132a0a940974091406320b398a675b79475a380a3 box27686_12_gram323_run32_eq (box27686_12_gram323_run64_eq))

def box27686_12_gram323 : Tree 12 := .close 86 0x97545493756397536352763232a063b996b895b6b375b794b573a2735273b7929731862192a032a0a94091409610b39861a5b265b79492a390839873b573a27382735273917381732173a65363526052547153718041973132a0a940974091406320b398a675b79475a380a387938493b7839783928390839873a273527360525371a0518741a04180415041503140313270974087a380a38493527375a154a1a4718471a371537143717031
private theorem box27686_12_gram323_checked : box27686_12_gram323.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram321_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram323_run (by decide +kernel)

def box27686_12_gram321 : Tree 12 := .split 10 0x984080a384938471a341a04184a787a175a1a471 1 7 (-101493843031803) box27686_12_gram322 box27686_12_gram323
private theorem box27686_12_gram321_checked : box27686_12_gram321.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram317_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram321_run box27686_12_gram321_left_eq box27686_12_gram321_right_eq box27686_12_gram322_checked box27686_12_gram323_checked

def box27686_12_gram317 : Tree 12 := .split 7 0x879398713270974087a3a3717031 1 10 (148025120143701) box27686_12_gram318 box27686_12_gram321
private theorem box27686_12_gram317_checked : box27686_12_gram317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram309_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram317_run box27686_12_gram317_left_eq box27686_12_gram317_right_eq box27686_12_gram318_checked box27686_12_gram321_checked

def box27686_12_gram309 : Tree 12 := .split 1 0x87a1 3 7 (-21694348053361) box27686_12_gram310 box27686_12_gram317
private theorem box27686_12_gram309_checked : box27686_12_gram309.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram301_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram309_run box27686_12_gram309_left_eq box27686_12_gram309_right_eq box27686_12_gram310_checked box27686_12_gram317_checked

def box27686_12_gram301 : Tree 12 := .split 9 0x9741914095314031a9749143a47143719741 1 10 (136392300865726) box27686_12_gram302 box27686_12_gram309
theorem box27686_12_gram301_checked : box27686_12_gram301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram300_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram301_run box27686_12_gram301_left_eq box27686_12_gram301_right_eq box27686_12_gram302_checked box27686_12_gram309_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
