module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_13_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram296_left.bind (run row27686Orientation.signs 7 0x974191409541a931403191434371))).map Grid.toRows)
private def box27686_13_gram297_run0 : Option (Grid 12) := box27686_13_gram297_run0Rows.map Grid.ofRows
private theorem box27686_13_gram297_run0_eq : (box27686_13_gram296_left.bind (run row27686Orientation.signs 7 0x974191409541a931403191434371)) = box27686_13_gram297_run0 := by decide +kernel

private theorem box27686_13_gram297_run : box27686_13_gram296_left.bind (run row27686Orientation.signs 7 0x974191409541a931403191434371) = box27686_13_gram297_run0 :=
  box27686_13_gram297_run0_eq

private def box27686_13_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram297_run0 0 0 1 10 (136710626180799) false).map Grid.toRows)
private def box27686_13_gram297_left : Option (Grid 12) := box27686_13_gram297_leftRows.map Grid.ofRows
private theorem box27686_13_gram297_left_eq : splitChild? row27686Orientation.signs box27686_13_gram297_run0 0 0 1 10 (136710626180799) false = box27686_13_gram297_left := by decide +kernel

private def box27686_13_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram297_run0 0 0 1 10 (136710626180799) true).map Grid.toRows)
private def box27686_13_gram297_right : Option (Grid 12) := box27686_13_gram297_rightRows.map Grid.ofRows
private theorem box27686_13_gram297_right_eq : splitChild? row27686Orientation.signs box27686_13_gram297_run0 0 0 1 10 (136710626180799) true = box27686_13_gram297_right := by decide +kernel

private theorem box27686_13_gram298_run : box27686_13_gram297_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram297_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram297_left

private def box27686_13_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram297_left 0 0 3 7 (-21243586937877) false).map Grid.toRows)
private def box27686_13_gram298_left : Option (Grid 12) := box27686_13_gram298_leftRows.map Grid.ofRows
private theorem box27686_13_gram298_left_eq : splitChild? row27686Orientation.signs box27686_13_gram297_left 0 0 3 7 (-21243586937877) false = box27686_13_gram298_left := by decide +kernel

private def box27686_13_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram297_left 0 0 3 7 (-21243586937877) true).map Grid.toRows)
private def box27686_13_gram298_right : Option (Grid 12) := box27686_13_gram298_rightRows.map Grid.ofRows
private theorem box27686_13_gram298_right_eq : splitChild? row27686Orientation.signs box27686_13_gram297_left 0 0 3 7 (-21243586937877) true = box27686_13_gram298_right := by decide +kernel

private def box27686_13_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram298_left.bind (run row27686Orientation.signs 7 0x91739740403187a3a37143717031))).map Grid.toRows)
private def box27686_13_gram299_run0 : Option (Grid 12) := box27686_13_gram299_run0Rows.map Grid.ofRows
private theorem box27686_13_gram299_run0_eq : (box27686_13_gram298_left.bind (run row27686Orientation.signs 7 0x91739740403187a3a37143717031)) = box27686_13_gram299_run0 := by decide +kernel

private theorem box27686_13_gram299_run : box27686_13_gram298_left.bind (run row27686Orientation.signs 7 0x91739740403187a3a37143717031) = box27686_13_gram299_run0 :=
  box27686_13_gram299_run0_eq

private def box27686_13_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram299_run0 0 0 1 7 (-101878972027680) false).map Grid.toRows)
private def box27686_13_gram299_left : Option (Grid 12) := box27686_13_gram299_leftRows.map Grid.ofRows
private theorem box27686_13_gram299_left_eq : splitChild? row27686Orientation.signs box27686_13_gram299_run0 0 0 1 7 (-101878972027680) false = box27686_13_gram299_left := by decide +kernel

private def box27686_13_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram299_run0 0 0 1 7 (-101878972027680) true).map Grid.toRows)
private def box27686_13_gram299_right : Option (Grid 12) := box27686_13_gram299_rightRows.map Grid.ofRows
private theorem box27686_13_gram299_right_eq : splitChild? row27686Orientation.signs box27686_13_gram299_run0 0 0 1 7 (-101878972027680) true = box27686_13_gram299_right := by decide +kernel

private def box27686_13_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram299_left.bind (run row27686Orientation.signs 6 0x73a8879398719740a3717031))).map Grid.toRows)
private def box27686_13_gram300_run0 : Option (Grid 12) := box27686_13_gram300_run0Rows.map Grid.ofRows
private theorem box27686_13_gram300_run0_eq : (box27686_13_gram299_left.bind (run row27686Orientation.signs 6 0x73a8879398719740a3717031)) = box27686_13_gram300_run0 := by decide +kernel

private theorem box27686_13_gram300_run : box27686_13_gram299_left.bind (run row27686Orientation.signs 6 0x73a8879398719740a3717031) = box27686_13_gram300_run0 :=
  box27686_13_gram300_run0_eq

def box27686_13_gram300 : Tree 12 := .close 6 0x73a8879398719740a3717031
private theorem box27686_13_gram300_checked : box27686_13_gram300.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram299_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram300_run (by decide +kernel)

private def box27686_13_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram299_right.bind (run row27686Orientation.signs 32 0x98b1b1a5b5738173ba32b732b781b398b198b265b7948793b1939873b573a273527391739731327097409140b398b794b78398739043537170314031974087a375a3879375a19871a3714371734197317031))).map Grid.toRows)
private def box27686_13_gram301_run0 : Option (Grid 12) := box27686_13_gram301_run0Rows.map Grid.ofRows
private theorem box27686_13_gram301_run0_eq : (box27686_13_gram299_right.bind (run row27686Orientation.signs 32 0x98b1b1a5b5738173ba32b732b781b398b198b265b7948793b1939873b573a273527391739731327097409140b398b794b78398739043537170314031974087a375a3879375a19871a3714371734197317031)) = box27686_13_gram301_run0 := by decide +kernel

private def box27686_13_gram301_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram301_run0.bind (run row27686Orientation.signs 9 0x98b1b1a5b5738173ba32b732b781b398b198))).map Grid.toRows)
private def box27686_13_gram301_run32 : Option (Grid 12) := box27686_13_gram301_run32Rows.map Grid.ofRows
private theorem box27686_13_gram301_run32_eq : (box27686_13_gram301_run0.bind (run row27686Orientation.signs 9 0x98b1b1a5b5738173ba32b732b781b398b198)) = box27686_13_gram301_run32 := by decide +kernel

private theorem box27686_13_gram301_run : box27686_13_gram299_right.bind (run row27686Orientation.signs 41 0x98b1b1a5b5738173ba32b732b781b398b198b265b7948793b1939873b573a273527391739731327097409140b398b794b78398739043537170314031974087a375a3879375a19871a3714371734197317031) = box27686_13_gram301_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x98b1b1a5b5738173ba32b732b781b398b198b265b7948793b1939873b573a273527391739731327097409140b398b794b78398739043537170314031974087a375a3879375a19871a3714371734197317031 box27686_13_gram301_run0_eq (box27686_13_gram301_run32_eq)

def box27686_13_gram301 : Tree 12 := .close 41 0x98b1b1a5b5738173ba32b732b781b398b198b265b7948793b1939873b573a273527391739731327097409140b398b794b78398739043537170314031974087a375a3879375a19871a3714371734197317031
private theorem box27686_13_gram301_checked : box27686_13_gram301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram299_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram301_run (by decide +kernel)

def box27686_13_gram299 : Tree 12 := .split 7 0x91739740403187a3a37143717031 1 7 (-101878972027680) box27686_13_gram300 box27686_13_gram301
private theorem box27686_13_gram299_checked : box27686_13_gram299.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram298_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram299_run box27686_13_gram299_left_eq box27686_13_gram299_right_eq box27686_13_gram300_checked box27686_13_gram301_checked

private theorem box27686_13_gram302_run : box27686_13_gram298_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram298_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram298_right

private def box27686_13_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram298_right 0 0 1 7 (-101878972027680) false).map Grid.toRows)
private def box27686_13_gram302_left : Option (Grid 12) := box27686_13_gram302_leftRows.map Grid.ofRows
private theorem box27686_13_gram302_left_eq : splitChild? row27686Orientation.signs box27686_13_gram298_right 0 0 1 7 (-101878972027680) false = box27686_13_gram302_left := by decide +kernel

private def box27686_13_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram298_right 0 0 1 7 (-101878972027680) true).map Grid.toRows)
private def box27686_13_gram302_right : Option (Grid 12) := box27686_13_gram302_rightRows.map Grid.ofRows
private theorem box27686_13_gram302_right_eq : splitChild? row27686Orientation.signs box27686_13_gram298_right 0 0 1 7 (-101878972027680) true = box27686_13_gram302_right := by decide +kernel

private def box27686_13_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram302_left.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031))).map Grid.toRows)
private def box27686_13_gram303_run0 : Option (Grid 12) := box27686_13_gram303_run0Rows.map Grid.ofRows
private theorem box27686_13_gram303_run0_eq : (box27686_13_gram302_left.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031)) = box27686_13_gram303_run0 := by decide +kernel

private theorem box27686_13_gram303_run : box27686_13_gram302_left.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031) = box27686_13_gram303_run0 :=
  box27686_13_gram303_run0_eq

def box27686_13_gram303 : Tree 12 := .close 7 0x73a887939871974087a3a3717031
private theorem box27686_13_gram303_checked : box27686_13_gram303.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram302_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram303_run (by decide +kernel)

private def box27686_13_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram302_right.bind (run row27686Orientation.signs 32 0xb562b532b281b3a852b6b175b265b793b573b273b352ba32b7a8b3a8b2a852b6b273b352ba32b7a8b1a5b265b573ba32b781b7a8b198b265b57382738173ba81b781b398b1988793b1939873917381739740b398b794879397839873a273527321739871537140313270974087a375a375a1a37143717031))).map Grid.toRows)
private def box27686_13_gram304_run0 : Option (Grid 12) := box27686_13_gram304_run0Rows.map Grid.ofRows
private theorem box27686_13_gram304_run0_eq : (box27686_13_gram302_right.bind (run row27686Orientation.signs 32 0xb562b532b281b3a852b6b175b265b793b573b273b352ba32b7a8b3a8b2a852b6b273b352ba32b7a8b1a5b265b573ba32b781b7a8b198b265b57382738173ba81b781b398b1988793b1939873917381739740b398b794879397839873a273527321739871537140313270974087a375a375a1a37143717031)) = box27686_13_gram304_run0 := by decide +kernel

private def box27686_13_gram304_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram304_run0.bind (run row27686Orientation.signs 28 0xb562b532b281b3a852b6b175b265b793b573b273b352ba32b7a8b3a8b2a852b6b273b352ba32b7a8b1a5b265b573ba32b781b7a8b198b265))).map Grid.toRows)
private def box27686_13_gram304_run32 : Option (Grid 12) := box27686_13_gram304_run32Rows.map Grid.ofRows
private theorem box27686_13_gram304_run32_eq : (box27686_13_gram304_run0.bind (run row27686Orientation.signs 28 0xb562b532b281b3a852b6b175b265b793b573b273b352ba32b7a8b3a8b2a852b6b273b352ba32b7a8b1a5b265b573ba32b781b7a8b198b265)) = box27686_13_gram304_run32 := by decide +kernel

private theorem box27686_13_gram304_run : box27686_13_gram302_right.bind (run row27686Orientation.signs 60 0xb562b532b281b3a852b6b175b265b793b573b273b352ba32b7a8b3a8b2a852b6b273b352ba32b7a8b1a5b265b573ba32b781b7a8b198b265b57382738173ba81b781b398b1988793b1939873917381739740b398b794879397839873a273527321739871537140313270974087a375a375a1a37143717031) = box27686_13_gram304_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0xb562b532b281b3a852b6b175b265b793b573b273b352ba32b7a8b3a8b2a852b6b273b352ba32b7a8b1a5b265b573ba32b781b7a8b198b265b57382738173ba81b781b398b1988793b1939873917381739740b398b794879397839873a273527321739871537140313270974087a375a375a1a37143717031 box27686_13_gram304_run0_eq (box27686_13_gram304_run32_eq)

def box27686_13_gram304 : Tree 12 := .close 60 0xb562b532b281b3a852b6b175b265b793b573b273b352ba32b7a8b3a8b2a852b6b273b352ba32b7a8b1a5b265b573ba32b781b7a8b198b265b57382738173ba81b781b398b1988793b1939873917381739740b398b794879397839873a273527321739871537140313270974087a375a375a1a37143717031
private theorem box27686_13_gram304_checked : box27686_13_gram304.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram302_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram304_run (by decide +kernel)

def box27686_13_gram302 : Tree 12 := .split 0 0x0 1 7 (-101878972027680) box27686_13_gram303 box27686_13_gram304
private theorem box27686_13_gram302_checked : box27686_13_gram302.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram298_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram302_run box27686_13_gram302_left_eq box27686_13_gram302_right_eq box27686_13_gram303_checked box27686_13_gram304_checked

def box27686_13_gram298 : Tree 12 := .split 0 0x0 3 7 (-21243586937877) box27686_13_gram299 box27686_13_gram302
private theorem box27686_13_gram298_checked : box27686_13_gram298.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram297_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram298_run box27686_13_gram298_left_eq box27686_13_gram298_right_eq box27686_13_gram299_checked box27686_13_gram302_checked

private def box27686_13_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram297_right.bind (run row27686Orientation.signs 2 0x87a1a471))).map Grid.toRows)
private def box27686_13_gram305_run0 : Option (Grid 12) := box27686_13_gram305_run0Rows.map Grid.ofRows
private theorem box27686_13_gram305_run0_eq : (box27686_13_gram297_right.bind (run row27686Orientation.signs 2 0x87a1a471)) = box27686_13_gram305_run0 := by decide +kernel

private theorem box27686_13_gram305_run : box27686_13_gram297_right.bind (run row27686Orientation.signs 2 0x87a1a471) = box27686_13_gram305_run0 :=
  box27686_13_gram305_run0_eq

private def box27686_13_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram305_run0 0 0 3 7 (-21243586937877) false).map Grid.toRows)
private def box27686_13_gram305_left : Option (Grid 12) := box27686_13_gram305_leftRows.map Grid.ofRows
private theorem box27686_13_gram305_left_eq : splitChild? row27686Orientation.signs box27686_13_gram305_run0 0 0 3 7 (-21243586937877) false = box27686_13_gram305_left := by decide +kernel

private def box27686_13_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram305_run0 0 0 3 7 (-21243586937877) true).map Grid.toRows)
private def box27686_13_gram305_right : Option (Grid 12) := box27686_13_gram305_rightRows.map Grid.ofRows
private theorem box27686_13_gram305_right_eq : splitChild? row27686Orientation.signs box27686_13_gram305_run0 0 0 3 7 (-21243586937877) true = box27686_13_gram305_right := by decide +kernel

private def box27686_13_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram305_left.bind (run row27686Orientation.signs 15 0x984080a38493809198718471a04184314031974087a39143a37143717031))).map Grid.toRows)
private def box27686_13_gram306_run0 : Option (Grid 12) := box27686_13_gram306_run0Rows.map Grid.ofRows
private theorem box27686_13_gram306_run0_eq : (box27686_13_gram305_left.bind (run row27686Orientation.signs 15 0x984080a38493809198718471a04184314031974087a39143a37143717031)) = box27686_13_gram306_run0 := by decide +kernel

private theorem box27686_13_gram306_run : box27686_13_gram305_left.bind (run row27686Orientation.signs 15 0x984080a38493809198718471a04184314031974087a39143a37143717031) = box27686_13_gram306_run0 :=
  box27686_13_gram306_run0_eq

private def box27686_13_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram306_run0 0 0 1 10 (148321177565173) false).map Grid.toRows)
private def box27686_13_gram306_left : Option (Grid 12) := box27686_13_gram306_leftRows.map Grid.ofRows
private theorem box27686_13_gram306_left_eq : splitChild? row27686Orientation.signs box27686_13_gram306_run0 0 0 1 10 (148321177565173) false = box27686_13_gram306_left := by decide +kernel

private def box27686_13_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram306_run0 0 0 1 10 (148321177565173) true).map Grid.toRows)
private def box27686_13_gram306_right : Option (Grid 12) := box27686_13_gram306_rightRows.map Grid.ofRows
private theorem box27686_13_gram306_right_eq : splitChild? row27686Orientation.signs box27686_13_gram306_run0 0 0 1 10 (148321177565173) true = box27686_13_gram306_right := by decide +kernel

private def box27686_13_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram306_left.bind (run row27686Orientation.signs 8 0xb39887939873973197409140a041a471))).map Grid.toRows)
private def box27686_13_gram307_run0 : Option (Grid 12) := box27686_13_gram307_run0Rows.map Grid.ofRows
private theorem box27686_13_gram307_run0_eq : (box27686_13_gram306_left.bind (run row27686Orientation.signs 8 0xb39887939873973197409140a041a471)) = box27686_13_gram307_run0 := by decide +kernel

private theorem box27686_13_gram307_run : box27686_13_gram306_left.bind (run row27686Orientation.signs 8 0xb39887939873973197409140a041a471) = box27686_13_gram307_run0 :=
  box27686_13_gram307_run0_eq

private def box27686_13_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram307_run0 0 0 1 7 (-101878972027680) false).map Grid.toRows)
private def box27686_13_gram307_left : Option (Grid 12) := box27686_13_gram307_leftRows.map Grid.ofRows
private theorem box27686_13_gram307_left_eq : splitChild? row27686Orientation.signs box27686_13_gram307_run0 0 0 1 7 (-101878972027680) false = box27686_13_gram307_left := by decide +kernel

private def box27686_13_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram307_run0 0 0 1 7 (-101878972027680) true).map Grid.toRows)
private def box27686_13_gram307_right : Option (Grid 12) := box27686_13_gram307_rightRows.map Grid.ofRows
private theorem box27686_13_gram307_right_eq : splitChild? row27686Orientation.signs box27686_13_gram307_run0 0 0 1 7 (-101878972027680) true = box27686_13_gram307_right := by decide +kernel

private def box27686_13_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram307_left.bind (run row27686Orientation.signs 32 0x32b5b265b2a3b573a2735273ba81b7815371b3a973a8b398b198b79497a38793b193a9839873a3413270a9409740b39887a39873a073914375a1a471a371437173417031))).map Grid.toRows)
private def box27686_13_gram308_run0 : Option (Grid 12) := box27686_13_gram308_run0Rows.map Grid.ofRows
private theorem box27686_13_gram308_run0_eq : (box27686_13_gram307_left.bind (run row27686Orientation.signs 32 0x32b5b265b2a3b573a2735273ba81b7815371b3a973a8b398b198b79497a38793b193a9839873a3413270a9409740b39887a39873a073914375a1a471a371437173417031)) = box27686_13_gram308_run0 := by decide +kernel

private def box27686_13_gram308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram308_run0.bind (run row27686Orientation.signs 2 0x32b5b265))).map Grid.toRows)
private def box27686_13_gram308_run32 : Option (Grid 12) := box27686_13_gram308_run32Rows.map Grid.ofRows
private theorem box27686_13_gram308_run32_eq : (box27686_13_gram308_run0.bind (run row27686Orientation.signs 2 0x32b5b265)) = box27686_13_gram308_run32 := by decide +kernel

private theorem box27686_13_gram308_run : box27686_13_gram307_left.bind (run row27686Orientation.signs 34 0x32b5b265b2a3b573a2735273ba81b7815371b3a973a8b398b198b79497a38793b193a9839873a3413270a9409740b39887a39873a073914375a1a471a371437173417031) = box27686_13_gram308_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x32b5b265b2a3b573a2735273ba81b7815371b3a973a8b398b198b79497a38793b193a9839873a3413270a9409740b39887a39873a073914375a1a471a371437173417031 box27686_13_gram308_run0_eq (box27686_13_gram308_run32_eq)

def box27686_13_gram308 : Tree 12 := .close 34 0x32b5b265b2a3b573a2735273ba81b7815371b3a973a8b398b198b79497a38793b193a9839873a3413270a9409740b39887a39873a073914375a1a471a371437173417031
private theorem box27686_13_gram308_checked : box27686_13_gram308.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram307_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram308_run (by decide +kernel)

private def box27686_13_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram307_right.bind (run row27686Orientation.signs 32 0x7532758185b995b852b6b2a39873b57395738573a2738173b792ba328571537192a03270a9409740b398b265b79487a375a392a38793a9839873b573a27392735273a341a0419731703140313270a94097409140b398b79487a3b78398739043a07275a1a471a37153714371734197317031))).map Grid.toRows)
private def box27686_13_gram309_run0 : Option (Grid 12) := box27686_13_gram309_run0Rows.map Grid.ofRows
private theorem box27686_13_gram309_run0_eq : (box27686_13_gram307_right.bind (run row27686Orientation.signs 32 0x7532758185b995b852b6b2a39873b57395738573a2738173b792ba328571537192a03270a9409740b398b265b79487a375a392a38793a9839873b573a27392735273a341a0419731703140313270a94097409140b398b79487a3b78398739043a07275a1a471a37153714371734197317031)) = box27686_13_gram309_run0 := by decide +kernel

private def box27686_13_gram309_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram309_run0.bind (run row27686Orientation.signs 25 0x7532758185b995b852b6b2a39873b57395738573a2738173b792ba328571537192a03270a9409740b398b265b79487a375a3))).map Grid.toRows)
private def box27686_13_gram309_run32 : Option (Grid 12) := box27686_13_gram309_run32Rows.map Grid.ofRows
private theorem box27686_13_gram309_run32_eq : (box27686_13_gram309_run0.bind (run row27686Orientation.signs 25 0x7532758185b995b852b6b2a39873b57395738573a2738173b792ba328571537192a03270a9409740b398b265b79487a375a3)) = box27686_13_gram309_run32 := by decide +kernel

private theorem box27686_13_gram309_run : box27686_13_gram307_right.bind (run row27686Orientation.signs 57 0x7532758185b995b852b6b2a39873b57395738573a2738173b792ba328571537192a03270a9409740b398b265b79487a375a392a38793a9839873b573a27392735273a341a0419731703140313270a94097409140b398b79487a3b78398739043a07275a1a471a37153714371734197317031) = box27686_13_gram309_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x7532758185b995b852b6b2a39873b57395738573a2738173b792ba328571537192a03270a9409740b398b265b79487a375a392a38793a9839873b573a27392735273a341a0419731703140313270a94097409140b398b79487a3b78398739043a07275a1a471a37153714371734197317031 box27686_13_gram309_run0_eq (box27686_13_gram309_run32_eq)

def box27686_13_gram309 : Tree 12 := .close 57 0x7532758185b995b852b6b2a39873b57395738573a2738173b792ba328571537192a03270a9409740b398b265b79487a375a392a38793a9839873b573a27392735273a341a0419731703140313270a94097409140b398b79487a3b78398739043a07275a1a471a37153714371734197317031
private theorem box27686_13_gram309_checked : box27686_13_gram309.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram307_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram309_run (by decide +kernel)

def box27686_13_gram307 : Tree 12 := .split 8 0xb39887939873973197409140a041a471 1 7 (-101878972027680) box27686_13_gram308 box27686_13_gram309
private theorem box27686_13_gram307_checked : box27686_13_gram307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram306_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram307_run box27686_13_gram307_left_eq box27686_13_gram307_right_eq box27686_13_gram308_checked box27686_13_gram309_checked

private theorem box27686_13_gram310_run : box27686_13_gram306_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram306_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram306_right

private def box27686_13_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram306_right 0 0 1 7 (-101878972027680) false).map Grid.toRows)
private def box27686_13_gram310_left : Option (Grid 12) := box27686_13_gram310_leftRows.map Grid.ofRows
private theorem box27686_13_gram310_left_eq : splitChild? row27686Orientation.signs box27686_13_gram306_right 0 0 1 7 (-101878972027680) false = box27686_13_gram310_left := by decide +kernel

private def box27686_13_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram306_right 0 0 1 7 (-101878972027680) true).map Grid.toRows)
private def box27686_13_gram310_right : Option (Grid 12) := box27686_13_gram310_rightRows.map Grid.ofRows
private theorem box27686_13_gram310_right_eq : splitChild? row27686Orientation.signs box27686_13_gram306_right 0 0 1 7 (-101878972027680) true = box27686_13_gram310_right := by decide +kernel

private def box27686_13_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram310_left.bind (run row27686Orientation.signs 20 0x52b6b2a3b573a27352733270b398b794b783978398737031974087a375a3a3715371874173417031))).map Grid.toRows)
private def box27686_13_gram311_run0 : Option (Grid 12) := box27686_13_gram311_run0Rows.map Grid.ofRows
private theorem box27686_13_gram311_run0_eq : (box27686_13_gram310_left.bind (run row27686Orientation.signs 20 0x52b6b2a3b573a27352733270b398b794b783978398737031974087a375a3a3715371874173417031)) = box27686_13_gram311_run0 := by decide +kernel

private theorem box27686_13_gram311_run : box27686_13_gram310_left.bind (run row27686Orientation.signs 20 0x52b6b2a3b573a27352733270b398b794b783978398737031974087a375a3a3715371874173417031) = box27686_13_gram311_run0 :=
  box27686_13_gram311_run0_eq

def box27686_13_gram311 : Tree 12 := .close 20 0x52b6b2a3b573a27352733270b398b794b783978398737031974087a375a3a3715371874173417031
private theorem box27686_13_gram311_checked : box27686_13_gram311.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram310_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram311_run (by decide +kernel)

private def box27686_13_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram310_right.bind (run row27686Orientation.signs 24 0x52b6b2a3b573a2735273b78132a0b398b7948793b1939873a2739173a0733270974087a375a1a3715371734197317031))).map Grid.toRows)
private def box27686_13_gram312_run0 : Option (Grid 12) := box27686_13_gram312_run0Rows.map Grid.ofRows
private theorem box27686_13_gram312_run0_eq : (box27686_13_gram310_right.bind (run row27686Orientation.signs 24 0x52b6b2a3b573a2735273b78132a0b398b7948793b1939873a2739173a0733270974087a375a1a3715371734197317031)) = box27686_13_gram312_run0 := by decide +kernel

private theorem box27686_13_gram312_run : box27686_13_gram310_right.bind (run row27686Orientation.signs 24 0x52b6b2a3b573a2735273b78132a0b398b7948793b1939873a2739173a0733270974087a375a1a3715371734197317031) = box27686_13_gram312_run0 :=
  box27686_13_gram312_run0_eq

def box27686_13_gram312 : Tree 12 := .close 24 0x52b6b2a3b573a2735273b78132a0b398b7948793b1939873a2739173a0733270974087a375a1a3715371734197317031
private theorem box27686_13_gram312_checked : box27686_13_gram312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram310_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram312_run (by decide +kernel)

def box27686_13_gram310 : Tree 12 := .split 0 0x0 1 7 (-101878972027680) box27686_13_gram311 box27686_13_gram312
private theorem box27686_13_gram310_checked : box27686_13_gram310.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram306_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram310_run box27686_13_gram310_left_eq box27686_13_gram310_right_eq box27686_13_gram311_checked box27686_13_gram312_checked

def box27686_13_gram306 : Tree 12 := .split 15 0x984080a38493809198718471a04184314031974087a39143a37143717031 1 10 (148321177565173) box27686_13_gram307 box27686_13_gram310
private theorem box27686_13_gram306_checked : box27686_13_gram306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram305_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram306_run box27686_13_gram306_left_eq box27686_13_gram306_right_eq box27686_13_gram307_checked box27686_13_gram310_checked

private def box27686_13_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram305_right.bind (run row27686Orientation.signs 7 0x917398713270974087a3a3717031))).map Grid.toRows)
private def box27686_13_gram313_run0 : Option (Grid 12) := box27686_13_gram313_run0Rows.map Grid.ofRows
private theorem box27686_13_gram313_run0_eq : (box27686_13_gram305_right.bind (run row27686Orientation.signs 7 0x917398713270974087a3a3717031)) = box27686_13_gram313_run0 := by decide +kernel

private theorem box27686_13_gram313_run : box27686_13_gram305_right.bind (run row27686Orientation.signs 7 0x917398713270974087a3a3717031) = box27686_13_gram313_run0 :=
  box27686_13_gram313_run0_eq

private def box27686_13_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram313_run0 0 0 1 10 (148321177565173) false).map Grid.toRows)
private def box27686_13_gram313_left : Option (Grid 12) := box27686_13_gram313_leftRows.map Grid.ofRows
private theorem box27686_13_gram313_left_eq : splitChild? row27686Orientation.signs box27686_13_gram313_run0 0 0 1 10 (148321177565173) false = box27686_13_gram313_left := by decide +kernel

private def box27686_13_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram313_run0 0 0 1 10 (148321177565173) true).map Grid.toRows)
private def box27686_13_gram313_right : Option (Grid 12) := box27686_13_gram313_rightRows.map Grid.ofRows
private theorem box27686_13_gram313_right_eq : splitChild? row27686Orientation.signs box27686_13_gram313_run0 0 0 1 10 (148321177565173) true = box27686_13_gram313_right := by decide +kernel

private def box27686_13_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram313_left.bind (run row27686Orientation.signs 16 0x80418493984084938471a94084a780a387939871a04187a375a1a471a051a341))).map Grid.toRows)
private def box27686_13_gram314_run0 : Option (Grid 12) := box27686_13_gram314_run0Rows.map Grid.ofRows
private theorem box27686_13_gram314_run0_eq : (box27686_13_gram313_left.bind (run row27686Orientation.signs 16 0x80418493984084938471a94084a780a387939871a04187a375a1a471a051a341)) = box27686_13_gram314_run0 := by decide +kernel

private theorem box27686_13_gram314_run : box27686_13_gram313_left.bind (run row27686Orientation.signs 16 0x80418493984084938471a94084a780a387939871a04187a375a1a471a051a341) = box27686_13_gram314_run0 :=
  box27686_13_gram314_run0_eq

private def box27686_13_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram314_run0 0 0 1 7 (-101878972027680) false).map Grid.toRows)
private def box27686_13_gram314_left : Option (Grid 12) := box27686_13_gram314_leftRows.map Grid.ofRows
private theorem box27686_13_gram314_left_eq : splitChild? row27686Orientation.signs box27686_13_gram314_run0 0 0 1 7 (-101878972027680) false = box27686_13_gram314_left := by decide +kernel

private def box27686_13_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram314_run0 0 0 1 7 (-101878972027680) true).map Grid.toRows)
private def box27686_13_gram314_right : Option (Grid 12) := box27686_13_gram314_rightRows.map Grid.ofRows
private theorem box27686_13_gram314_right_eq : splitChild? row27686Orientation.signs box27686_13_gram314_run0 0 0 1 7 (-101878972027680) true = box27686_13_gram314_right := by decide +kernel

private def box27686_13_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram314_left.bind (run row27686Orientation.signs 32 0x70527532504152b6b2a3ba83b573a27354a1a3415031a490b3a9b398b79497a390a3a983b7839873527353718741a341a04140313270a940974087a390a38493a983a07375a1a471a371437170319840))).map Grid.toRows)
private def box27686_13_gram315_run0 : Option (Grid 12) := box27686_13_gram315_run0Rows.map Grid.ofRows
private theorem box27686_13_gram315_run0_eq : (box27686_13_gram314_left.bind (run row27686Orientation.signs 32 0x70527532504152b6b2a3ba83b573a27354a1a3415031a490b3a9b398b79497a390a3a983b7839873527353718741a341a04140313270a940974087a390a38493a983a07375a1a471a371437170319840)) = box27686_13_gram315_run0 := by decide +kernel

private def box27686_13_gram315_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram315_run0.bind (run row27686Orientation.signs 8 0x70527532504152b6b2a3ba83b573a273))).map Grid.toRows)
private def box27686_13_gram315_run32 : Option (Grid 12) := box27686_13_gram315_run32Rows.map Grid.ofRows
private theorem box27686_13_gram315_run32_eq : (box27686_13_gram315_run0.bind (run row27686Orientation.signs 8 0x70527532504152b6b2a3ba83b573a273)) = box27686_13_gram315_run32 := by decide +kernel

private theorem box27686_13_gram315_run : box27686_13_gram314_left.bind (run row27686Orientation.signs 40 0x70527532504152b6b2a3ba83b573a27354a1a3415031a490b3a9b398b79497a390a3a983b7839873527353718741a341a04140313270a940974087a390a38493a983a07375a1a471a371437170319840) = box27686_13_gram315_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x70527532504152b6b2a3ba83b573a27354a1a3415031a490b3a9b398b79497a390a3a983b7839873527353718741a341a04140313270a940974087a390a38493a983a07375a1a471a371437170319840 box27686_13_gram315_run0_eq (box27686_13_gram315_run32_eq)

def box27686_13_gram315 : Tree 12 := .close 40 0x70527532504152b6b2a3ba83b573a27354a1a3415031a490b3a9b398b79497a390a3a983b7839873527353718741a341a04140313270a940974087a390a38493a983a07375a1a471a371437170319840
private theorem box27686_13_gram315_checked : box27686_13_gram315.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram314_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram315_run (by decide +kernel)

private def box27686_13_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram314_right.bind (run row27686Orientation.signs 32 0xb265b573a9409140b398b794b783908398735273605253718041973192a0a940974091406320b39887a375a392a390a380a387938493a9839873a2739273527360525371a051a341a0415041973150314031327098409740527375a154a1a4718471a371537143717031))).map Grid.toRows)
private def box27686_13_gram316_run0 : Option (Grid 12) := box27686_13_gram316_run0Rows.map Grid.ofRows
private theorem box27686_13_gram316_run0_eq : (box27686_13_gram314_right.bind (run row27686Orientation.signs 32 0xb265b573a9409140b398b794b783908398735273605253718041973192a0a940974091406320b39887a375a392a390a380a387938493a9839873a2739273527360525371a051a341a0415041973150314031327098409740527375a154a1a4718471a371537143717031)) = box27686_13_gram316_run0 := by decide +kernel

private def box27686_13_gram316_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram316_run0.bind (run row27686Orientation.signs 21 0xb265b573a9409140b398b794b783908398735273605253718041973192a0a940974091406320b39887a3))).map Grid.toRows)
private def box27686_13_gram316_run32 : Option (Grid 12) := box27686_13_gram316_run32Rows.map Grid.ofRows
private theorem box27686_13_gram316_run32_eq : (box27686_13_gram316_run0.bind (run row27686Orientation.signs 21 0xb265b573a9409140b398b794b783908398735273605253718041973192a0a940974091406320b39887a3)) = box27686_13_gram316_run32 := by decide +kernel

private theorem box27686_13_gram316_run : box27686_13_gram314_right.bind (run row27686Orientation.signs 53 0xb265b573a9409140b398b794b783908398735273605253718041973192a0a940974091406320b39887a375a392a390a380a387938493a9839873a2739273527360525371a051a341a0415041973150314031327098409740527375a154a1a4718471a371537143717031) = box27686_13_gram316_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0xb265b573a9409140b398b794b783908398735273605253718041973192a0a940974091406320b39887a375a392a390a380a387938493a9839873a2739273527360525371a051a341a0415041973150314031327098409740527375a154a1a4718471a371537143717031 box27686_13_gram316_run0_eq (box27686_13_gram316_run32_eq)

private def box27686_13_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram316_run32 0 0 3 7 (-15253652163537) false).map Grid.toRows)
private def box27686_13_gram316_left : Option (Grid 12) := box27686_13_gram316_leftRows.map Grid.ofRows
private theorem box27686_13_gram316_left_eq : splitChild? row27686Orientation.signs box27686_13_gram316_run32 0 0 3 7 (-15253652163537) false = box27686_13_gram316_left := by decide +kernel

private def box27686_13_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram316_run32 0 0 3 7 (-15253652163537) true).map Grid.toRows)
private def box27686_13_gram316_right : Option (Grid 12) := box27686_13_gram316_rightRows.map Grid.ofRows
private theorem box27686_13_gram316_right_eq : splitChild? row27686Orientation.signs box27686_13_gram316_run32 0 0 3 7 (-15253652163537) true = box27686_13_gram316_right := by decide +kernel

private def box27686_13_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram316_left.bind (run row27686Orientation.signs 32 0x769396737653536263527632974063b9b398b375b7949873b5735273b7925371973140313270974091409610b39861a5b265b79497a387a375a392a390a3a9839873b573a27352739173a073a653b7926352a37153714371973170313270))).map Grid.toRows)
private def box27686_13_gram317_run0 : Option (Grid 12) := box27686_13_gram317_run0Rows.map Grid.ofRows
private theorem box27686_13_gram317_run0_eq : (box27686_13_gram316_left.bind (run row27686Orientation.signs 32 0x769396737653536263527632974063b9b398b375b7949873b5735273b7925371973140313270974091409610b39861a5b265b79497a387a375a392a390a3a9839873b573a27352739173a073a653b7926352a37153714371973170313270)) = box27686_13_gram317_run0 := by decide +kernel

private def box27686_13_gram317_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram317_run0.bind (run row27686Orientation.signs 15 0x769396737653536263527632974063b9b398b375b7949873b5735273b792))).map Grid.toRows)
private def box27686_13_gram317_run32 : Option (Grid 12) := box27686_13_gram317_run32Rows.map Grid.ofRows
private theorem box27686_13_gram317_run32_eq : (box27686_13_gram317_run0.bind (run row27686Orientation.signs 15 0x769396737653536263527632974063b9b398b375b7949873b5735273b792)) = box27686_13_gram317_run32 := by decide +kernel

private theorem box27686_13_gram317_run : box27686_13_gram316_left.bind (run row27686Orientation.signs 47 0x769396737653536263527632974063b9b398b375b7949873b5735273b7925371973140313270974091409610b39861a5b265b79497a387a375a392a390a3a9839873b573a27352739173a073a653b7926352a37153714371973170313270) = box27686_13_gram317_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x769396737653536263527632974063b9b398b375b7949873b5735273b7925371973140313270974091409610b39861a5b265b79497a387a375a392a390a3a9839873b573a27352739173a073a653b7926352a37153714371973170313270 box27686_13_gram317_run0_eq (box27686_13_gram317_run32_eq)

def box27686_13_gram317 : Tree 12 := .close 47 0x769396737653536263527632974063b9b398b375b7949873b5735273b7925371973140313270974091409610b39861a5b265b79497a387a375a392a390a3a9839873b573a27352739173a073a653b7926352a37153714371973170313270
private theorem box27686_13_gram317_checked : box27686_13_gram317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram316_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram317_run (by decide +kernel)

private def box27686_13_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram316_right.bind (run row27686Orientation.signs 32 0x76536372536276327691961063b996b8b39861a5b37598739173b7925371a621862192a03270a9409740961061a5b265b79497a387a375a392a390a3a983b573a27382735273917381732173a6536352a371537170313270))).map Grid.toRows)
private def box27686_13_gram318_run0 : Option (Grid 12) := box27686_13_gram318_run0Rows.map Grid.ofRows
private theorem box27686_13_gram318_run0_eq : (box27686_13_gram316_right.bind (run row27686Orientation.signs 32 0x76536372536276327691961063b996b8b39861a5b37598739173b7925371a621862192a03270a9409740961061a5b265b79497a387a375a392a390a3a983b573a27382735273917381732173a6536352a371537170313270)) = box27686_13_gram318_run0 := by decide +kernel

private def box27686_13_gram318_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram318_run0.bind (run row27686Orientation.signs 12 0x76536372536276327691961063b996b8b39861a5b3759873))).map Grid.toRows)
private def box27686_13_gram318_run32 : Option (Grid 12) := box27686_13_gram318_run32Rows.map Grid.ofRows
private theorem box27686_13_gram318_run32_eq : (box27686_13_gram318_run0.bind (run row27686Orientation.signs 12 0x76536372536276327691961063b996b8b39861a5b3759873)) = box27686_13_gram318_run32 := by decide +kernel

private theorem box27686_13_gram318_run : box27686_13_gram316_right.bind (run row27686Orientation.signs 44 0x76536372536276327691961063b996b8b39861a5b37598739173b7925371a621862192a03270a9409740961061a5b265b79497a387a375a392a390a3a983b573a27382735273917381732173a6536352a371537170313270) = box27686_13_gram318_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x76536372536276327691961063b996b8b39861a5b37598739173b7925371a621862192a03270a9409740961061a5b265b79497a387a375a392a390a3a983b573a27382735273917381732173a6536352a371537170313270 box27686_13_gram318_run0_eq (box27686_13_gram318_run32_eq)

def box27686_13_gram318 : Tree 12 := .close 44 0x76536372536276327691961063b996b8b39861a5b37598739173b7925371a621862192a03270a9409740961061a5b265b79497a387a375a392a390a3a983b573a27382735273917381732173a6536352a371537170313270
private theorem box27686_13_gram318_checked : box27686_13_gram318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram316_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram318_run (by decide +kernel)

def box27686_13_gram316 : Tree 12 := .split 53 0xb265b573a9409140b398b794b783908398735273605253718041973192a0a940974091406320b39887a375a392a390a380a387938493a9839873a2739273527360525371a051a341a0415041973150314031327098409740527375a154a1a4718471a371537143717031 3 7 (-15253652163537) box27686_13_gram317 box27686_13_gram318
private theorem box27686_13_gram316_checked : box27686_13_gram316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram314_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram316_run box27686_13_gram316_left_eq box27686_13_gram316_right_eq box27686_13_gram317_checked box27686_13_gram318_checked

def box27686_13_gram314 : Tree 12 := .split 16 0x80418493984084938471a94084a780a387939871a04187a375a1a471a051a341 1 7 (-101878972027680) box27686_13_gram315 box27686_13_gram316
private theorem box27686_13_gram314_checked : box27686_13_gram314.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram313_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram314_run box27686_13_gram314_left_eq box27686_13_gram314_right_eq box27686_13_gram315_checked box27686_13_gram316_checked

private def box27686_13_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram313_right.bind (run row27686Orientation.signs 10 0x984080a384938471a04184a787a387a175a1a371))).map Grid.toRows)
private def box27686_13_gram319_run0 : Option (Grid 12) := box27686_13_gram319_run0Rows.map Grid.ofRows
private theorem box27686_13_gram319_run0_eq : (box27686_13_gram313_right.bind (run row27686Orientation.signs 10 0x984080a384938471a04184a787a387a175a1a371)) = box27686_13_gram319_run0 := by decide +kernel

private theorem box27686_13_gram319_run : box27686_13_gram313_right.bind (run row27686Orientation.signs 10 0x984080a384938471a04184a787a387a175a1a371) = box27686_13_gram319_run0 :=
  box27686_13_gram319_run0_eq

private def box27686_13_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram319_run0 0 0 1 7 (-101878972027680) false).map Grid.toRows)
private def box27686_13_gram319_left : Option (Grid 12) := box27686_13_gram319_leftRows.map Grid.ofRows
private theorem box27686_13_gram319_left_eq : splitChild? row27686Orientation.signs box27686_13_gram319_run0 0 0 1 7 (-101878972027680) false = box27686_13_gram319_left := by decide +kernel

private def box27686_13_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram319_run0 0 0 1 7 (-101878972027680) true).map Grid.toRows)
private def box27686_13_gram319_right : Option (Grid 12) := box27686_13_gram319_rightRows.map Grid.ofRows
private theorem box27686_13_gram319_right_eq : splitChild? row27686Orientation.signs box27686_13_gram319_run0 0 0 1 7 (-101878972027680) true = box27686_13_gram319_right := by decide +kernel

private def box27686_13_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram319_left.bind (run row27686Orientation.signs 32 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a3b5738273ba32b781a940b7a8b398b198b375b2658793b193ba83b78390839873b5735273817380915371a05150319740b398b79475a380a38793b783978390839873a273917353718741a041804140313270974087a375a38493507375a1a471a371537143717031))).map Grid.toRows)
private def box27686_13_gram320_run0 : Option (Grid 12) := box27686_13_gram320_run0Rows.map Grid.ofRows
private theorem box27686_13_gram320_run0_eq : (box27686_13_gram319_left.bind (run row27686Orientation.signs 32 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a3b5738273ba32b781a940b7a8b398b198b375b2658793b193ba83b78390839873b5735273817380915371a05150319740b398b79475a380a38793b783978390839873a273917353718741a041804140313270974087a375a38493507375a1a471a371537143717031)) = box27686_13_gram320_run0 := by decide +kernel

private def box27686_13_gram320_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram320_run0.bind (run row27686Orientation.signs 30 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a3b5738273ba32b781a940b7a8b398b198b375b2658793b193ba83b78390839873b573527381738091))).map Grid.toRows)
private def box27686_13_gram320_run32 : Option (Grid 12) := box27686_13_gram320_run32Rows.map Grid.ofRows
private theorem box27686_13_gram320_run32_eq : (box27686_13_gram320_run0.bind (run row27686Orientation.signs 30 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a3b5738273ba32b781a940b7a8b398b198b375b2658793b193ba83b78390839873b573527381738091)) = box27686_13_gram320_run32 := by decide +kernel

private theorem box27686_13_gram320_run : box27686_13_gram319_left.bind (run row27686Orientation.signs 62 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a3b5738273ba32b781a940b7a8b398b198b375b2658793b193ba83b78390839873b5735273817380915371a05150319740b398b79475a380a38793b783978390839873a273917353718741a041804140313270974087a375a38493507375a1a471a371537143717031) = box27686_13_gram320_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a3b5738273ba32b781a940b7a8b398b198b375b2658793b193ba83b78390839873b5735273817380915371a05150319740b398b79475a380a38793b783978390839873a273917353718741a041804140313270974087a375a38493507375a1a471a371537143717031 box27686_13_gram320_run0_eq (box27686_13_gram320_run32_eq)

def box27686_13_gram320 : Tree 12 := .close 62 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a3b5738273ba32b781a940b7a8b398b198b375b2658793b193ba83b78390839873b5735273817380915371a05150319740b398b79475a380a38793b783978390839873a273917353718741a041804140313270974087a375a38493507375a1a471a371537143717031
private theorem box27686_13_gram320_checked : box27686_13_gram320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram319_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram320_run (by decide +kernel)

private def box27686_13_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram319_right.bind (run row27686Orientation.signs 32 0x92659574549396735273975376536352763232a063b996b895b6b375b794b573a2735273b792a05197315031862192a032a0a94091409610b39861a5b265b79492a390839873b573a27382735273917381732173a65376536352605254715371973132a0a940974091406320b398a675b79475a380a38793b7839783928390839873a273527360525371a0518741a04180415041503140313270974087a380a38493527375a154a1a471a371537143717031))).map Grid.toRows)
private def box27686_13_gram321_run0 : Option (Grid 12) := box27686_13_gram321_run0Rows.map Grid.ofRows
private theorem box27686_13_gram321_run0_eq : (box27686_13_gram319_right.bind (run row27686Orientation.signs 32 0x92659574549396735273975376536352763232a063b996b895b6b375b794b573a2735273b792a05197315031862192a032a0a94091409610b39861a5b265b79492a390839873b573a27382735273917381732173a65376536352605254715371973132a0a940974091406320b398a675b79475a380a38793b7839783928390839873a273527360525371a0518741a04180415041503140313270974087a380a38493527375a154a1a471a371537143717031)) = box27686_13_gram321_run0 := by decide +kernel

private def box27686_13_gram321_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram321_run0.bind (run row27686Orientation.signs 32 0x92659574549396735273975376536352763232a063b996b895b6b375b794b573a2735273b792a05197315031862192a032a0a94091409610b39861a5b265b79492a390839873b573a27382735273917381732173a65376536352605254715371973132a0a940974091406320b398a675b794))).map Grid.toRows)
private def box27686_13_gram321_run32 : Option (Grid 12) := box27686_13_gram321_run32Rows.map Grid.ofRows
private theorem box27686_13_gram321_run32_eq : (box27686_13_gram321_run0.bind (run row27686Orientation.signs 32 0x92659574549396735273975376536352763232a063b996b895b6b375b794b573a2735273b792a05197315031862192a032a0a94091409610b39861a5b265b79492a390839873b573a27382735273917381732173a65376536352605254715371973132a0a940974091406320b398a675b794)) = box27686_13_gram321_run32 := by decide +kernel

private def box27686_13_gram321_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram321_run32.bind (run row27686Orientation.signs 25 0x92659574549396735273975376536352763232a063b996b895b6b375b794b573a2735273b792a05197315031862192a032a0))).map Grid.toRows)
private def box27686_13_gram321_run64 : Option (Grid 12) := box27686_13_gram321_run64Rows.map Grid.ofRows
private theorem box27686_13_gram321_run64_eq : (box27686_13_gram321_run32.bind (run row27686Orientation.signs 25 0x92659574549396735273975376536352763232a063b996b895b6b375b794b573a2735273b792a05197315031862192a032a0)) = box27686_13_gram321_run64 := by decide +kernel

private theorem box27686_13_gram321_run : box27686_13_gram319_right.bind (run row27686Orientation.signs 89 0x92659574549396735273975376536352763232a063b996b895b6b375b794b573a2735273b792a05197315031862192a032a0a94091409610b39861a5b265b79492a390839873b573a27382735273917381732173a65376536352605254715371973132a0a940974091406320b398a675b79475a380a38793b7839783928390839873a273527360525371a0518741a04180415041503140313270974087a380a38493527375a154a1a471a371537143717031) = box27686_13_gram321_run64 :=
  run_from_eq row27686Orientation.signs 32 57 0x92659574549396735273975376536352763232a063b996b895b6b375b794b573a2735273b792a05197315031862192a032a0a94091409610b39861a5b265b79492a390839873b573a27382735273917381732173a65376536352605254715371973132a0a940974091406320b398a675b79475a380a38793b7839783928390839873a273527360525371a0518741a04180415041503140313270974087a380a38493527375a154a1a471a371537143717031 box27686_13_gram321_run0_eq (run_from_eq row27686Orientation.signs 32 25 0x92659574549396735273975376536352763232a063b996b895b6b375b794b573a2735273b792a05197315031862192a032a0a94091409610b39861a5b265b79492a390839873b573a27382735273917381732173a65376536352605254715371973132a0a940974091406320b398a675b794 box27686_13_gram321_run32_eq (box27686_13_gram321_run64_eq))

def box27686_13_gram321 : Tree 12 := .close 89 0x92659574549396735273975376536352763232a063b996b895b6b375b794b573a2735273b792a05197315031862192a032a0a94091409610b39861a5b265b79492a390839873b573a27382735273917381732173a65376536352605254715371973132a0a940974091406320b398a675b79475a380a38793b7839783928390839873a273527360525371a0518741a04180415041503140313270974087a380a38493527375a154a1a471a371537143717031
private theorem box27686_13_gram321_checked : box27686_13_gram321.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram319_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram321_run (by decide +kernel)

def box27686_13_gram319 : Tree 12 := .split 10 0x984080a384938471a04184a787a387a175a1a371 1 7 (-101878972027680) box27686_13_gram320 box27686_13_gram321
private theorem box27686_13_gram319_checked : box27686_13_gram319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram313_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram319_run box27686_13_gram319_left_eq box27686_13_gram319_right_eq box27686_13_gram320_checked box27686_13_gram321_checked

def box27686_13_gram313 : Tree 12 := .split 7 0x917398713270974087a3a3717031 1 10 (148321177565173) box27686_13_gram314 box27686_13_gram319
private theorem box27686_13_gram313_checked : box27686_13_gram313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram305_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram313_run box27686_13_gram313_left_eq box27686_13_gram313_right_eq box27686_13_gram314_checked box27686_13_gram319_checked

def box27686_13_gram305 : Tree 12 := .split 2 0x87a1a471 3 7 (-21243586937877) box27686_13_gram306 box27686_13_gram313
private theorem box27686_13_gram305_checked : box27686_13_gram305.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram297_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram305_run box27686_13_gram305_left_eq box27686_13_gram305_right_eq box27686_13_gram306_checked box27686_13_gram313_checked

def box27686_13_gram297 : Tree 12 := .split 7 0x974191409541a931403191434371 1 10 (136710626180799) box27686_13_gram298 box27686_13_gram305
theorem box27686_13_gram297_checked : box27686_13_gram297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram296_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram297_run box27686_13_gram297_left_eq box27686_13_gram297_right_eq box27686_13_gram298_checked box27686_13_gram305_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
