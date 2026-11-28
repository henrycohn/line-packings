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
private def box27686_14_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram300_left.bind (run row27686Orientation.signs 8 0x9140a9419741954140319143a4714371))).map Grid.toRows)
private def box27686_14_gram301_run0 : Option (Grid 12) := box27686_14_gram301_run0Rows.map Grid.ofRows
private theorem box27686_14_gram301_run0_eq : (box27686_14_gram300_left.bind (run row27686Orientation.signs 8 0x9140a9419741954140319143a4714371)) = box27686_14_gram301_run0 := by decide +kernel

private theorem box27686_14_gram301_run : box27686_14_gram300_left.bind (run row27686Orientation.signs 8 0x9140a9419741954140319143a4714371) = box27686_14_gram301_run0 :=
  box27686_14_gram301_run0_eq

private def box27686_14_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram301_run0 0 0 1 10 (137029133327610) false).map Grid.toRows)
private def box27686_14_gram301_left : Option (Grid 12) := box27686_14_gram301_leftRows.map Grid.ofRows
private theorem box27686_14_gram301_left_eq : splitChild? row27686Orientation.signs box27686_14_gram301_run0 0 0 1 10 (137029133327610) false = box27686_14_gram301_left := by decide +kernel

private def box27686_14_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram301_run0 0 0 1 10 (137029133327610) true).map Grid.toRows)
private def box27686_14_gram301_right : Option (Grid 12) := box27686_14_gram301_rightRows.map Grid.ofRows
private theorem box27686_14_gram301_right_eq : splitChild? row27686Orientation.signs box27686_14_gram301_run0 0 0 1 10 (137029133327610) true = box27686_14_gram301_right := by decide +kernel

private theorem box27686_14_gram302_run : box27686_14_gram301_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram301_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram301_left

private def box27686_14_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram301_left 0 0 3 7 (-20791561235030) false).map Grid.toRows)
private def box27686_14_gram302_left : Option (Grid 12) := box27686_14_gram302_leftRows.map Grid.ofRows
private theorem box27686_14_gram302_left_eq : splitChild? row27686Orientation.signs box27686_14_gram301_left 0 0 3 7 (-20791561235030) false = box27686_14_gram302_left := by decide +kernel

private def box27686_14_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram301_left 0 0 3 7 (-20791561235030) true).map Grid.toRows)
private def box27686_14_gram302_right : Option (Grid 12) := box27686_14_gram302_rightRows.map Grid.ofRows
private theorem box27686_14_gram302_right_eq : splitChild? row27686Orientation.signs box27686_14_gram301_left 0 0 3 7 (-20791561235030) true = box27686_14_gram302_right := by decide +kernel

private theorem box27686_14_gram303_run : box27686_14_gram302_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram302_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram302_left

private def box27686_14_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram302_left 0 0 1 7 (-102264373771162) false).map Grid.toRows)
private def box27686_14_gram303_left : Option (Grid 12) := box27686_14_gram303_leftRows.map Grid.ofRows
private theorem box27686_14_gram303_left_eq : splitChild? row27686Orientation.signs box27686_14_gram302_left 0 0 1 7 (-102264373771162) false = box27686_14_gram303_left := by decide +kernel

private def box27686_14_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram302_left 0 0 1 7 (-102264373771162) true).map Grid.toRows)
private def box27686_14_gram303_right : Option (Grid 12) := box27686_14_gram303_rightRows.map Grid.ofRows
private theorem box27686_14_gram303_right_eq : splitChild? row27686Orientation.signs box27686_14_gram302_left 0 0 1 7 (-102264373771162) true = box27686_14_gram303_right := by decide +kernel

private def box27686_14_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram303_left.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031))).map Grid.toRows)
private def box27686_14_gram304_run0 : Option (Grid 12) := box27686_14_gram304_run0Rows.map Grid.ofRows
private theorem box27686_14_gram304_run0_eq : (box27686_14_gram303_left.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031)) = box27686_14_gram304_run0 := by decide +kernel

private theorem box27686_14_gram304_run : box27686_14_gram303_left.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031) = box27686_14_gram304_run0 :=
  box27686_14_gram304_run0_eq

def box27686_14_gram304 : Tree 12 := .close 7 0x73a887939871974087a3a3717031
private theorem box27686_14_gram304_checked : box27686_14_gram304.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram303_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram304_run (by decide +kernel)

private def box27686_14_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram303_right.bind (run row27686Orientation.signs 32 0x43b9b375b793b375b793b792b352b265b573b792b7a8b265b573ba81b781b398b198b79492a38793b1939873a27392735273917397313270a94097409140b398a9839873a07390439871537170314031974087a375a375a1a371437173417031))).map Grid.toRows)
private def box27686_14_gram305_run0 : Option (Grid 12) := box27686_14_gram305_run0Rows.map Grid.ofRows
private theorem box27686_14_gram305_run0_eq : (box27686_14_gram303_right.bind (run row27686Orientation.signs 32 0x43b9b375b793b375b793b792b352b265b573b792b7a8b265b573ba81b781b398b198b79492a38793b1939873a27392735273917397313270a94097409140b398a9839873a07390439871537170314031974087a375a375a1a371437173417031)) = box27686_14_gram305_run0 := by decide +kernel

private def box27686_14_gram305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram305_run0.bind (run row27686Orientation.signs 16 0x43b9b375b793b375b793b792b352b265b573b792b7a8b265b573ba81b781b398))).map Grid.toRows)
private def box27686_14_gram305_run32 : Option (Grid 12) := box27686_14_gram305_run32Rows.map Grid.ofRows
private theorem box27686_14_gram305_run32_eq : (box27686_14_gram305_run0.bind (run row27686Orientation.signs 16 0x43b9b375b793b375b793b792b352b265b573b792b7a8b265b573ba81b781b398)) = box27686_14_gram305_run32 := by decide +kernel

private theorem box27686_14_gram305_run : box27686_14_gram303_right.bind (run row27686Orientation.signs 48 0x43b9b375b793b375b793b792b352b265b573b792b7a8b265b573ba81b781b398b198b79492a38793b1939873a27392735273917397313270a94097409140b398a9839873a07390439871537170314031974087a375a375a1a371437173417031) = box27686_14_gram305_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x43b9b375b793b375b793b792b352b265b573b792b7a8b265b573ba81b781b398b198b79492a38793b1939873a27392735273917397313270a94097409140b398a9839873a07390439871537170314031974087a375a375a1a371437173417031 box27686_14_gram305_run0_eq (box27686_14_gram305_run32_eq)

def box27686_14_gram305 : Tree 12 := .close 48 0x43b9b375b793b375b793b792b352b265b573b792b7a8b265b573ba81b781b398b198b79492a38793b1939873a27392735273917397313270a94097409140b398a9839873a07390439871537170314031974087a375a375a1a371437173417031
private theorem box27686_14_gram305_checked : box27686_14_gram305.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram303_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram305_run (by decide +kernel)

def box27686_14_gram303 : Tree 12 := .split 0 0x0 1 7 (-102264373771162) box27686_14_gram304 box27686_14_gram305
private theorem box27686_14_gram303_checked : box27686_14_gram303.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram302_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram303_run box27686_14_gram303_left_eq box27686_14_gram303_right_eq box27686_14_gram304_checked box27686_14_gram305_checked

private theorem box27686_14_gram306_run : box27686_14_gram302_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram302_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram302_right

private def box27686_14_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram302_right 0 0 1 7 (-102264373771162) false).map Grid.toRows)
private def box27686_14_gram306_left : Option (Grid 12) := box27686_14_gram306_leftRows.map Grid.ofRows
private theorem box27686_14_gram306_left_eq : splitChild? row27686Orientation.signs box27686_14_gram302_right 0 0 1 7 (-102264373771162) false = box27686_14_gram306_left := by decide +kernel

private def box27686_14_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram302_right 0 0 1 7 (-102264373771162) true).map Grid.toRows)
private def box27686_14_gram306_right : Option (Grid 12) := box27686_14_gram306_rightRows.map Grid.ofRows
private theorem box27686_14_gram306_right_eq : splitChild? row27686Orientation.signs box27686_14_gram302_right 0 0 1 7 (-102264373771162) true = box27686_14_gram306_right := by decide +kernel

private def box27686_14_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram306_left.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031))).map Grid.toRows)
private def box27686_14_gram307_run0 : Option (Grid 12) := box27686_14_gram307_run0Rows.map Grid.ofRows
private theorem box27686_14_gram307_run0_eq : (box27686_14_gram306_left.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031)) = box27686_14_gram307_run0 := by decide +kernel

private theorem box27686_14_gram307_run : box27686_14_gram306_left.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031) = box27686_14_gram307_run0 :=
  box27686_14_gram307_run0_eq

def box27686_14_gram307 : Tree 12 := .close 7 0x73a887939871974087a3a3717031
private theorem box27686_14_gram307_checked : box27686_14_gram307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram306_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram307_run (by decide +kernel)

private def box27686_14_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram306_right.bind (run row27686Orientation.signs 32 0xb78384718041b39887938173504150319740b79497a390a387938493a98398739273217398715471537140313270a940974087a375a3a07375a1a471a37143717031))).map Grid.toRows)
private def box27686_14_gram308_run0 : Option (Grid 12) := box27686_14_gram308_run0Rows.map Grid.ofRows
private theorem box27686_14_gram308_run0_eq : (box27686_14_gram306_right.bind (run row27686Orientation.signs 32 0xb78384718041b39887938173504150319740b79497a390a387938493a98398739273217398715471537140313270a940974087a375a3a07375a1a471a37143717031)) = box27686_14_gram308_run0 := by decide +kernel

private def box27686_14_gram308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram308_run0.bind (run row27686Orientation.signs 1 0xb783))).map Grid.toRows)
private def box27686_14_gram308_run32 : Option (Grid 12) := box27686_14_gram308_run32Rows.map Grid.ofRows
private theorem box27686_14_gram308_run32_eq : (box27686_14_gram308_run0.bind (run row27686Orientation.signs 1 0xb783)) = box27686_14_gram308_run32 := by decide +kernel

private theorem box27686_14_gram308_run : box27686_14_gram306_right.bind (run row27686Orientation.signs 33 0xb78384718041b39887938173504150319740b79497a390a387938493a98398739273217398715471537140313270a940974087a375a3a07375a1a471a37143717031) = box27686_14_gram308_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xb78384718041b39887938173504150319740b79497a390a387938493a98398739273217398715471537140313270a940974087a375a3a07375a1a471a37143717031 box27686_14_gram308_run0_eq (box27686_14_gram308_run32_eq)

private def box27686_14_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram308_run32 0 0 1 10 (125440880142127) false).map Grid.toRows)
private def box27686_14_gram308_left : Option (Grid 12) := box27686_14_gram308_leftRows.map Grid.ofRows
private theorem box27686_14_gram308_left_eq : splitChild? row27686Orientation.signs box27686_14_gram308_run32 0 0 1 10 (125440880142127) false = box27686_14_gram308_left := by decide +kernel

private def box27686_14_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram308_run32 0 0 1 10 (125440880142127) true).map Grid.toRows)
private def box27686_14_gram308_right : Option (Grid 12) := box27686_14_gram308_rightRows.map Grid.ofRows
private theorem box27686_14_gram308_right_eq : splitChild? row27686Orientation.signs box27686_14_gram308_run32 0 0 1 10 (125440880142127) true = box27686_14_gram308_right := by decide +kernel

private def box27686_14_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram308_left.bind (run row27686Orientation.signs 8 0xa094a08480a3a98384a1a471a371a041))).map Grid.toRows)
private def box27686_14_gram309_run0 : Option (Grid 12) := box27686_14_gram309_run0Rows.map Grid.ofRows
private theorem box27686_14_gram309_run0_eq : (box27686_14_gram308_left.bind (run row27686Orientation.signs 8 0xa094a08480a3a98384a1a471a371a041)) = box27686_14_gram309_run0 := by decide +kernel

private theorem box27686_14_gram309_run : box27686_14_gram308_left.bind (run row27686Orientation.signs 8 0xa094a08480a3a98384a1a471a371a041) = box27686_14_gram309_run0 :=
  box27686_14_gram309_run0_eq

def box27686_14_gram309 : Tree 12 := .close 8 0xa094a08480a3a98384a1a471a371a041
private theorem box27686_14_gram309_checked : box27686_14_gram309.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram308_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram309_run (by decide +kernel)

private def box27686_14_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram308_right.bind (run row27686Orientation.signs 32 0xb562b532b281b3a9b198b1a5b265917497839873b573827352738173b792b352ba32537192a0a940b265b79497a387a392a390a3a983b573a273527375a1a471a371a051a041))).map Grid.toRows)
private def box27686_14_gram310_run0 : Option (Grid 12) := box27686_14_gram310_run0Rows.map Grid.ofRows
private theorem box27686_14_gram310_run0_eq : (box27686_14_gram308_right.bind (run row27686Orientation.signs 32 0xb562b532b281b3a9b198b1a5b265917497839873b573827352738173b792b352ba32537192a0a940b265b79497a387a392a390a3a983b573a273527375a1a471a371a051a041)) = box27686_14_gram310_run0 := by decide +kernel

private def box27686_14_gram310_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram310_run0.bind (run row27686Orientation.signs 3 0xb562b532b281))).map Grid.toRows)
private def box27686_14_gram310_run32 : Option (Grid 12) := box27686_14_gram310_run32Rows.map Grid.ofRows
private theorem box27686_14_gram310_run32_eq : (box27686_14_gram310_run0.bind (run row27686Orientation.signs 3 0xb562b532b281)) = box27686_14_gram310_run32 := by decide +kernel

private theorem box27686_14_gram310_run : box27686_14_gram308_right.bind (run row27686Orientation.signs 35 0xb562b532b281b3a9b198b1a5b265917497839873b573827352738173b792b352ba32537192a0a940b265b79497a387a392a390a3a983b573a273527375a1a471a371a051a041) = box27686_14_gram310_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xb562b532b281b3a9b198b1a5b265917497839873b573827352738173b792b352ba32537192a0a940b265b79497a387a392a390a3a983b573a273527375a1a471a371a051a041 box27686_14_gram310_run0_eq (box27686_14_gram310_run32_eq)

def box27686_14_gram310 : Tree 12 := .close 35 0xb562b532b281b3a9b198b1a5b265917497839873b573827352738173b792b352ba32537192a0a940b265b79497a387a392a390a3a983b573a273527375a1a471a371a051a041
private theorem box27686_14_gram310_checked : box27686_14_gram310.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram308_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram310_run (by decide +kernel)

def box27686_14_gram308 : Tree 12 := .split 33 0xb78384718041b39887938173504150319740b79497a390a387938493a98398739273217398715471537140313270a940974087a375a3a07375a1a471a37143717031 1 10 (125440880142127) box27686_14_gram309 box27686_14_gram310
private theorem box27686_14_gram308_checked : box27686_14_gram308.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram306_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram308_run box27686_14_gram308_left_eq box27686_14_gram308_right_eq box27686_14_gram309_checked box27686_14_gram310_checked

def box27686_14_gram306 : Tree 12 := .split 0 0x0 1 7 (-102264373771162) box27686_14_gram307 box27686_14_gram308
private theorem box27686_14_gram306_checked : box27686_14_gram306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram302_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram306_run box27686_14_gram306_left_eq box27686_14_gram306_right_eq box27686_14_gram307_checked box27686_14_gram308_checked

def box27686_14_gram302 : Tree 12 := .split 0 0x0 3 7 (-20791561235030) box27686_14_gram303 box27686_14_gram306
private theorem box27686_14_gram302_checked : box27686_14_gram302.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram301_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram302_run box27686_14_gram302_left_eq box27686_14_gram302_right_eq box27686_14_gram303_checked box27686_14_gram306_checked

private def box27686_14_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram301_right.bind (run row27686Orientation.signs 2 0x87a175a1))).map Grid.toRows)
private def box27686_14_gram311_run0 : Option (Grid 12) := box27686_14_gram311_run0Rows.map Grid.ofRows
private theorem box27686_14_gram311_run0_eq : (box27686_14_gram301_right.bind (run row27686Orientation.signs 2 0x87a175a1)) = box27686_14_gram311_run0 := by decide +kernel

private theorem box27686_14_gram311_run : box27686_14_gram301_right.bind (run row27686Orientation.signs 2 0x87a175a1) = box27686_14_gram311_run0 :=
  box27686_14_gram311_run0_eq

private def box27686_14_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram311_run0 0 0 3 7 (-20791561235030) false).map Grid.toRows)
private def box27686_14_gram311_left : Option (Grid 12) := box27686_14_gram311_leftRows.map Grid.ofRows
private theorem box27686_14_gram311_left_eq : splitChild? row27686Orientation.signs box27686_14_gram311_run0 0 0 3 7 (-20791561235030) false = box27686_14_gram311_left := by decide +kernel

private def box27686_14_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram311_run0 0 0 3 7 (-20791561235030) true).map Grid.toRows)
private def box27686_14_gram311_right : Option (Grid 12) := box27686_14_gram311_rightRows.map Grid.ofRows
private theorem box27686_14_gram311_right_eq : splitChild? row27686Orientation.signs box27686_14_gram311_run0 0 0 3 7 (-20791561235030) true = box27686_14_gram311_right := by decide +kernel

private def box27686_14_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram311_left.bind (run row27686Orientation.signs 17 0x87939840809184719740914080a38493a0419831403187a375a39143a37143717031))).map Grid.toRows)
private def box27686_14_gram312_run0 : Option (Grid 12) := box27686_14_gram312_run0Rows.map Grid.ofRows
private theorem box27686_14_gram312_run0_eq : (box27686_14_gram311_left.bind (run row27686Orientation.signs 17 0x87939840809184719740914080a38493a0419831403187a375a39143a37143717031)) = box27686_14_gram312_run0 := by decide +kernel

private theorem box27686_14_gram312_run : box27686_14_gram311_left.bind (run row27686Orientation.signs 17 0x87939840809184719740914080a38493a0419831403187a375a39143a37143717031) = box27686_14_gram312_run0 :=
  box27686_14_gram312_run0_eq

private def box27686_14_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram312_run0 0 0 1 7 (-102264373771162) false).map Grid.toRows)
private def box27686_14_gram312_left : Option (Grid 12) := box27686_14_gram312_leftRows.map Grid.ofRows
private theorem box27686_14_gram312_left_eq : splitChild? row27686Orientation.signs box27686_14_gram312_run0 0 0 1 7 (-102264373771162) false = box27686_14_gram312_left := by decide +kernel

private def box27686_14_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram312_run0 0 0 1 7 (-102264373771162) true).map Grid.toRows)
private def box27686_14_gram312_right : Option (Grid 12) := box27686_14_gram312_rightRows.map Grid.ofRows
private theorem box27686_14_gram312_right_eq : splitChild? row27686Orientation.signs box27686_14_gram312_run0 0 0 1 7 (-102264373771162) true = box27686_14_gram312_right := by decide +kernel

private def box27686_14_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram312_left.bind (run row27686Orientation.signs 32 0xb253b562b352b571537175b9b3a9a9b895b8b7a8b2a8b19852b6b1a5b265b2a3b793b57385738273ba32b7328571b398b375b265b7948793b783a9739873b5739573a273527391739731327097409140b398b7948793b783987390438741973170314031a9409740914087a38493904375a1a471a3715371437173417031))).map Grid.toRows)
private def box27686_14_gram313_run0 : Option (Grid 12) := box27686_14_gram313_run0Rows.map Grid.ofRows
private theorem box27686_14_gram313_run0_eq : (box27686_14_gram312_left.bind (run row27686Orientation.signs 32 0xb253b562b352b571537175b9b3a9a9b895b8b7a8b2a8b19852b6b1a5b265b2a3b793b57385738273ba32b7328571b398b375b265b7948793b783a9739873b5739573a273527391739731327097409140b398b7948793b783987390438741973170314031a9409740914087a38493904375a1a471a3715371437173417031)) = box27686_14_gram313_run0 := by decide +kernel

private def box27686_14_gram313_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram313_run0.bind (run row27686Orientation.signs 31 0xb253b562b352b571537175b9b3a9a9b895b8b7a8b2a8b19852b6b1a5b265b2a3b793b57385738273ba32b7328571b398b375b265b7948793b783a9739873))).map Grid.toRows)
private def box27686_14_gram313_run32 : Option (Grid 12) := box27686_14_gram313_run32Rows.map Grid.ofRows
private theorem box27686_14_gram313_run32_eq : (box27686_14_gram313_run0.bind (run row27686Orientation.signs 31 0xb253b562b352b571537175b9b3a9a9b895b8b7a8b2a8b19852b6b1a5b265b2a3b793b57385738273ba32b7328571b398b375b265b7948793b783a9739873)) = box27686_14_gram313_run32 := by decide +kernel

private theorem box27686_14_gram313_run : box27686_14_gram312_left.bind (run row27686Orientation.signs 63 0xb253b562b352b571537175b9b3a9a9b895b8b7a8b2a8b19852b6b1a5b265b2a3b793b57385738273ba32b7328571b398b375b265b7948793b783a9739873b5739573a273527391739731327097409140b398b7948793b783987390438741973170314031a9409740914087a38493904375a1a471a3715371437173417031) = box27686_14_gram313_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0xb253b562b352b571537175b9b3a9a9b895b8b7a8b2a8b19852b6b1a5b265b2a3b793b57385738273ba32b7328571b398b375b265b7948793b783a9739873b5739573a273527391739731327097409140b398b7948793b783987390438741973170314031a9409740914087a38493904375a1a471a3715371437173417031 box27686_14_gram313_run0_eq (box27686_14_gram313_run32_eq)

def box27686_14_gram313 : Tree 12 := .close 63 0xb253b562b352b571537175b9b3a9a9b895b8b7a8b2a8b19852b6b1a5b265b2a3b793b57385738273ba32b7328571b398b375b265b7948793b783a9739873b5739573a273527391739731327097409140b398b7948793b783987390438741973170314031a9409740914087a38493904375a1a471a3715371437173417031
private theorem box27686_14_gram313_checked : box27686_14_gram313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram312_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram313_run (by decide +kernel)

private def box27686_14_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram312_right.bind (run row27686Orientation.signs 32 0xb753b562b732b7a8b2a8b265b5738273ba32b781b398b198b2658793b1939873b573a2735273917332709740b398b794b7839873703140319740b39887a375a39873a37153714371734197317031))).map Grid.toRows)
private def box27686_14_gram314_run0 : Option (Grid 12) := box27686_14_gram314_run0Rows.map Grid.ofRows
private theorem box27686_14_gram314_run0_eq : (box27686_14_gram312_right.bind (run row27686Orientation.signs 32 0xb753b562b732b7a8b2a8b265b5738273ba32b781b398b198b2658793b1939873b573a2735273917332709740b398b794b7839873703140319740b39887a375a39873a37153714371734197317031)) = box27686_14_gram314_run0 := by decide +kernel

private def box27686_14_gram314_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram314_run0.bind (run row27686Orientation.signs 7 0xb753b562b732b7a8b2a8b265b573))).map Grid.toRows)
private def box27686_14_gram314_run32 : Option (Grid 12) := box27686_14_gram314_run32Rows.map Grid.ofRows
private theorem box27686_14_gram314_run32_eq : (box27686_14_gram314_run0.bind (run row27686Orientation.signs 7 0xb753b562b732b7a8b2a8b265b573)) = box27686_14_gram314_run32 := by decide +kernel

private theorem box27686_14_gram314_run : box27686_14_gram312_right.bind (run row27686Orientation.signs 39 0xb753b562b732b7a8b2a8b265b5738273ba32b781b398b198b2658793b1939873b573a2735273917332709740b398b794b7839873703140319740b39887a375a39873a37153714371734197317031) = box27686_14_gram314_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xb753b562b732b7a8b2a8b265b5738273ba32b781b398b198b2658793b1939873b573a2735273917332709740b398b794b7839873703140319740b39887a375a39873a37153714371734197317031 box27686_14_gram314_run0_eq (box27686_14_gram314_run32_eq)

def box27686_14_gram314 : Tree 12 := .close 39 0xb753b562b732b7a8b2a8b265b5738273ba32b781b398b198b2658793b1939873b573a2735273917332709740b398b794b7839873703140319740b39887a375a39873a37153714371734197317031
private theorem box27686_14_gram314_checked : box27686_14_gram314.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram312_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram314_run (by decide +kernel)

def box27686_14_gram312 : Tree 12 := .split 17 0x87939840809184719740914080a38493a0419831403187a375a39143a37143717031 1 7 (-102264373771162) box27686_14_gram313 box27686_14_gram314
private theorem box27686_14_gram312_checked : box27686_14_gram312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram311_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram312_run box27686_14_gram312_left_eq box27686_14_gram312_right_eq box27686_14_gram313_checked box27686_14_gram314_checked

private theorem box27686_14_gram315_run : box27686_14_gram311_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram311_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram311_right

private def box27686_14_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram311_right 0 0 1 7 (-102264373771162) false).map Grid.toRows)
private def box27686_14_gram315_left : Option (Grid 12) := box27686_14_gram315_leftRows.map Grid.ofRows
private theorem box27686_14_gram315_left_eq : splitChild? row27686Orientation.signs box27686_14_gram311_right 0 0 1 7 (-102264373771162) false = box27686_14_gram315_left := by decide +kernel

private def box27686_14_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram311_right 0 0 1 7 (-102264373771162) true).map Grid.toRows)
private def box27686_14_gram315_right : Option (Grid 12) := box27686_14_gram315_rightRows.map Grid.ofRows
private theorem box27686_14_gram315_right_eq : splitChild? row27686Orientation.signs box27686_14_gram311_right 0 0 1 7 (-102264373771162) true = box27686_14_gram315_right := by decide +kernel

private def box27686_14_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram315_left.bind (run row27686Orientation.signs 25 0x8793b193917380915041503197409140b3989083987391738073809198715471537140313270974087a39143a37143717031))).map Grid.toRows)
private def box27686_14_gram316_run0 : Option (Grid 12) := box27686_14_gram316_run0Rows.map Grid.ofRows
private theorem box27686_14_gram316_run0_eq : (box27686_14_gram315_left.bind (run row27686Orientation.signs 25 0x8793b193917380915041503197409140b3989083987391738073809198715471537140313270974087a39143a37143717031)) = box27686_14_gram316_run0 := by decide +kernel

private theorem box27686_14_gram316_run : box27686_14_gram315_left.bind (run row27686Orientation.signs 25 0x8793b193917380915041503197409140b3989083987391738073809198715471537140313270974087a39143a37143717031) = box27686_14_gram316_run0 :=
  box27686_14_gram316_run0_eq

private def box27686_14_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram316_run0 0 0 1 10 (148617386513093) false).map Grid.toRows)
private def box27686_14_gram316_left : Option (Grid 12) := box27686_14_gram316_leftRows.map Grid.ofRows
private theorem box27686_14_gram316_left_eq : splitChild? row27686Orientation.signs box27686_14_gram316_run0 0 0 1 10 (148617386513093) false = box27686_14_gram316_left := by decide +kernel

private def box27686_14_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram316_run0 0 0 1 10 (148617386513093) true).map Grid.toRows)
private def box27686_14_gram316_right : Option (Grid 12) := box27686_14_gram316_rightRows.map Grid.ofRows
private theorem box27686_14_gram316_right_eq : splitChild? row27686Orientation.signs box27686_14_gram316_run0 0 0 1 10 (148617386513093) true = box27686_14_gram316_right := by decide +kernel

private def box27686_14_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram316_left.bind (run row27686Orientation.signs 23 0x52b6b265b2a3b573b781b3a9b398b198b79497a3a9839873a273527381735371a341a94087a375a1a471a371a051))).map Grid.toRows)
private def box27686_14_gram317_run0 : Option (Grid 12) := box27686_14_gram317_run0Rows.map Grid.ofRows
private theorem box27686_14_gram317_run0_eq : (box27686_14_gram316_left.bind (run row27686Orientation.signs 23 0x52b6b265b2a3b573b781b3a9b398b198b79497a3a9839873a273527381735371a341a94087a375a1a471a371a051)) = box27686_14_gram317_run0 := by decide +kernel

private theorem box27686_14_gram317_run : box27686_14_gram316_left.bind (run row27686Orientation.signs 23 0x52b6b265b2a3b573b781b3a9b398b198b79497a3a9839873a273527381735371a341a94087a375a1a471a371a051) = box27686_14_gram317_run0 :=
  box27686_14_gram317_run0_eq

def box27686_14_gram317 : Tree 12 := .close 23 0x52b6b265b2a3b573b781b3a9b398b198b79497a3a9839873a273527381735371a341a94087a375a1a471a371a051
private theorem box27686_14_gram317_checked : box27686_14_gram317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram316_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram317_run (by decide +kernel)

private def box27686_14_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram316_right.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b7a8b2a8b375b265b5735273ba81b7815371a940b398b19875a390839873827381735371a041b7a887a380a3a27375a1ba81a471a371a051))).map Grid.toRows)
private def box27686_14_gram318_run0 : Option (Grid 12) := box27686_14_gram318_run0Rows.map Grid.ofRows
private theorem box27686_14_gram318_run0_eq : (box27686_14_gram316_right.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b7a8b2a8b375b265b5735273ba81b7815371a940b398b19875a390839873827381735371a041b7a887a380a3a27375a1ba81a471a371a051)) = box27686_14_gram318_run0 := by decide +kernel

private def box27686_14_gram318_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram318_run0.bind (run row27686Orientation.signs 1 0xb753))).map Grid.toRows)
private def box27686_14_gram318_run32 : Option (Grid 12) := box27686_14_gram318_run32Rows.map Grid.ofRows
private theorem box27686_14_gram318_run32_eq : (box27686_14_gram318_run0.bind (run row27686Orientation.signs 1 0xb753)) = box27686_14_gram318_run32 := by decide +kernel

private theorem box27686_14_gram318_run : box27686_14_gram316_right.bind (run row27686Orientation.signs 33 0xb753b562b732b3a9a9b8b7a8b2a8b375b265b5735273ba81b7815371a940b398b19875a390839873827381735371a041b7a887a380a3a27375a1ba81a471a371a051) = box27686_14_gram318_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xb753b562b732b3a9a9b8b7a8b2a8b375b265b5735273ba81b7815371a940b398b19875a390839873827381735371a041b7a887a380a3a27375a1ba81a471a371a051 box27686_14_gram318_run0_eq (box27686_14_gram318_run32_eq)

def box27686_14_gram318 : Tree 12 := .close 33 0xb753b562b732b3a9a9b8b7a8b2a8b375b265b5735273ba81b7815371a940b398b19875a390839873827381735371a041b7a887a380a3a27375a1ba81a471a371a051
private theorem box27686_14_gram318_checked : box27686_14_gram318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram316_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram318_run (by decide +kernel)

def box27686_14_gram316 : Tree 12 := .split 25 0x8793b193917380915041503197409140b3989083987391738073809198715471537140313270974087a39143a37143717031 1 10 (148617386513093) box27686_14_gram317 box27686_14_gram318
private theorem box27686_14_gram316_checked : box27686_14_gram316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram315_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram316_run box27686_14_gram316_left_eq box27686_14_gram316_right_eq box27686_14_gram317_checked box27686_14_gram318_checked

private def box27686_14_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram315_right.bind (run row27686Orientation.signs 31 0xb7839283b3988793987391739731a94097409140632060525041527398715471a041503140313270974087a39143a07287a175a1a471a371537143717031))).map Grid.toRows)
private def box27686_14_gram319_run0 : Option (Grid 12) := box27686_14_gram319_run0Rows.map Grid.ofRows
private theorem box27686_14_gram319_run0_eq : (box27686_14_gram315_right.bind (run row27686Orientation.signs 31 0xb7839283b3988793987391739731a94097409140632060525041527398715471a041503140313270974087a39143a07287a175a1a471a371537143717031)) = box27686_14_gram319_run0 := by decide +kernel

private theorem box27686_14_gram319_run : box27686_14_gram315_right.bind (run row27686Orientation.signs 31 0xb7839283b3988793987391739731a94097409140632060525041527398715471a041503140313270974087a39143a07287a175a1a471a371537143717031) = box27686_14_gram319_run0 :=
  box27686_14_gram319_run0_eq

private def box27686_14_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram319_run0 0 0 1 10 (148617386513093) false).map Grid.toRows)
private def box27686_14_gram319_left : Option (Grid 12) := box27686_14_gram319_leftRows.map Grid.ofRows
private theorem box27686_14_gram319_left_eq : splitChild? row27686Orientation.signs box27686_14_gram319_run0 0 0 1 10 (148617386513093) false = box27686_14_gram319_left := by decide +kernel

private def box27686_14_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram319_run0 0 0 1 10 (148617386513093) true).map Grid.toRows)
private def box27686_14_gram319_right : Option (Grid 12) := box27686_14_gram319_rightRows.map Grid.ofRows
private theorem box27686_14_gram319_right_eq : splitChild? row27686Orientation.signs box27686_14_gram319_run0 0 0 1 10 (148617386513093) true = box27686_14_gram319_right := by decide +kernel

private def box27686_14_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram319_left.bind (run row27686Orientation.signs 11 0x527360525371a051a04187a375a3527375a1a471a371))).map Grid.toRows)
private def box27686_14_gram320_run0 : Option (Grid 12) := box27686_14_gram320_run0Rows.map Grid.ofRows
private theorem box27686_14_gram320_run0_eq : (box27686_14_gram319_left.bind (run row27686Orientation.signs 11 0x527360525371a051a04187a375a3527375a1a471a371)) = box27686_14_gram320_run0 := by decide +kernel

private theorem box27686_14_gram320_run : box27686_14_gram319_left.bind (run row27686Orientation.signs 11 0x527360525371a051a04187a375a3527375a1a471a371) = box27686_14_gram320_run0 :=
  box27686_14_gram320_run0_eq

private def box27686_14_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram320_run0 0 0 3 7 (-14808660875148) false).map Grid.toRows)
private def box27686_14_gram320_left : Option (Grid 12) := box27686_14_gram320_leftRows.map Grid.ofRows
private theorem box27686_14_gram320_left_eq : splitChild? row27686Orientation.signs box27686_14_gram320_run0 0 0 3 7 (-14808660875148) false = box27686_14_gram320_left := by decide +kernel

private def box27686_14_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram320_run0 0 0 3 7 (-14808660875148) true).map Grid.toRows)
private def box27686_14_gram320_right : Option (Grid 12) := box27686_14_gram320_rightRows.map Grid.ofRows
private theorem box27686_14_gram320_right_eq : splitChild? row27686Orientation.signs box27686_14_gram320_run0 0 0 3 7 (-14808660875148) true = box27686_14_gram320_right := by decide +kernel

private def box27686_14_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram320_left.bind (run row27686Orientation.signs 24 0x52b6b2a3b573ba32b398b265b794b7839873b573a27352739731327097409140b79487a390a3a983a371537197317031))).map Grid.toRows)
private def box27686_14_gram321_run0 : Option (Grid 12) := box27686_14_gram321_run0Rows.map Grid.ofRows
private theorem box27686_14_gram321_run0_eq : (box27686_14_gram320_left.bind (run row27686Orientation.signs 24 0x52b6b2a3b573ba32b398b265b794b7839873b573a27352739731327097409140b79487a390a3a983a371537197317031)) = box27686_14_gram321_run0 := by decide +kernel

private theorem box27686_14_gram321_run : box27686_14_gram320_left.bind (run row27686Orientation.signs 24 0x52b6b2a3b573ba32b398b265b794b7839873b573a27352739731327097409140b79487a390a3a983a371537197317031) = box27686_14_gram321_run0 :=
  box27686_14_gram321_run0_eq

def box27686_14_gram321 : Tree 12 := .close 24 0x52b6b2a3b573ba32b398b265b794b7839873b573a27352739731327097409140b79487a390a3a983a371537197317031
private theorem box27686_14_gram321_checked : box27686_14_gram321.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram320_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram321_run (by decide +kernel)

private def box27686_14_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram320_right.bind (run row27686Orientation.signs 32 0x529696a5a62196b895b661a59873b5739573a273527321735371a621862192a03270a94097409610b39861a5b79497a387a375a390a3a983b7839873a2738273917381732173a6536352a371537170313270))).map Grid.toRows)
private def box27686_14_gram322_run0 : Option (Grid 12) := box27686_14_gram322_run0Rows.map Grid.ofRows
private theorem box27686_14_gram322_run0_eq : (box27686_14_gram320_right.bind (run row27686Orientation.signs 32 0x529696a5a62196b895b661a59873b5739573a273527321735371a621862192a03270a94097409610b39861a5b79497a387a375a390a3a983b7839873a2738273917381732173a6536352a371537170313270)) = box27686_14_gram322_run0 := by decide +kernel

private def box27686_14_gram322_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram322_run0.bind (run row27686Orientation.signs 9 0x529696a5a62196b895b661a59873b5739573))).map Grid.toRows)
private def box27686_14_gram322_run32 : Option (Grid 12) := box27686_14_gram322_run32Rows.map Grid.ofRows
private theorem box27686_14_gram322_run32_eq : (box27686_14_gram322_run0.bind (run row27686Orientation.signs 9 0x529696a5a62196b895b661a59873b5739573)) = box27686_14_gram322_run32 := by decide +kernel

private theorem box27686_14_gram322_run : box27686_14_gram320_right.bind (run row27686Orientation.signs 41 0x529696a5a62196b895b661a59873b5739573a273527321735371a621862192a03270a94097409610b39861a5b79497a387a375a390a3a983b7839873a2738273917381732173a6536352a371537170313270) = box27686_14_gram322_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x529696a5a62196b895b661a59873b5739573a273527321735371a621862192a03270a94097409610b39861a5b79497a387a375a390a3a983b7839873a2738273917381732173a6536352a371537170313270 box27686_14_gram322_run0_eq (box27686_14_gram322_run32_eq)

def box27686_14_gram322 : Tree 12 := .close 41 0x529696a5a62196b895b661a59873b5739573a273527321735371a621862192a03270a94097409610b39861a5b79497a387a375a390a3a983b7839873a2738273917381732173a6536352a371537170313270
private theorem box27686_14_gram322_checked : box27686_14_gram322.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram320_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram322_run (by decide +kernel)

def box27686_14_gram320 : Tree 12 := .split 11 0x527360525371a051a04187a375a3527375a1a471a371 3 7 (-14808660875148) box27686_14_gram321 box27686_14_gram322
private theorem box27686_14_gram320_checked : box27686_14_gram320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram319_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram320_run box27686_14_gram320_left_eq box27686_14_gram320_right_eq box27686_14_gram321_checked box27686_14_gram322_checked

private def box27686_14_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram319_right.bind (run row27686Orientation.signs 32 0x76939673975376536352763263b996b895b6b375b794b5739753b7929731862192a032a0a9409140961086b995b661a5a675b26592a39083b573a273827352732173a6536352605276325371804132a0a9409610b39861a5a675b79475a380a384939873a27352738173a653635260525371a051a0415041973132a0914087a390a3a983a273527375a154a1a471a371a051a041))).map Grid.toRows)
private def box27686_14_gram323_run0 : Option (Grid 12) := box27686_14_gram323_run0Rows.map Grid.ofRows
private theorem box27686_14_gram323_run0_eq : (box27686_14_gram319_right.bind (run row27686Orientation.signs 32 0x76939673975376536352763263b996b895b6b375b794b5739753b7929731862192a032a0a9409140961086b995b661a5a675b26592a39083b573a273827352732173a6536352605276325371804132a0a9409610b39861a5a675b79475a380a384939873a27352738173a653635260525371a051a0415041973132a0914087a390a3a983a273527375a154a1a471a371a051a041)) = box27686_14_gram323_run0 := by decide +kernel

private def box27686_14_gram323_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram323_run0.bind (run row27686Orientation.signs 32 0x76939673975376536352763263b996b895b6b375b794b5739753b7929731862192a032a0a9409140961086b995b661a5a675b26592a39083b573a273827352732173a6536352605276325371804132a0a9409610))).map Grid.toRows)
private def box27686_14_gram323_run32 : Option (Grid 12) := box27686_14_gram323_run32Rows.map Grid.ofRows
private theorem box27686_14_gram323_run32_eq : (box27686_14_gram323_run0.bind (run row27686Orientation.signs 32 0x76939673975376536352763263b996b895b6b375b794b5739753b7929731862192a032a0a9409140961086b995b661a5a675b26592a39083b573a273827352732173a6536352605276325371804132a0a9409610)) = box27686_14_gram323_run32 := by decide +kernel

private def box27686_14_gram323_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram323_run32.bind (run row27686Orientation.signs 10 0x76939673975376536352763263b996b895b6b375))).map Grid.toRows)
private def box27686_14_gram323_run64 : Option (Grid 12) := box27686_14_gram323_run64Rows.map Grid.ofRows
private theorem box27686_14_gram323_run64_eq : (box27686_14_gram323_run32.bind (run row27686Orientation.signs 10 0x76939673975376536352763263b996b895b6b375)) = box27686_14_gram323_run64 := by decide +kernel

private theorem box27686_14_gram323_run : box27686_14_gram319_right.bind (run row27686Orientation.signs 74 0x76939673975376536352763263b996b895b6b375b794b5739753b7929731862192a032a0a9409140961086b995b661a5a675b26592a39083b573a273827352732173a6536352605276325371804132a0a9409610b39861a5a675b79475a380a384939873a27352738173a653635260525371a051a0415041973132a0914087a390a3a983a273527375a154a1a471a371a051a041) = box27686_14_gram323_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x76939673975376536352763263b996b895b6b375b794b5739753b7929731862192a032a0a9409140961086b995b661a5a675b26592a39083b573a273827352732173a6536352605276325371804132a0a9409610b39861a5a675b79475a380a384939873a27352738173a653635260525371a051a0415041973132a0914087a390a3a983a273527375a154a1a471a371a051a041 box27686_14_gram323_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x76939673975376536352763263b996b895b6b375b794b5739753b7929731862192a032a0a9409140961086b995b661a5a675b26592a39083b573a273827352732173a6536352605276325371804132a0a9409610 box27686_14_gram323_run32_eq (box27686_14_gram323_run64_eq))

def box27686_14_gram323 : Tree 12 := .close 74 0x76939673975376536352763263b996b895b6b375b794b5739753b7929731862192a032a0a9409140961086b995b661a5a675b26592a39083b573a273827352732173a6536352605276325371804132a0a9409610b39861a5a675b79475a380a384939873a27352738173a653635260525371a051a0415041973132a0914087a390a3a983a273527375a154a1a471a371a051a041
private theorem box27686_14_gram323_checked : box27686_14_gram323.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram319_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram323_run (by decide +kernel)

def box27686_14_gram319 : Tree 12 := .split 31 0xb7839283b3988793987391739731a94097409140632060525041527398715471a041503140313270974087a39143a07287a175a1a471a371537143717031 1 10 (148617386513093) box27686_14_gram320 box27686_14_gram323
private theorem box27686_14_gram319_checked : box27686_14_gram319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram315_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram319_run box27686_14_gram319_left_eq box27686_14_gram319_right_eq box27686_14_gram320_checked box27686_14_gram323_checked

def box27686_14_gram315 : Tree 12 := .split 0 0x0 1 7 (-102264373771162) box27686_14_gram316 box27686_14_gram319
private theorem box27686_14_gram315_checked : box27686_14_gram315.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram311_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram315_run box27686_14_gram315_left_eq box27686_14_gram315_right_eq box27686_14_gram316_checked box27686_14_gram319_checked

def box27686_14_gram311 : Tree 12 := .split 2 0x87a175a1 3 7 (-20791561235030) box27686_14_gram312 box27686_14_gram315
private theorem box27686_14_gram311_checked : box27686_14_gram311.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram301_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram311_run box27686_14_gram311_left_eq box27686_14_gram311_right_eq box27686_14_gram312_checked box27686_14_gram315_checked

def box27686_14_gram301 : Tree 12 := .split 8 0x9140a9419741954140319143a4714371 1 10 (137029133327610) box27686_14_gram302 box27686_14_gram311
theorem box27686_14_gram301_checked : box27686_14_gram301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram300_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram301_run box27686_14_gram301_left_eq box27686_14_gram301_right_eq box27686_14_gram302_checked box27686_14_gram311_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
