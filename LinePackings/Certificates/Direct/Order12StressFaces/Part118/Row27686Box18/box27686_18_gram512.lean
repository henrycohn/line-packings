module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_18_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram504_right.bind (run row27686Orientation.signs 3 0x9541547175a3))).map Grid.toRows)
private def box27686_18_gram512_run0 : Option (Grid 12) := box27686_18_gram512_run0Rows.map Grid.ofRows
private theorem box27686_18_gram512_run0_eq : (box27686_18_gram504_right.bind (run row27686Orientation.signs 3 0x9541547175a3)) = box27686_18_gram512_run0 := by decide +kernel

private theorem box27686_18_gram512_run : box27686_18_gram504_right.bind (run row27686Orientation.signs 3 0x9541547175a3) = box27686_18_gram512_run0 :=
  box27686_18_gram512_run0_eq

private def box27686_18_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram512_run0 0 0 1 7 (-94273769141535) false).map Grid.toRows)
private def box27686_18_gram512_left : Option (Grid 12) := box27686_18_gram512_leftRows.map Grid.ofRows
private theorem box27686_18_gram512_left_eq : splitChild? row27686Orientation.signs box27686_18_gram512_run0 0 0 1 7 (-94273769141535) false = box27686_18_gram512_left := by decide +kernel

private def box27686_18_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram512_run0 0 0 1 7 (-94273769141535) true).map Grid.toRows)
private def box27686_18_gram512_right : Option (Grid 12) := box27686_18_gram512_rightRows.map Grid.ofRows
private theorem box27686_18_gram512_right_eq : splitChild? row27686Orientation.signs box27686_18_gram512_run0 0 0 1 7 (-94273769141535) true = box27686_18_gram512_right := by decide +kernel

private def box27686_18_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram512_left.bind (run row27686Orientation.signs 6 0xa07392304031327043717031))).map Grid.toRows)
private def box27686_18_gram513_run0 : Option (Grid 12) := box27686_18_gram513_run0Rows.map Grid.ofRows
private theorem box27686_18_gram513_run0_eq : (box27686_18_gram512_left.bind (run row27686Orientation.signs 6 0xa07392304031327043717031)) = box27686_18_gram513_run0 := by decide +kernel

private theorem box27686_18_gram513_run : box27686_18_gram512_left.bind (run row27686Orientation.signs 6 0xa07392304031327043717031) = box27686_18_gram513_run0 :=
  box27686_18_gram513_run0_eq

private def box27686_18_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram513_run0 0 0 1 10 (176741728381699) false).map Grid.toRows)
private def box27686_18_gram513_left : Option (Grid 12) := box27686_18_gram513_leftRows.map Grid.ofRows
private theorem box27686_18_gram513_left_eq : splitChild? row27686Orientation.signs box27686_18_gram513_run0 0 0 1 10 (176741728381699) false = box27686_18_gram513_left := by decide +kernel

private def box27686_18_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram513_run0 0 0 1 10 (176741728381699) true).map Grid.toRows)
private def box27686_18_gram513_right : Option (Grid 12) := box27686_18_gram513_rightRows.map Grid.ofRows
private theorem box27686_18_gram513_right_eq : splitChild? row27686Orientation.signs box27686_18_gram513_run0 0 0 1 10 (176741728381699) true = box27686_18_gram513_right := by decide +kernel

private def box27686_18_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram513_left.bind (run row27686Orientation.signs 17 0xa94098408493a983a341a031984084a787a380a3807387a175a182a1a471a341a031))).map Grid.toRows)
private def box27686_18_gram514_run0 : Option (Grid 12) := box27686_18_gram514_run0Rows.map Grid.ofRows
private theorem box27686_18_gram514_run0_eq : (box27686_18_gram513_left.bind (run row27686Orientation.signs 17 0xa94098408493a983a341a031984084a787a380a3807387a175a182a1a471a341a031)) = box27686_18_gram514_run0 := by decide +kernel

private theorem box27686_18_gram514_run : box27686_18_gram513_left.bind (run row27686Orientation.signs 17 0xa94098408493a983a341a031984084a787a380a3807387a175a182a1a471a341a031) = box27686_18_gram514_run0 :=
  box27686_18_gram514_run0_eq

private def box27686_18_gram514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram514_run0 0 0 3 7 (4846927394696) false).map Grid.toRows)
private def box27686_18_gram514_left : Option (Grid 12) := box27686_18_gram514_leftRows.map Grid.ofRows
private theorem box27686_18_gram514_left_eq : splitChild? row27686Orientation.signs box27686_18_gram514_run0 0 0 3 7 (4846927394696) false = box27686_18_gram514_left := by decide +kernel

private def box27686_18_gram514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram514_run0 0 0 3 7 (4846927394696) true).map Grid.toRows)
private def box27686_18_gram514_right : Option (Grid 12) := box27686_18_gram514_rightRows.map Grid.ofRows
private theorem box27686_18_gram514_right_eq : splitChild? row27686Orientation.signs box27686_18_gram514_run0 0 0 3 7 (4846927394696) true = box27686_18_gram514_right := by decide +kernel

private def box27686_18_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram514_left.bind (run row27686Orientation.signs 4 0x984097a375a38471))).map Grid.toRows)
private def box27686_18_gram515_run0 : Option (Grid 12) := box27686_18_gram515_run0Rows.map Grid.ofRows
private theorem box27686_18_gram515_run0_eq : (box27686_18_gram514_left.bind (run row27686Orientation.signs 4 0x984097a375a38471)) = box27686_18_gram515_run0 := by decide +kernel

private theorem box27686_18_gram515_run : box27686_18_gram514_left.bind (run row27686Orientation.signs 4 0x984097a375a38471) = box27686_18_gram515_run0 :=
  box27686_18_gram515_run0_eq

private def box27686_18_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram515_run0 0 0 1 7 (-104790617349840) false).map Grid.toRows)
private def box27686_18_gram515_left : Option (Grid 12) := box27686_18_gram515_leftRows.map Grid.ofRows
private theorem box27686_18_gram515_left_eq : splitChild? row27686Orientation.signs box27686_18_gram515_run0 0 0 1 7 (-104790617349840) false = box27686_18_gram515_left := by decide +kernel

private def box27686_18_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram515_run0 0 0 1 7 (-104790617349840) true).map Grid.toRows)
private def box27686_18_gram515_right : Option (Grid 12) := box27686_18_gram515_rightRows.map Grid.ofRows
private theorem box27686_18_gram515_right_eq : splitChild? row27686Orientation.signs box27686_18_gram515_run0 0 0 1 7 (-104790617349840) true = box27686_18_gram515_right := by decide +kernel

private def box27686_18_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram515_left.bind (run row27686Orientation.signs 32 0x52b6b573b732b7a8b2a8b375b265b573b792ba3292a0b7a8b265ba83b573b7a8b3988793ba83b78398739740b39887a392a390a387939873a27382735273a073a34140313270a940974087a375a375a1a471a371537143717031))).map Grid.toRows)
private def box27686_18_gram516_run0 : Option (Grid 12) := box27686_18_gram516_run0Rows.map Grid.ofRows
private theorem box27686_18_gram516_run0_eq : (box27686_18_gram515_left.bind (run row27686Orientation.signs 32 0x52b6b573b732b7a8b2a8b375b265b573b792ba3292a0b7a8b265ba83b573b7a8b3988793ba83b78398739740b39887a392a390a387939873a27382735273a073a34140313270a940974087a375a375a1a471a371537143717031)) = box27686_18_gram516_run0 := by decide +kernel

private def box27686_18_gram516_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram516_run0.bind (run row27686Orientation.signs 13 0x52b6b573b732b7a8b2a8b375b265b573b792ba3292a0b7a8b265))).map Grid.toRows)
private def box27686_18_gram516_run32 : Option (Grid 12) := box27686_18_gram516_run32Rows.map Grid.ofRows
private theorem box27686_18_gram516_run32_eq : (box27686_18_gram516_run0.bind (run row27686Orientation.signs 13 0x52b6b573b732b7a8b2a8b375b265b573b792ba3292a0b7a8b265)) = box27686_18_gram516_run32 := by decide +kernel

private theorem box27686_18_gram516_run : box27686_18_gram515_left.bind (run row27686Orientation.signs 45 0x52b6b573b732b7a8b2a8b375b265b573b792ba3292a0b7a8b265ba83b573b7a8b3988793ba83b78398739740b39887a392a390a387939873a27382735273a073a34140313270a940974087a375a375a1a471a371537143717031) = box27686_18_gram516_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x52b6b573b732b7a8b2a8b375b265b573b792ba3292a0b7a8b265ba83b573b7a8b3988793ba83b78398739740b39887a392a390a387939873a27382735273a073a34140313270a940974087a375a375a1a471a371537143717031 box27686_18_gram516_run0_eq (box27686_18_gram516_run32_eq)

def box27686_18_gram516 : Tree 12 := .close 45 0x52b6b573b732b7a8b2a8b375b265b573b792ba3292a0b7a8b265ba83b573b7a8b3988793ba83b78398739740b39887a392a390a387939873a27382735273a073a34140313270a940974087a375a375a1a471a371537143717031
private theorem box27686_18_gram516_checked : box27686_18_gram516.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram515_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram516_run (by decide +kernel)

private def box27686_18_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram515_right.bind (run row27686Orientation.signs 32 0x529696a5a693a953956263525371a62192a032a063b996b8b3a8b39861a575a392a39573a273527321739671a621862132a0914086b961a59873a27382732173a653769263525371a34196a092a032a0a94097406320a67587a375a392a381a390a3a27352739173a0736052a4715371a341a031503132a0a94075a390a3a2735273a1735371a341a03140313270a94075a3a0735073a471a371537143717031))).map Grid.toRows)
private def box27686_18_gram517_run0 : Option (Grid 12) := box27686_18_gram517_run0Rows.map Grid.ofRows
private theorem box27686_18_gram517_run0_eq : (box27686_18_gram515_right.bind (run row27686Orientation.signs 32 0x529696a5a693a953956263525371a62192a032a063b996b8b3a8b39861a575a392a39573a273527321739671a621862132a0914086b961a59873a27382732173a653769263525371a34196a092a032a0a94097406320a67587a375a392a381a390a3a27352739173a0736052a4715371a341a031503132a0a94075a390a3a2735273a1735371a341a03140313270a94075a3a0735073a471a371537143717031)) = box27686_18_gram517_run0 := by decide +kernel

private def box27686_18_gram517_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram517_run0.bind (run row27686Orientation.signs 32 0x529696a5a693a953956263525371a62192a032a063b996b8b3a8b39861a575a392a39573a273527321739671a621862132a0914086b961a59873a27382732173a653769263525371a34196a092a032a0a94097406320a67587a375a392a381a3))).map Grid.toRows)
private def box27686_18_gram517_run32 : Option (Grid 12) := box27686_18_gram517_run32Rows.map Grid.ofRows
private theorem box27686_18_gram517_run32_eq : (box27686_18_gram517_run0.bind (run row27686Orientation.signs 32 0x529696a5a693a953956263525371a62192a032a063b996b8b3a8b39861a575a392a39573a273527321739671a621862132a0914086b961a59873a27382732173a653769263525371a34196a092a032a0a94097406320a67587a375a392a381a3)) = box27686_18_gram517_run32 := by decide +kernel

private def box27686_18_gram517_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram517_run32.bind (run row27686Orientation.signs 16 0x529696a5a693a953956263525371a62192a032a063b996b8b3a8b39861a575a3))).map Grid.toRows)
private def box27686_18_gram517_run64 : Option (Grid 12) := box27686_18_gram517_run64Rows.map Grid.ofRows
private theorem box27686_18_gram517_run64_eq : (box27686_18_gram517_run32.bind (run row27686Orientation.signs 16 0x529696a5a693a953956263525371a62192a032a063b996b8b3a8b39861a575a3)) = box27686_18_gram517_run64 := by decide +kernel

private theorem box27686_18_gram517_run : box27686_18_gram515_right.bind (run row27686Orientation.signs 80 0x529696a5a693a953956263525371a62192a032a063b996b8b3a8b39861a575a392a39573a273527321739671a621862132a0914086b961a59873a27382732173a653769263525371a34196a092a032a0a94097406320a67587a375a392a381a390a3a27352739173a0736052a4715371a341a031503132a0a94075a390a3a2735273a1735371a341a03140313270a94075a3a0735073a471a371537143717031) = box27686_18_gram517_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0x529696a5a693a953956263525371a62192a032a063b996b8b3a8b39861a575a392a39573a273527321739671a621862132a0914086b961a59873a27382732173a653769263525371a34196a092a032a0a94097406320a67587a375a392a381a390a3a27352739173a0736052a4715371a341a031503132a0a94075a390a3a2735273a1735371a341a03140313270a94075a3a0735073a471a371537143717031 box27686_18_gram517_run0_eq (run_from_eq row27686Orientation.signs 32 16 0x529696a5a693a953956263525371a62192a032a063b996b8b3a8b39861a575a392a39573a273527321739671a621862132a0914086b961a59873a27382732173a653769263525371a34196a092a032a0a94097406320a67587a375a392a381a3 box27686_18_gram517_run32_eq (box27686_18_gram517_run64_eq))

def box27686_18_gram517 : Tree 12 := .close 80 0x529696a5a693a953956263525371a62192a032a063b996b8b3a8b39861a575a392a39573a273527321739671a621862132a0914086b961a59873a27382732173a653769263525371a34196a092a032a0a94097406320a67587a375a392a381a390a3a27352739173a0736052a4715371a341a031503132a0a94075a390a3a2735273a1735371a341a03140313270a94075a3a0735073a471a371537143717031
private theorem box27686_18_gram517_checked : box27686_18_gram517.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram515_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram517_run (by decide +kernel)

def box27686_18_gram515 : Tree 12 := .split 4 0x984097a375a38471 1 7 (-104790617349840) box27686_18_gram516 box27686_18_gram517
private theorem box27686_18_gram515_checked : box27686_18_gram515.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram514_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram515_run box27686_18_gram515_left_eq box27686_18_gram515_right_eq box27686_18_gram516_checked box27686_18_gram517_checked

private def box27686_18_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram514_right.bind (run row27686Orientation.signs 3 0x984097a38493))).map Grid.toRows)
private def box27686_18_gram518_run0 : Option (Grid 12) := box27686_18_gram518_run0Rows.map Grid.ofRows
private theorem box27686_18_gram518_run0_eq : (box27686_18_gram514_right.bind (run row27686Orientation.signs 3 0x984097a38493)) = box27686_18_gram518_run0 := by decide +kernel

private theorem box27686_18_gram518_run : box27686_18_gram514_right.bind (run row27686Orientation.signs 3 0x984097a38493) = box27686_18_gram518_run0 :=
  box27686_18_gram518_run0_eq

private def box27686_18_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram518_run0 0 0 1 7 (-104790617349840) false).map Grid.toRows)
private def box27686_18_gram518_left : Option (Grid 12) := box27686_18_gram518_leftRows.map Grid.ofRows
private theorem box27686_18_gram518_left_eq : splitChild? row27686Orientation.signs box27686_18_gram518_run0 0 0 1 7 (-104790617349840) false = box27686_18_gram518_left := by decide +kernel

private def box27686_18_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram518_run0 0 0 1 7 (-104790617349840) true).map Grid.toRows)
private def box27686_18_gram518_right : Option (Grid 12) := box27686_18_gram518_rightRows.map Grid.ofRows
private theorem box27686_18_gram518_right_eq : splitChild? row27686Orientation.signs box27686_18_gram518_run0 0 0 1 7 (-104790617349840) true = box27686_18_gram518_right := by decide +kernel

private def box27686_18_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram518_left.bind (run row27686Orientation.signs 32 0xb753b562b732b2a8b39852b6b265b2a39873b573b3a2b792ba3292a09740b7a8b26590a38793ba83b5735273b7a8b39875a3ba83b78398735371a9409740b39875a390a3879398738273a0515031a940974087a392a390a3a983a273a34140313270a0735073a471537143717031))).map Grid.toRows)
private def box27686_18_gram519_run0 : Option (Grid 12) := box27686_18_gram519_run0Rows.map Grid.ofRows
private theorem box27686_18_gram519_run0_eq : (box27686_18_gram518_left.bind (run row27686Orientation.signs 32 0xb753b562b732b2a8b39852b6b265b2a39873b573b3a2b792ba3292a09740b7a8b26590a38793ba83b5735273b7a8b39875a3ba83b78398735371a9409740b39875a390a3879398738273a0515031a940974087a392a390a3a983a273a34140313270a0735073a471537143717031)) = box27686_18_gram519_run0 := by decide +kernel

private def box27686_18_gram519_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram519_run0.bind (run row27686Orientation.signs 23 0xb753b562b732b2a8b39852b6b265b2a39873b573b3a2b792ba3292a09740b7a8b26590a38793ba83b5735273b7a8))).map Grid.toRows)
private def box27686_18_gram519_run32 : Option (Grid 12) := box27686_18_gram519_run32Rows.map Grid.ofRows
private theorem box27686_18_gram519_run32_eq : (box27686_18_gram519_run0.bind (run row27686Orientation.signs 23 0xb753b562b732b2a8b39852b6b265b2a39873b573b3a2b792ba3292a09740b7a8b26590a38793ba83b5735273b7a8)) = box27686_18_gram519_run32 := by decide +kernel

private theorem box27686_18_gram519_run : box27686_18_gram518_left.bind (run row27686Orientation.signs 55 0xb753b562b732b2a8b39852b6b265b2a39873b573b3a2b792ba3292a09740b7a8b26590a38793ba83b5735273b7a8b39875a3ba83b78398735371a9409740b39875a390a3879398738273a0515031a940974087a392a390a3a983a273a34140313270a0735073a471537143717031) = box27686_18_gram519_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0xb753b562b732b2a8b39852b6b265b2a39873b573b3a2b792ba3292a09740b7a8b26590a38793ba83b5735273b7a8b39875a3ba83b78398735371a9409740b39875a390a3879398738273a0515031a940974087a392a390a3a983a273a34140313270a0735073a471537143717031 box27686_18_gram519_run0_eq (box27686_18_gram519_run32_eq)

def box27686_18_gram519 : Tree 12 := .close 55 0xb753b562b732b2a8b39852b6b265b2a39873b573b3a2b792ba3292a09740b7a8b26590a38793ba83b5735273b7a8b39875a3ba83b78398735371a9409740b39875a390a3879398738273a0515031a940974087a392a390a3a983a273a34140313270a0735073a471537143717031
private theorem box27686_18_gram519_checked : box27686_18_gram519.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram518_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram519_run (by decide +kernel)

private def box27686_18_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram518_right.bind (run row27686Orientation.signs 32 0x52b6b2a8ba93b573ba92b792ba32b375b265b573a2738273b792b265b5735273b79292a0a9409740b7a8b26575a3b5735273ba815371b7a8b39892a390a3b193ba83b783987332a0a94097409140b39875a390a39873a273917387a132a0a9409740b3a887a381a390a3a983a273a341a03140313270a94090a3a073a471a371537143717031))).map Grid.toRows)
private def box27686_18_gram520_run0 : Option (Grid 12) := box27686_18_gram520_run0Rows.map Grid.ofRows
private theorem box27686_18_gram520_run0_eq : (box27686_18_gram518_right.bind (run row27686Orientation.signs 32 0x52b6b2a8ba93b573ba92b792ba32b375b265b573a2738273b792b265b5735273b79292a0a9409740b7a8b26575a3b5735273ba815371b7a8b39892a390a3b193ba83b783987332a0a94097409140b39875a390a39873a273917387a132a0a9409740b3a887a381a390a3a983a273a341a03140313270a94090a3a073a471a371537143717031)) = box27686_18_gram520_run0 := by decide +kernel

private def box27686_18_gram520_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram520_run0.bind (run row27686Orientation.signs 32 0x52b6b2a8ba93b573ba92b792ba32b375b265b573a2738273b792b265b5735273b79292a0a9409740b7a8b26575a3b5735273ba815371b7a8b39892a390a3b193ba83b7839873))).map Grid.toRows)
private def box27686_18_gram520_run32 : Option (Grid 12) := box27686_18_gram520_run32Rows.map Grid.ofRows
private theorem box27686_18_gram520_run32_eq : (box27686_18_gram520_run0.bind (run row27686Orientation.signs 32 0x52b6b2a8ba93b573ba92b792ba32b375b265b573a2738273b792b265b5735273b79292a0a9409740b7a8b26575a3b5735273ba815371b7a8b39892a390a3b193ba83b7839873)) = box27686_18_gram520_run32 := by decide +kernel

private def box27686_18_gram520_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram520_run32.bind (run row27686Orientation.signs 3 0x52b6b2a8ba93))).map Grid.toRows)
private def box27686_18_gram520_run64 : Option (Grid 12) := box27686_18_gram520_run64Rows.map Grid.ofRows
private theorem box27686_18_gram520_run64_eq : (box27686_18_gram520_run32.bind (run row27686Orientation.signs 3 0x52b6b2a8ba93)) = box27686_18_gram520_run64 := by decide +kernel

private theorem box27686_18_gram520_run : box27686_18_gram518_right.bind (run row27686Orientation.signs 67 0x52b6b2a8ba93b573ba92b792ba32b375b265b573a2738273b792b265b5735273b79292a0a9409740b7a8b26575a3b5735273ba815371b7a8b39892a390a3b193ba83b783987332a0a94097409140b39875a390a39873a273917387a132a0a9409740b3a887a381a390a3a983a273a341a03140313270a94090a3a073a471a371537143717031) = box27686_18_gram520_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x52b6b2a8ba93b573ba92b792ba32b375b265b573a2738273b792b265b5735273b79292a0a9409740b7a8b26575a3b5735273ba815371b7a8b39892a390a3b193ba83b783987332a0a94097409140b39875a390a39873a273917387a132a0a9409740b3a887a381a390a3a983a273a341a03140313270a94090a3a073a471a371537143717031 box27686_18_gram520_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x52b6b2a8ba93b573ba92b792ba32b375b265b573a2738273b792b265b5735273b79292a0a9409740b7a8b26575a3b5735273ba815371b7a8b39892a390a3b193ba83b7839873 box27686_18_gram520_run32_eq (box27686_18_gram520_run64_eq))

def box27686_18_gram520 : Tree 12 := .close 67 0x52b6b2a8ba93b573ba92b792ba32b375b265b573a2738273b792b265b5735273b79292a0a9409740b7a8b26575a3b5735273ba815371b7a8b39892a390a3b193ba83b783987332a0a94097409140b39875a390a39873a273917387a132a0a9409740b3a887a381a390a3a983a273a341a03140313270a94090a3a073a471a371537143717031
private theorem box27686_18_gram520_checked : box27686_18_gram520.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram518_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram520_run (by decide +kernel)

def box27686_18_gram518 : Tree 12 := .split 3 0x984097a38493 1 7 (-104790617349840) box27686_18_gram519 box27686_18_gram520
private theorem box27686_18_gram518_checked : box27686_18_gram518.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram514_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram518_run box27686_18_gram518_left_eq box27686_18_gram518_right_eq box27686_18_gram519_checked box27686_18_gram520_checked

def box27686_18_gram514 : Tree 12 := .split 17 0xa94098408493a983a341a031984084a787a380a3807387a175a182a1a471a341a031 3 7 (4846927394696) box27686_18_gram515 box27686_18_gram518
private theorem box27686_18_gram514_checked : box27686_18_gram514.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram513_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram514_run box27686_18_gram514_left_eq box27686_18_gram514_right_eq box27686_18_gram515_checked box27686_18_gram518_checked

private def box27686_18_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram513_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_18_gram521_run0 : Option (Grid 12) := box27686_18_gram521_run0Rows.map Grid.ofRows
private theorem box27686_18_gram521_run0_eq : (box27686_18_gram513_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_18_gram521_run0 := by decide +kernel

private theorem box27686_18_gram521_run : box27686_18_gram513_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_18_gram521_run0 :=
  box27686_18_gram521_run0_eq

def box27686_18_gram521 : Tree 12 := .close 1 0xa031
private theorem box27686_18_gram521_checked : box27686_18_gram521.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram513_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram521_run (by decide +kernel)

def box27686_18_gram513 : Tree 12 := .split 6 0xa07392304031327043717031 1 10 (176741728381699) box27686_18_gram514 box27686_18_gram521
private theorem box27686_18_gram513_checked : box27686_18_gram513.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram512_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram513_run box27686_18_gram513_left_eq box27686_18_gram513_right_eq box27686_18_gram514_checked box27686_18_gram521_checked

private def box27686_18_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram512_right.bind (run row27686Orientation.signs 32 0x75a371a3a273a471a341a031403132a0a273a173a073a47153714371703132a0a94071a390a3a341a0314031a9409283a2738273a173a07387a1a4714371a341a931a03170314031327087a371a3a173a471a37143717031))).map Grid.toRows)
private def box27686_18_gram522_run0 : Option (Grid 12) := box27686_18_gram522_run0Rows.map Grid.ofRows
private theorem box27686_18_gram522_run0_eq : (box27686_18_gram512_right.bind (run row27686Orientation.signs 32 0x75a371a3a273a471a341a031403132a0a273a173a073a47153714371703132a0a94071a390a3a341a0314031a9409283a2738273a173a07387a1a4714371a341a931a03170314031327087a371a3a173a471a37143717031)) = box27686_18_gram522_run0 := by decide +kernel

private def box27686_18_gram522_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram522_run0.bind (run row27686Orientation.signs 12 0x75a371a3a273a471a341a031403132a0a273a173a073a471))).map Grid.toRows)
private def box27686_18_gram522_run32 : Option (Grid 12) := box27686_18_gram522_run32Rows.map Grid.ofRows
private theorem box27686_18_gram522_run32_eq : (box27686_18_gram522_run0.bind (run row27686Orientation.signs 12 0x75a371a3a273a471a341a031403132a0a273a173a073a471)) = box27686_18_gram522_run32 := by decide +kernel

private theorem box27686_18_gram522_run : box27686_18_gram512_right.bind (run row27686Orientation.signs 44 0x75a371a3a273a471a341a031403132a0a273a173a073a47153714371703132a0a94071a390a3a341a0314031a9409283a2738273a173a07387a1a4714371a341a931a03170314031327087a371a3a173a471a37143717031) = box27686_18_gram522_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x75a371a3a273a471a341a031403132a0a273a173a073a47153714371703132a0a94071a390a3a341a0314031a9409283a2738273a173a07387a1a4714371a341a931a03170314031327087a371a3a173a471a37143717031 box27686_18_gram522_run0_eq (box27686_18_gram522_run32_eq)

private def box27686_18_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram522_run32 0 0 3 7 (4846927394696) false).map Grid.toRows)
private def box27686_18_gram522_left : Option (Grid 12) := box27686_18_gram522_leftRows.map Grid.ofRows
private theorem box27686_18_gram522_left_eq : splitChild? row27686Orientation.signs box27686_18_gram522_run32 0 0 3 7 (4846927394696) false = box27686_18_gram522_left := by decide +kernel

private def box27686_18_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram522_run32 0 0 3 7 (4846927394696) true).map Grid.toRows)
private def box27686_18_gram522_right : Option (Grid 12) := box27686_18_gram522_rightRows.map Grid.ofRows
private theorem box27686_18_gram522_right_eq : splitChild? row27686Orientation.signs box27686_18_gram522_run32 0 0 3 7 (4846927394696) true = box27686_18_gram522_right := by decide +kernel

private def box27686_18_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram522_left.bind (run row27686Orientation.signs 32 0x9453956296525471537143719261962192a0a9409540914043a795b6529696a561a5a67595a375a392a371a321a390a350a3a693b573a2735273a1732173a073a6539543914395626352a471547163715371a341a0315031403196a092a032a0a940632043a7a675b79497a375a392a352a371a390a3b783a2735273a173a073605287a1a471a37153714371a03170315031403132a0a94081a787a375a371a390a350a3a2735273a173a07353714371703132a0))).map Grid.toRows)
private def box27686_18_gram523_run0 : Option (Grid 12) := box27686_18_gram523_run0Rows.map Grid.ofRows
private theorem box27686_18_gram523_run0_eq : (box27686_18_gram522_left.bind (run row27686Orientation.signs 32 0x9453956296525471537143719261962192a0a9409540914043a795b6529696a561a5a67595a375a392a371a321a390a350a3a693b573a2735273a1732173a073a6539543914395626352a471547163715371a341a0315031403196a092a032a0a940632043a7a675b79497a375a392a352a371a390a3b783a2735273a173a073605287a1a471a37153714371a03170315031403132a0a94081a787a375a371a390a350a3a2735273a173a07353714371703132a0)) = box27686_18_gram523_run0 := by decide +kernel

private def box27686_18_gram523_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram523_run0.bind (run row27686Orientation.signs 32 0x9453956296525471537143719261962192a0a9409540914043a795b6529696a561a5a67595a375a392a371a321a390a350a3a693b573a2735273a1732173a073a6539543914395626352a471547163715371a341a0315031403196a092a032a0a940632043a7a675b79497a375a392a352a371a3))).map Grid.toRows)
private def box27686_18_gram523_run32 : Option (Grid 12) := box27686_18_gram523_run32Rows.map Grid.ofRows
private theorem box27686_18_gram523_run32_eq : (box27686_18_gram523_run0.bind (run row27686Orientation.signs 32 0x9453956296525471537143719261962192a0a9409540914043a795b6529696a561a5a67595a375a392a371a321a390a350a3a693b573a2735273a1732173a073a6539543914395626352a471547163715371a341a0315031403196a092a032a0a940632043a7a675b79497a375a392a352a371a3)) = box27686_18_gram523_run32 := by decide +kernel

private def box27686_18_gram523_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram523_run32.bind (run row27686Orientation.signs 26 0x9453956296525471537143719261962192a0a9409540914043a795b6529696a561a5a67595a375a392a371a321a390a350a3a693))).map Grid.toRows)
private def box27686_18_gram523_run64 : Option (Grid 12) := box27686_18_gram523_run64Rows.map Grid.ofRows
private theorem box27686_18_gram523_run64_eq : (box27686_18_gram523_run32.bind (run row27686Orientation.signs 26 0x9453956296525471537143719261962192a0a9409540914043a795b6529696a561a5a67595a375a392a371a321a390a350a3a693)) = box27686_18_gram523_run64 := by decide +kernel

private theorem box27686_18_gram523_run : box27686_18_gram522_left.bind (run row27686Orientation.signs 90 0x9453956296525471537143719261962192a0a9409540914043a795b6529696a561a5a67595a375a392a371a321a390a350a3a693b573a2735273a1732173a073a6539543914395626352a471547163715371a341a0315031403196a092a032a0a940632043a7a675b79497a375a392a352a371a390a3b783a2735273a173a073605287a1a471a37153714371a03170315031403132a0a94081a787a375a371a390a350a3a2735273a173a07353714371703132a0) = box27686_18_gram523_run64 :=
  run_from_eq row27686Orientation.signs 32 58 0x9453956296525471537143719261962192a0a9409540914043a795b6529696a561a5a67595a375a392a371a321a390a350a3a693b573a2735273a1732173a073a6539543914395626352a471547163715371a341a0315031403196a092a032a0a940632043a7a675b79497a375a392a352a371a390a3b783a2735273a173a073605287a1a471a37153714371a03170315031403132a0a94081a787a375a371a390a350a3a2735273a173a07353714371703132a0 box27686_18_gram523_run0_eq (run_from_eq row27686Orientation.signs 32 26 0x9453956296525471537143719261962192a0a9409540914043a795b6529696a561a5a67595a375a392a371a321a390a350a3a693b573a2735273a1732173a073a6539543914395626352a471547163715371a341a0315031403196a092a032a0a940632043a7a675b79497a375a392a352a371a3 box27686_18_gram523_run32_eq (box27686_18_gram523_run64_eq))

def box27686_18_gram523 : Tree 12 := .close 90 0x9453956296525471537143719261962192a0a9409540914043a795b6529696a561a5a67595a375a392a371a321a390a350a3a693b573a2735273a1732173a073a6539543914395626352a471547163715371a341a0315031403196a092a032a0a940632043a7a675b79497a375a392a352a371a390a3b783a2735273a173a073605287a1a471a37153714371a03170315031403132a0a94081a787a375a371a390a350a3a2735273a173a07353714371703132a0
private theorem box27686_18_gram523_checked : box27686_18_gram523.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram522_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram523_run (by decide +kernel)

private def box27686_18_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram522_right.bind (run row27686Orientation.signs 32 0x61a5a62161a592a321a38273a62132a061a521a3a27352732173a62192a032a0a94061a5a67597a375a321a390a38493a2735371a031a62132a0a940984061a5a67575a381a321a390a38493a2732173a4715371a341a0314031a62132a0a940984043a761a5a67587a375a371a321a390a38493a273a1732173a0738073a653635287a1a47153714371a341a0317031403132a0a940984043a775a381a371a390a380a38493a2735273a0736372a47184715371a341a031403132a043a775a3a273a173a073703132a0))).map Grid.toRows)
private def box27686_18_gram524_run0 : Option (Grid 12) := box27686_18_gram524_run0Rows.map Grid.ofRows
private theorem box27686_18_gram524_run0_eq : (box27686_18_gram522_right.bind (run row27686Orientation.signs 32 0x61a5a62161a592a321a38273a62132a061a521a3a27352732173a62192a032a0a94061a5a67597a375a321a390a38493a2735371a031a62132a0a940984061a5a67575a381a321a390a38493a2732173a4715371a341a0314031a62132a0a940984043a761a5a67587a375a371a321a390a38493a273a1732173a0738073a653635287a1a47153714371a341a0317031403132a0a940984043a775a381a371a390a380a38493a2735273a0736372a47184715371a341a031403132a043a775a3a273a173a073703132a0)) = box27686_18_gram524_run0 := by decide +kernel

private def box27686_18_gram524_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram524_run0.bind (run row27686Orientation.signs 32 0x61a5a62161a592a321a38273a62132a061a521a3a27352732173a62192a032a0a94061a5a67597a375a321a390a38493a2735371a031a62132a0a940984061a5a67575a381a321a390a38493a2732173a4715371a341a0314031a62132a0a940984043a761a5a67587a375a371a321a390a38493a273a1732173a0738073a653635287a1a47153714371))).map Grid.toRows)
private def box27686_18_gram524_run32 : Option (Grid 12) := box27686_18_gram524_run32Rows.map Grid.ofRows
private theorem box27686_18_gram524_run32_eq : (box27686_18_gram524_run0.bind (run row27686Orientation.signs 32 0x61a5a62161a592a321a38273a62132a061a521a3a27352732173a62192a032a0a94061a5a67597a375a321a390a38493a2735371a031a62132a0a940984061a5a67575a381a321a390a38493a2732173a4715371a341a0314031a62132a0a940984043a761a5a67587a375a371a321a390a38493a273a1732173a0738073a653635287a1a47153714371)) = box27686_18_gram524_run32 := by decide +kernel

private def box27686_18_gram524_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram524_run32.bind (run row27686Orientation.signs 32 0x61a5a62161a592a321a38273a62132a061a521a3a27352732173a62192a032a0a94061a5a67597a375a321a390a38493a2735371a031a62132a0a940984061a5a67575a381a321a390a3))).map Grid.toRows)
private def box27686_18_gram524_run64 : Option (Grid 12) := box27686_18_gram524_run64Rows.map Grid.ofRows
private theorem box27686_18_gram524_run64_eq : (box27686_18_gram524_run32.bind (run row27686Orientation.signs 32 0x61a5a62161a592a321a38273a62132a061a521a3a27352732173a62192a032a0a94061a5a67597a375a321a390a38493a2735371a031a62132a0a940984061a5a67575a381a321a390a3)) = box27686_18_gram524_run64 := by decide +kernel

private def box27686_18_gram524_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram524_run64.bind (run row27686Orientation.signs 5 0x61a5a62161a592a321a3))).map Grid.toRows)
private def box27686_18_gram524_run96 : Option (Grid 12) := box27686_18_gram524_run96Rows.map Grid.ofRows
private theorem box27686_18_gram524_run96_eq : (box27686_18_gram524_run64.bind (run row27686Orientation.signs 5 0x61a5a62161a592a321a3)) = box27686_18_gram524_run96 := by decide +kernel

private theorem box27686_18_gram524_run : box27686_18_gram522_right.bind (run row27686Orientation.signs 101 0x61a5a62161a592a321a38273a62132a061a521a3a27352732173a62192a032a0a94061a5a67597a375a321a390a38493a2735371a031a62132a0a940984061a5a67575a381a321a390a38493a2732173a4715371a341a0314031a62132a0a940984043a761a5a67587a375a371a321a390a38493a273a1732173a0738073a653635287a1a47153714371a341a0317031403132a0a940984043a775a381a371a390a380a38493a2735273a0736372a47184715371a341a031403132a043a775a3a273a173a073703132a0) = box27686_18_gram524_run96 :=
  run_from_eq row27686Orientation.signs 32 69 0x61a5a62161a592a321a38273a62132a061a521a3a27352732173a62192a032a0a94061a5a67597a375a321a390a38493a2735371a031a62132a0a940984061a5a67575a381a321a390a38493a2732173a4715371a341a0314031a62132a0a940984043a761a5a67587a375a371a321a390a38493a273a1732173a0738073a653635287a1a47153714371a341a0317031403132a0a940984043a775a381a371a390a380a38493a2735273a0736372a47184715371a341a031403132a043a775a3a273a173a073703132a0 box27686_18_gram524_run0_eq (run_from_eq row27686Orientation.signs 32 37 0x61a5a62161a592a321a38273a62132a061a521a3a27352732173a62192a032a0a94061a5a67597a375a321a390a38493a2735371a031a62132a0a940984061a5a67575a381a321a390a38493a2732173a4715371a341a0314031a62132a0a940984043a761a5a67587a375a371a321a390a38493a273a1732173a0738073a653635287a1a47153714371 box27686_18_gram524_run32_eq (run_from_eq row27686Orientation.signs 32 5 0x61a5a62161a592a321a38273a62132a061a521a3a27352732173a62192a032a0a94061a5a67597a375a321a390a38493a2735371a031a62132a0a940984061a5a67575a381a321a390a3 box27686_18_gram524_run64_eq (box27686_18_gram524_run96_eq)))

private def box27686_18_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram524_run96 0 0 1 7 (-84183101179568) false).map Grid.toRows)
private def box27686_18_gram524_left : Option (Grid 12) := box27686_18_gram524_leftRows.map Grid.ofRows
private theorem box27686_18_gram524_left_eq : splitChild? row27686Orientation.signs box27686_18_gram524_run96 0 0 1 7 (-84183101179568) false = box27686_18_gram524_left := by decide +kernel

private def box27686_18_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram524_run96 0 0 1 7 (-84183101179568) true).map Grid.toRows)
private def box27686_18_gram524_right : Option (Grid 12) := box27686_18_gram524_rightRows.map Grid.ofRows
private theorem box27686_18_gram524_right_eq : splitChild? row27686Orientation.signs box27686_18_gram524_run96 0 0 1 7 (-84183101179568) true = box27686_18_gram524_right := by decide +kernel

private def box27686_18_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram524_left.bind (run row27686Orientation.signs 32 0x9754549397539562967154715371762192a0a9409740914096b843a761a5a67597a375a392a390a39873a2735273217391437692a4715371a341a0314031a621862132a0a9409840974043a761a5a67575a3a1732173a073a4718471537143717031a621))).map Grid.toRows)
private def box27686_18_gram525_run0 : Option (Grid 12) := box27686_18_gram525_run0Rows.map Grid.ofRows
private theorem box27686_18_gram525_run0_eq : (box27686_18_gram524_left.bind (run row27686Orientation.signs 32 0x9754549397539562967154715371762192a0a9409740914096b843a761a5a67597a375a392a390a39873a2735273217391437692a4715371a341a0314031a621862132a0a9409840974043a761a5a67575a3a1732173a073a4718471537143717031a621)) = box27686_18_gram525_run0 := by decide +kernel

private def box27686_18_gram525_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram525_run0.bind (run row27686Orientation.signs 18 0x9754549397539562967154715371762192a0a9409740914096b843a761a5a67597a375a3))).map Grid.toRows)
private def box27686_18_gram525_run32 : Option (Grid 12) := box27686_18_gram525_run32Rows.map Grid.ofRows
private theorem box27686_18_gram525_run32_eq : (box27686_18_gram525_run0.bind (run row27686Orientation.signs 18 0x9754549397539562967154715371762192a0a9409740914096b843a761a5a67597a375a3)) = box27686_18_gram525_run32 := by decide +kernel

private theorem box27686_18_gram525_run : box27686_18_gram524_left.bind (run row27686Orientation.signs 50 0x9754549397539562967154715371762192a0a9409740914096b843a761a5a67597a375a392a390a39873a2735273217391437692a4715371a341a0314031a621862132a0a9409840974043a761a5a67575a3a1732173a073a4718471537143717031a621) = box27686_18_gram525_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x9754549397539562967154715371762192a0a9409740914096b843a761a5a67597a375a392a390a39873a2735273217391437692a4715371a341a0314031a621862132a0a9409840974043a761a5a67575a3a1732173a073a4718471537143717031a621 box27686_18_gram525_run0_eq (box27686_18_gram525_run32_eq)

def box27686_18_gram525 : Tree 12 := .close 50 0x9754549397539562967154715371762192a0a9409740914096b843a761a5a67597a375a392a390a39873a2735273217391437692a4715371a341a0314031a621862132a0a9409840974043a761a5a67575a3a1732173a073a4718471537143717031a621
private theorem box27686_18_gram525_checked : box27686_18_gram525.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram524_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram525_run (by decide +kernel)

private def box27686_18_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram524_right.bind (run row27686Orientation.signs 32 0x95609540961060a996b898b661a5a67575a390a350a3a693a173a073914395629652635260527632967153714371a341a0317031503186217621632192a032a0a94098409740954084a743a781a761a5a67597a387a375a352a371a321a390a380a350a3a2735273a1732173a0738073507391437692956287a1a47184715471a371537143717031a621))).map Grid.toRows)
private def box27686_18_gram526_run0 : Option (Grid 12) := box27686_18_gram526_run0Rows.map Grid.ofRows
private theorem box27686_18_gram526_run0_eq : (box27686_18_gram524_right.bind (run row27686Orientation.signs 32 0x95609540961060a996b898b661a5a67575a390a350a3a693a173a073914395629652635260527632967153714371a341a0317031503186217621632192a032a0a94098409740954084a743a781a761a5a67597a387a375a352a371a321a390a380a350a3a2735273a1732173a0738073507391437692956287a1a47184715471a371537143717031a621)) = box27686_18_gram526_run0 := by decide +kernel

private def box27686_18_gram526_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram526_run0.bind (run row27686Orientation.signs 32 0x95609540961060a996b898b661a5a67575a390a350a3a693a173a073914395629652635260527632967153714371a341a0317031503186217621632192a032a0a94098409740954084a7))).map Grid.toRows)
private def box27686_18_gram526_run32 : Option (Grid 12) := box27686_18_gram526_run32Rows.map Grid.ofRows
private theorem box27686_18_gram526_run32_eq : (box27686_18_gram526_run0.bind (run row27686Orientation.signs 32 0x95609540961060a996b898b661a5a67575a390a350a3a693a173a073914395629652635260527632967153714371a341a0317031503186217621632192a032a0a94098409740954084a7)) = box27686_18_gram526_run32 := by decide +kernel

private def box27686_18_gram526_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram526_run32.bind (run row27686Orientation.signs 5 0x95609540961060a996b8))).map Grid.toRows)
private def box27686_18_gram526_run64 : Option (Grid 12) := box27686_18_gram526_run64Rows.map Grid.ofRows
private theorem box27686_18_gram526_run64_eq : (box27686_18_gram526_run32.bind (run row27686Orientation.signs 5 0x95609540961060a996b8)) = box27686_18_gram526_run64 := by decide +kernel

private theorem box27686_18_gram526_run : box27686_18_gram524_right.bind (run row27686Orientation.signs 69 0x95609540961060a996b898b661a5a67575a390a350a3a693a173a073914395629652635260527632967153714371a341a0317031503186217621632192a032a0a94098409740954084a743a781a761a5a67597a387a375a352a371a321a390a380a350a3a2735273a1732173a0738073507391437692956287a1a47184715471a371537143717031a621) = box27686_18_gram526_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x95609540961060a996b898b661a5a67575a390a350a3a693a173a073914395629652635260527632967153714371a341a0317031503186217621632192a032a0a94098409740954084a743a781a761a5a67597a387a375a352a371a321a390a380a350a3a2735273a1732173a0738073507391437692956287a1a47184715471a371537143717031a621 box27686_18_gram526_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x95609540961060a996b898b661a5a67575a390a350a3a693a173a073914395629652635260527632967153714371a341a0317031503186217621632192a032a0a94098409740954084a7 box27686_18_gram526_run32_eq (box27686_18_gram526_run64_eq))

def box27686_18_gram526 : Tree 12 := .close 69 0x95609540961060a996b898b661a5a67575a390a350a3a693a173a073914395629652635260527632967153714371a341a0317031503186217621632192a032a0a94098409740954084a743a781a761a5a67597a387a375a352a371a321a390a380a350a3a2735273a1732173a0738073507391437692956287a1a47184715471a371537143717031a621
private theorem box27686_18_gram526_checked : box27686_18_gram526.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram524_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram526_run (by decide +kernel)

def box27686_18_gram524 : Tree 12 := .split 101 0x61a5a62161a592a321a38273a62132a061a521a3a27352732173a62192a032a0a94061a5a67597a375a321a390a38493a2735371a031a62132a0a940984061a5a67575a381a321a390a38493a2732173a4715371a341a0314031a62132a0a940984043a761a5a67587a375a371a321a390a38493a273a1732173a0738073a653635287a1a47153714371a341a0317031403132a0a940984043a775a381a371a390a380a38493a2735273a0736372a47184715371a341a031403132a043a775a3a273a173a073703132a0 1 7 (-84183101179568) box27686_18_gram525 box27686_18_gram526
private theorem box27686_18_gram524_checked : box27686_18_gram524.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram522_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram524_run box27686_18_gram524_left_eq box27686_18_gram524_right_eq box27686_18_gram525_checked box27686_18_gram526_checked

def box27686_18_gram522 : Tree 12 := .split 44 0x75a371a3a273a471a341a031403132a0a273a173a073a47153714371703132a0a94071a390a3a341a0314031a9409283a2738273a173a07387a1a4714371a341a931a03170314031327087a371a3a173a471a37143717031 3 7 (4846927394696) box27686_18_gram523 box27686_18_gram524
private theorem box27686_18_gram522_checked : box27686_18_gram522.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram512_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram522_run box27686_18_gram522_left_eq box27686_18_gram522_right_eq box27686_18_gram523_checked box27686_18_gram524_checked

def box27686_18_gram512 : Tree 12 := .split 3 0x9541547175a3 1 7 (-94273769141535) box27686_18_gram513 box27686_18_gram522
theorem box27686_18_gram512_checked : box27686_18_gram512.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram504_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram512_run box27686_18_gram512_left_eq box27686_18_gram512_right_eq box27686_18_gram513_checked box27686_18_gram522_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
