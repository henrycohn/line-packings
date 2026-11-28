module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram474_right.bind (run row27686Orientation.signs 3 0x9541547175a3))).map Grid.toRows)
private def box27686_17_gram482_run0 : Option (Grid 12) := box27686_17_gram482_run0Rows.map Grid.ofRows
private theorem box27686_17_gram482_run0_eq : (box27686_17_gram474_right.bind (run row27686Orientation.signs 3 0x9541547175a3)) = box27686_17_gram482_run0 := by decide +kernel

private theorem box27686_17_gram482_run : box27686_17_gram474_right.bind (run row27686Orientation.signs 3 0x9541547175a3) = box27686_17_gram482_run0 :=
  box27686_17_gram482_run0_eq

private def box27686_17_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram482_run0 0 0 1 7 (-93053471411612) false).map Grid.toRows)
private def box27686_17_gram482_left : Option (Grid 12) := box27686_17_gram482_leftRows.map Grid.ofRows
private theorem box27686_17_gram482_left_eq : splitChild? row27686Orientation.signs box27686_17_gram482_run0 0 0 1 7 (-93053471411612) false = box27686_17_gram482_left := by decide +kernel

private def box27686_17_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram482_run0 0 0 1 7 (-93053471411612) true).map Grid.toRows)
private def box27686_17_gram482_right : Option (Grid 12) := box27686_17_gram482_rightRows.map Grid.ofRows
private theorem box27686_17_gram482_right_eq : splitChild? row27686Orientation.signs box27686_17_gram482_run0 0 0 1 7 (-93053471411612) true = box27686_17_gram482_right := by decide +kernel

private def box27686_17_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram482_left.bind (run row27686Orientation.signs 7 0x9230974140313270914343717031))).map Grid.toRows)
private def box27686_17_gram483_run0 : Option (Grid 12) := box27686_17_gram483_run0Rows.map Grid.ofRows
private theorem box27686_17_gram483_run0_eq : (box27686_17_gram482_left.bind (run row27686Orientation.signs 7 0x9230974140313270914343717031)) = box27686_17_gram483_run0 := by decide +kernel

private theorem box27686_17_gram483_run : box27686_17_gram482_left.bind (run row27686Orientation.signs 7 0x9230974140313270914343717031) = box27686_17_gram483_run0 :=
  box27686_17_gram483_run0_eq

private def box27686_17_gram483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram483_run0 0 0 1 10 (176941017136010) false).map Grid.toRows)
private def box27686_17_gram483_left : Option (Grid 12) := box27686_17_gram483_leftRows.map Grid.ofRows
private theorem box27686_17_gram483_left_eq : splitChild? row27686Orientation.signs box27686_17_gram483_run0 0 0 1 10 (176941017136010) false = box27686_17_gram483_left := by decide +kernel

private def box27686_17_gram483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram483_run0 0 0 1 10 (176941017136010) true).map Grid.toRows)
private def box27686_17_gram483_right : Option (Grid 12) := box27686_17_gram483_rightRows.map Grid.ofRows
private theorem box27686_17_gram483_right_eq : splitChild? row27686Orientation.signs box27686_17_gram483_run0 0 0 1 10 (176941017136010) true = box27686_17_gram483_right := by decide +kernel

private def box27686_17_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram483_left.bind (run row27686Orientation.signs 10 0xa983a341984084a787a380a3807387a1a471a031))).map Grid.toRows)
private def box27686_17_gram484_run0 : Option (Grid 12) := box27686_17_gram484_run0Rows.map Grid.ofRows
private theorem box27686_17_gram484_run0_eq : (box27686_17_gram483_left.bind (run row27686Orientation.signs 10 0xa983a341984084a787a380a3807387a1a471a031)) = box27686_17_gram484_run0 := by decide +kernel

private theorem box27686_17_gram484_run : box27686_17_gram483_left.bind (run row27686Orientation.signs 10 0xa983a341984084a787a380a3807387a1a471a031) = box27686_17_gram484_run0 :=
  box27686_17_gram484_run0_eq

private def box27686_17_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram484_run0 0 0 3 7 (4418503317507) false).map Grid.toRows)
private def box27686_17_gram484_left : Option (Grid 12) := box27686_17_gram484_leftRows.map Grid.ofRows
private theorem box27686_17_gram484_left_eq : splitChild? row27686Orientation.signs box27686_17_gram484_run0 0 0 3 7 (4418503317507) false = box27686_17_gram484_left := by decide +kernel

private def box27686_17_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram484_run0 0 0 3 7 (4418503317507) true).map Grid.toRows)
private def box27686_17_gram484_right : Option (Grid 12) := box27686_17_gram484_rightRows.map Grid.ofRows
private theorem box27686_17_gram484_right_eq : splitChild? row27686Orientation.signs box27686_17_gram484_run0 0 0 3 7 (4418503317507) true = box27686_17_gram484_right := by decide +kernel

private def box27686_17_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram484_left.bind (run row27686Orientation.signs 8 0xa940a983a0734031984075a384934371))).map Grid.toRows)
private def box27686_17_gram485_run0 : Option (Grid 12) := box27686_17_gram485_run0Rows.map Grid.ofRows
private theorem box27686_17_gram485_run0_eq : (box27686_17_gram484_left.bind (run row27686Orientation.signs 8 0xa940a983a0734031984075a384934371)) = box27686_17_gram485_run0 := by decide +kernel

private theorem box27686_17_gram485_run : box27686_17_gram484_left.bind (run row27686Orientation.signs 8 0xa940a983a0734031984075a384934371) = box27686_17_gram485_run0 :=
  box27686_17_gram485_run0_eq

private def box27686_17_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram485_run0 0 0 1 7 (-103998431827956) false).map Grid.toRows)
private def box27686_17_gram485_left : Option (Grid 12) := box27686_17_gram485_leftRows.map Grid.ofRows
private theorem box27686_17_gram485_left_eq : splitChild? row27686Orientation.signs box27686_17_gram485_run0 0 0 1 7 (-103998431827956) false = box27686_17_gram485_left := by decide +kernel

private def box27686_17_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram485_run0 0 0 1 7 (-103998431827956) true).map Grid.toRows)
private def box27686_17_gram485_right : Option (Grid 12) := box27686_17_gram485_rightRows.map Grid.ofRows
private theorem box27686_17_gram485_right_eq : splitChild? row27686Orientation.signs box27686_17_gram485_run0 0 0 1 7 (-103998431827956) true = box27686_17_gram485_right := by decide +kernel

private def box27686_17_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram485_left.bind (run row27686Orientation.signs 32 0xb793b753b562b2a852b6b375b265ba93b793b573b792a9b8b7a8b2a8b375b265b573b792ba3292a0a940b7a8b26590a3ba83b573a940b7a8b3988793ba83b783978398738273527382a1a05150319740b39887a375a392a390a38793a9839873a2735371a34140313270a9409840974087a390a3a073507375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_17_gram486_run0 : Option (Grid 12) := box27686_17_gram486_run0Rows.map Grid.ofRows
private theorem box27686_17_gram486_run0_eq : (box27686_17_gram485_left.bind (run row27686Orientation.signs 32 0xb793b753b562b2a852b6b375b265ba93b793b573b792a9b8b7a8b2a8b375b265b573b792ba3292a0a940b7a8b26590a3ba83b573a940b7a8b3988793ba83b783978398738273527382a1a05150319740b39887a375a392a390a38793a9839873a2735371a34140313270a9409840974087a390a3a073507375a1a4718471a37143717031)) = box27686_17_gram486_run0 := by decide +kernel

private def box27686_17_gram486_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram486_run0.bind (run row27686Orientation.signs 32 0xb793b753b562b2a852b6b375b265ba93b793b573b792a9b8b7a8b2a8b375b265b573b792ba3292a0a940b7a8b26590a3ba83b573a940b7a8b3988793ba83b78397839873))).map Grid.toRows)
private def box27686_17_gram486_run32 : Option (Grid 12) := box27686_17_gram486_run32Rows.map Grid.ofRows
private theorem box27686_17_gram486_run32_eq : (box27686_17_gram486_run0.bind (run row27686Orientation.signs 32 0xb793b753b562b2a852b6b375b265ba93b793b573b792a9b8b7a8b2a8b375b265b573b792ba3292a0a940b7a8b26590a3ba83b573a940b7a8b3988793ba83b78397839873)) = box27686_17_gram486_run32 := by decide +kernel

private def box27686_17_gram486_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram486_run32.bind (run row27686Orientation.signs 2 0xb793b753))).map Grid.toRows)
private def box27686_17_gram486_run64 : Option (Grid 12) := box27686_17_gram486_run64Rows.map Grid.ofRows
private theorem box27686_17_gram486_run64_eq : (box27686_17_gram486_run32.bind (run row27686Orientation.signs 2 0xb793b753)) = box27686_17_gram486_run64 := by decide +kernel

private theorem box27686_17_gram486_run : box27686_17_gram485_left.bind (run row27686Orientation.signs 66 0xb793b753b562b2a852b6b375b265ba93b793b573b792a9b8b7a8b2a8b375b265b573b792ba3292a0a940b7a8b26590a3ba83b573a940b7a8b3988793ba83b783978398738273527382a1a05150319740b39887a375a392a390a38793a9839873a2735371a34140313270a9409840974087a390a3a073507375a1a4718471a37143717031) = box27686_17_gram486_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0xb793b753b562b2a852b6b375b265ba93b793b573b792a9b8b7a8b2a8b375b265b573b792ba3292a0a940b7a8b26590a3ba83b573a940b7a8b3988793ba83b783978398738273527382a1a05150319740b39887a375a392a390a38793a9839873a2735371a34140313270a9409840974087a390a3a073507375a1a4718471a37143717031 box27686_17_gram486_run0_eq (run_from_eq row27686Orientation.signs 32 2 0xb793b753b562b2a852b6b375b265ba93b793b573b792a9b8b7a8b2a8b375b265b573b792ba3292a0a940b7a8b26590a3ba83b573a940b7a8b3988793ba83b78397839873 box27686_17_gram486_run32_eq (box27686_17_gram486_run64_eq))

def box27686_17_gram486 : Tree 12 := .close 66 0xb793b753b562b2a852b6b375b265ba93b793b573b792a9b8b7a8b2a8b375b265b573b792ba3292a0a940b7a8b26590a3ba83b573a940b7a8b3988793ba83b783978398738273527382a1a05150319740b39887a375a392a390a38793a9839873a2735371a34140313270a9409840974087a390a3a073507375a1a4718471a37143717031
private theorem box27686_17_gram486_checked : box27686_17_gram486.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram485_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram486_run (by decide +kernel)

private def box27686_17_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram485_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69673769263529671862186b996b861a592a39671a6218621914086b961a5a273827352732173a6537692635296a092a032a0a94097406320a67575a392a390a39873a273527360525371a031503132a0a940974097a387a375a381a390a3a2735273a07350735371a341a03140313270a940984075a3a4718471a3716371537143717031))).map Grid.toRows)
private def box27686_17_gram487_run0 : Option (Grid 12) := box27686_17_gram487_run0Rows.map Grid.ofRows
private theorem box27686_17_gram487_run0_eq : (box27686_17_gram485_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69673769263529671862186b996b861a592a39671a6218621914086b961a5a273827352732173a6537692635296a092a032a0a94097406320a67575a392a390a39873a273527360525371a031503132a0a940974097a387a375a381a390a3a2735273a07350735371a341a03140313270a940984075a3a4718471a3716371537143717031)) = box27686_17_gram487_run0 := by decide +kernel

private def box27686_17_gram487_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram487_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69673769263529671862186b996b861a592a39671a6218621914086b961a5a273827352732173a6537692635296a092a032a0a94097406320a67575a392a390a39873a273))).map Grid.toRows)
private def box27686_17_gram487_run32 : Option (Grid 12) := box27686_17_gram487_run32Rows.map Grid.ofRows
private theorem box27686_17_gram487_run32_eq : (box27686_17_gram487_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69673769263529671862186b996b861a592a39671a6218621914086b961a5a273827352732173a6537692635296a092a032a0a94097406320a67575a392a390a39873a273)) = box27686_17_gram487_run32 := by decide +kernel

private def box27686_17_gram487_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram487_run32.bind (run row27686Orientation.signs 6 0x63b996b8b39898b696737692))).map Grid.toRows)
private def box27686_17_gram487_run64 : Option (Grid 12) := box27686_17_gram487_run64Rows.map Grid.ofRows
private theorem box27686_17_gram487_run64_eq : (box27686_17_gram487_run32.bind (run row27686Orientation.signs 6 0x63b996b8b39898b696737692)) = box27686_17_gram487_run64 := by decide +kernel

private theorem box27686_17_gram487_run : box27686_17_gram485_right.bind (run row27686Orientation.signs 70 0x63b996b8b39898b69673769263529671862186b996b861a592a39671a6218621914086b961a5a273827352732173a6537692635296a092a032a0a94097406320a67575a392a390a39873a273527360525371a031503132a0a940974097a387a375a381a390a3a2735273a07350735371a341a03140313270a940984075a3a4718471a3716371537143717031) = box27686_17_gram487_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x63b996b8b39898b69673769263529671862186b996b861a592a39671a6218621914086b961a5a273827352732173a6537692635296a092a032a0a94097406320a67575a392a390a39873a273527360525371a031503132a0a940974097a387a375a381a390a3a2735273a07350735371a341a03140313270a940984075a3a4718471a3716371537143717031 box27686_17_gram487_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x63b996b8b39898b69673769263529671862186b996b861a592a39671a6218621914086b961a5a273827352732173a6537692635296a092a032a0a94097406320a67575a392a390a39873a273 box27686_17_gram487_run32_eq (box27686_17_gram487_run64_eq))

def box27686_17_gram487 : Tree 12 := .close 70 0x63b996b8b39898b69673769263529671862186b996b861a592a39671a6218621914086b961a5a273827352732173a6537692635296a092a032a0a94097406320a67575a392a390a39873a273527360525371a031503132a0a940974097a387a375a381a390a3a2735273a07350735371a341a03140313270a940984075a3a4718471a3716371537143717031
private theorem box27686_17_gram487_checked : box27686_17_gram487.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram485_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram487_run (by decide +kernel)

def box27686_17_gram485 : Tree 12 := .split 8 0xa940a983a0734031984075a384934371 1 7 (-103998431827956) box27686_17_gram486 box27686_17_gram487
private theorem box27686_17_gram485_checked : box27686_17_gram485.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram484_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram485_run box27686_17_gram485_left_eq box27686_17_gram485_right_eq box27686_17_gram486_checked box27686_17_gram487_checked

private theorem box27686_17_gram488_run : box27686_17_gram484_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram484_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram484_right

private def box27686_17_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram484_right 0 0 1 7 (-103998431827956) false).map Grid.toRows)
private def box27686_17_gram488_left : Option (Grid 12) := box27686_17_gram488_leftRows.map Grid.ofRows
private theorem box27686_17_gram488_left_eq : splitChild? row27686Orientation.signs box27686_17_gram484_right 0 0 1 7 (-103998431827956) false = box27686_17_gram488_left := by decide +kernel

private def box27686_17_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram484_right 0 0 1 7 (-103998431827956) true).map Grid.toRows)
private def box27686_17_gram488_right : Option (Grid 12) := box27686_17_gram488_rightRows.map Grid.ofRows
private theorem box27686_17_gram488_right_eq : splitChild? row27686Orientation.signs box27686_17_gram484_right 0 0 1 7 (-103998431827956) true = box27686_17_gram488_right := by decide +kernel

private def box27686_17_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram488_left.bind (run row27686Orientation.signs 32 0xb265b273b753b562b732b7a8b2a852b6b375b2658793b573b792ba3292a0a940b7a8b398b375b265ba83b7839873b573827352735371a05150319740b7a8b39875a390a38793ba83b78398739740b3988793987390735371a051a940974087a375a392a390a3a983a273a34140313270a9409840a07380735073a471847143717031))).map Grid.toRows)
private def box27686_17_gram489_run0 : Option (Grid 12) := box27686_17_gram489_run0Rows.map Grid.ofRows
private theorem box27686_17_gram489_run0_eq : (box27686_17_gram488_left.bind (run row27686Orientation.signs 32 0xb265b273b753b562b732b7a8b2a852b6b375b2658793b573b792ba3292a0a940b7a8b398b375b265ba83b7839873b573827352735371a05150319740b7a8b39875a390a38793ba83b78398739740b3988793987390735371a051a940974087a375a392a390a3a983a273a34140313270a9409840a07380735073a471847143717031)) = box27686_17_gram489_run0 := by decide +kernel

private def box27686_17_gram489_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram489_run0.bind (run row27686Orientation.signs 32 0xb265b273b753b562b732b7a8b2a852b6b375b2658793b573b792ba3292a0a940b7a8b398b375b265ba83b7839873b573827352735371a05150319740b7a8b39875a3))).map Grid.toRows)
private def box27686_17_gram489_run32 : Option (Grid 12) := box27686_17_gram489_run32Rows.map Grid.ofRows
private theorem box27686_17_gram489_run32_eq : (box27686_17_gram489_run0.bind (run row27686Orientation.signs 32 0xb265b273b753b562b732b7a8b2a852b6b375b2658793b573b792ba3292a0a940b7a8b398b375b265ba83b7839873b573827352735371a05150319740b7a8b39875a3)) = box27686_17_gram489_run32 := by decide +kernel

private def box27686_17_gram489_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram489_run32.bind (run row27686Orientation.signs 1 0xb265))).map Grid.toRows)
private def box27686_17_gram489_run64 : Option (Grid 12) := box27686_17_gram489_run64Rows.map Grid.ofRows
private theorem box27686_17_gram489_run64_eq : (box27686_17_gram489_run32.bind (run row27686Orientation.signs 1 0xb265)) = box27686_17_gram489_run64 := by decide +kernel

private theorem box27686_17_gram489_run : box27686_17_gram488_left.bind (run row27686Orientation.signs 65 0xb265b273b753b562b732b7a8b2a852b6b375b2658793b573b792ba3292a0a940b7a8b398b375b265ba83b7839873b573827352735371a05150319740b7a8b39875a390a38793ba83b78398739740b3988793987390735371a051a940974087a375a392a390a3a983a273a34140313270a9409840a07380735073a471847143717031) = box27686_17_gram489_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0xb265b273b753b562b732b7a8b2a852b6b375b2658793b573b792ba3292a0a940b7a8b398b375b265ba83b7839873b573827352735371a05150319740b7a8b39875a390a38793ba83b78398739740b3988793987390735371a051a940974087a375a392a390a3a983a273a34140313270a9409840a07380735073a471847143717031 box27686_17_gram489_run0_eq (run_from_eq row27686Orientation.signs 32 1 0xb265b273b753b562b732b7a8b2a852b6b375b2658793b573b792ba3292a0a940b7a8b398b375b265ba83b7839873b573827352735371a05150319740b7a8b39875a3 box27686_17_gram489_run32_eq (box27686_17_gram489_run64_eq))

def box27686_17_gram489 : Tree 12 := .close 65 0xb265b273b753b562b732b7a8b2a852b6b375b2658793b573b792ba3292a0a940b7a8b398b375b265ba83b7839873b573827352735371a05150319740b7a8b39875a390a38793ba83b78398739740b3988793987390735371a051a940974087a375a392a390a3a983a273a34140313270a9409840a07380735073a471847143717031
private theorem box27686_17_gram489_checked : box27686_17_gram489.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram488_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram489_run (by decide +kernel)

private def box27686_17_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram488_right.bind (run row27686Orientation.signs 32 0xb375b265b573b7926052b265b573b792b265b573b792b265b573b792b26592a3b573a273b7929140b26592a3b5735273b79292a032a0a9409740b26592a390a3b573a273527332a0a940b7a890a3b783a273ba81a051503132a0a940b39875a390a3b1939873a273917321735371a051503132a0a94097409140b39875a390a39873a27387a15371a03132a0a9409740b3a887a375a381a390a3a983a273a073a341a03140313270a94098408493a0735073a4718471a37143717031))).map Grid.toRows)
private def box27686_17_gram490_run0 : Option (Grid 12) := box27686_17_gram490_run0Rows.map Grid.ofRows
private theorem box27686_17_gram490_run0_eq : (box27686_17_gram488_right.bind (run row27686Orientation.signs 32 0xb375b265b573b7926052b265b573b792b265b573b792b265b573b792b26592a3b573a273b7929140b26592a3b5735273b79292a032a0a9409740b26592a390a3b573a273527332a0a940b7a890a3b783a273ba81a051503132a0a940b39875a390a3b1939873a273917321735371a051503132a0a94097409140b39875a390a39873a27387a15371a03132a0a9409740b3a887a375a381a390a3a983a273a073a341a03140313270a94098408493a0735073a4718471a37143717031)) = box27686_17_gram490_run0 := by decide +kernel

private def box27686_17_gram490_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram490_run0.bind (run row27686Orientation.signs 32 0xb375b265b573b7926052b265b573b792b265b573b792b265b573b792b26592a3b573a273b7929140b26592a3b5735273b79292a032a0a9409740b26592a390a3b573a273527332a0a940b7a890a3b783a273ba81a051503132a0a940b39875a390a3b1939873a273917321735371a051503132a0a94097409140b398))).map Grid.toRows)
private def box27686_17_gram490_run32 : Option (Grid 12) := box27686_17_gram490_run32Rows.map Grid.ofRows
private theorem box27686_17_gram490_run32_eq : (box27686_17_gram490_run0.bind (run row27686Orientation.signs 32 0xb375b265b573b7926052b265b573b792b265b573b792b265b573b792b26592a3b573a273b7929140b26592a3b5735273b79292a032a0a9409740b26592a390a3b573a273527332a0a940b7a890a3b783a273ba81a051503132a0a940b39875a390a3b1939873a273917321735371a051503132a0a94097409140b398)) = box27686_17_gram490_run32 := by decide +kernel

private def box27686_17_gram490_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram490_run32.bind (run row27686Orientation.signs 30 0xb375b265b573b7926052b265b573b792b265b573b792b265b573b792b26592a3b573a273b7929140b26592a3b5735273b79292a032a0a9409740b265))).map Grid.toRows)
private def box27686_17_gram490_run64 : Option (Grid 12) := box27686_17_gram490_run64Rows.map Grid.ofRows
private theorem box27686_17_gram490_run64_eq : (box27686_17_gram490_run32.bind (run row27686Orientation.signs 30 0xb375b265b573b7926052b265b573b792b265b573b792b265b573b792b26592a3b573a273b7929140b26592a3b5735273b79292a032a0a9409740b265)) = box27686_17_gram490_run64 := by decide +kernel

private theorem box27686_17_gram490_run : box27686_17_gram488_right.bind (run row27686Orientation.signs 94 0xb375b265b573b7926052b265b573b792b265b573b792b265b573b792b26592a3b573a273b7929140b26592a3b5735273b79292a032a0a9409740b26592a390a3b573a273527332a0a940b7a890a3b783a273ba81a051503132a0a940b39875a390a3b1939873a273917321735371a051503132a0a94097409140b39875a390a39873a27387a15371a03132a0a9409740b3a887a375a381a390a3a983a273a073a341a03140313270a94098408493a0735073a4718471a37143717031) = box27686_17_gram490_run64 :=
  run_from_eq row27686Orientation.signs 32 62 0xb375b265b573b7926052b265b573b792b265b573b792b265b573b792b26592a3b573a273b7929140b26592a3b5735273b79292a032a0a9409740b26592a390a3b573a273527332a0a940b7a890a3b783a273ba81a051503132a0a940b39875a390a3b1939873a273917321735371a051503132a0a94097409140b39875a390a39873a27387a15371a03132a0a9409740b3a887a375a381a390a3a983a273a073a341a03140313270a94098408493a0735073a4718471a37143717031 box27686_17_gram490_run0_eq (run_from_eq row27686Orientation.signs 32 30 0xb375b265b573b7926052b265b573b792b265b573b792b265b573b792b26592a3b573a273b7929140b26592a3b5735273b79292a032a0a9409740b26592a390a3b573a273527332a0a940b7a890a3b783a273ba81a051503132a0a940b39875a390a3b1939873a273917321735371a051503132a0a94097409140b398 box27686_17_gram490_run32_eq (box27686_17_gram490_run64_eq))

private def box27686_17_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram490_run64 0 0 1 10 (168984558204306) false).map Grid.toRows)
private def box27686_17_gram490_left : Option (Grid 12) := box27686_17_gram490_leftRows.map Grid.ofRows
private theorem box27686_17_gram490_left_eq : splitChild? row27686Orientation.signs box27686_17_gram490_run64 0 0 1 10 (168984558204306) false = box27686_17_gram490_left := by decide +kernel

private def box27686_17_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram490_run64 0 0 1 10 (168984558204306) true).map Grid.toRows)
private def box27686_17_gram490_right : Option (Grid 12) := box27686_17_gram490_rightRows.map Grid.ofRows
private theorem box27686_17_gram490_right_eq : splitChild? row27686Orientation.signs box27686_17_gram490_run64 0 0 1 10 (168984558204306) true = box27686_17_gram490_right := by decide +kernel

private def box27686_17_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram490_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b792b562b7a8b2a8b398b26575a3ba939873b573a27382735273ba92ba815371a34192a032a0a940b7a8b37587a375a392a381a390a3b193a273a073b79287a175a182a1ba81a471a341))).map Grid.toRows)
private def box27686_17_gram491_run0 : Option (Grid 12) := box27686_17_gram491_run0Rows.map Grid.ofRows
private theorem box27686_17_gram491_run0_eq : (box27686_17_gram490_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b792b562b7a8b2a8b398b26575a3ba939873b573a27382735273ba92ba815371a34192a032a0a940b7a8b37587a375a392a381a390a3b193a273a073b79287a175a182a1ba81a471a341)) = box27686_17_gram491_run0 := by decide +kernel

private def box27686_17_gram491_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram491_run0.bind (run row27686Orientation.signs 9 0xb265b573b273b753b792b562b7a8b2a8b398))).map Grid.toRows)
private def box27686_17_gram491_run32 : Option (Grid 12) := box27686_17_gram491_run32Rows.map Grid.ofRows
private theorem box27686_17_gram491_run32_eq : (box27686_17_gram491_run0.bind (run row27686Orientation.signs 9 0xb265b573b273b753b792b562b7a8b2a8b398)) = box27686_17_gram491_run32 := by decide +kernel

private theorem box27686_17_gram491_run : box27686_17_gram490_left.bind (run row27686Orientation.signs 41 0xb265b573b273b753b792b562b7a8b2a8b398b26575a3ba939873b573a27382735273ba92ba815371a34192a032a0a940b7a8b37587a375a392a381a390a3b193a273a073b79287a175a182a1ba81a471a341) = box27686_17_gram491_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xb265b573b273b753b792b562b7a8b2a8b398b26575a3ba939873b573a27382735273ba92ba815371a34192a032a0a940b7a8b37587a375a392a381a390a3b193a273a073b79287a175a182a1ba81a471a341 box27686_17_gram491_run0_eq (box27686_17_gram491_run32_eq)

def box27686_17_gram491 : Tree 12 := .close 41 0xb265b573b273b753b792b562b7a8b2a8b398b26575a3ba939873b573a27382735273ba92ba815371a34192a032a0a940b7a8b37587a375a392a381a390a3b193a273a073b79287a175a182a1ba81a471a341
private theorem box27686_17_gram491_checked : box27686_17_gram491.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram490_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram491_run (by decide +kernel)

private def box27686_17_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram490_right.bind (run row27686Orientation.signs 32 0x86b1862186b9b19861a5a675b175b18475a381a321a3b793b193b57382732173a6539143b7926352a34196a092a032a0a94098409740b7a884a743a7a675b375b26587a390a380a370a3b783a2735273a07360a287a175a173a153a180a1ba81a471a341a0316320))).map Grid.toRows)
private def box27686_17_gram492_run0 : Option (Grid 12) := box27686_17_gram492_run0Rows.map Grid.ofRows
private theorem box27686_17_gram492_run0_eq : (box27686_17_gram490_right.bind (run row27686Orientation.signs 32 0x86b1862186b9b19861a5a675b175b18475a381a321a3b793b193b57382732173a6539143b7926352a34196a092a032a0a94098409740b7a884a743a7a675b375b26587a390a380a370a3b783a2735273a07360a287a175a173a153a180a1ba81a471a341a0316320)) = box27686_17_gram492_run0 := by decide +kernel

private def box27686_17_gram492_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram492_run0.bind (run row27686Orientation.signs 20 0x86b1862186b9b19861a5a675b175b18475a381a321a3b793b193b57382732173a6539143b7926352))).map Grid.toRows)
private def box27686_17_gram492_run32 : Option (Grid 12) := box27686_17_gram492_run32Rows.map Grid.ofRows
private theorem box27686_17_gram492_run32_eq : (box27686_17_gram492_run0.bind (run row27686Orientation.signs 20 0x86b1862186b9b19861a5a675b175b18475a381a321a3b793b193b57382732173a6539143b7926352)) = box27686_17_gram492_run32 := by decide +kernel

private theorem box27686_17_gram492_run : box27686_17_gram490_right.bind (run row27686Orientation.signs 52 0x86b1862186b9b19861a5a675b175b18475a381a321a3b793b193b57382732173a6539143b7926352a34196a092a032a0a94098409740b7a884a743a7a675b375b26587a390a380a370a3b783a2735273a07360a287a175a173a153a180a1ba81a471a341a0316320) = box27686_17_gram492_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x86b1862186b9b19861a5a675b175b18475a381a321a3b793b193b57382732173a6539143b7926352a34196a092a032a0a94098409740b7a884a743a7a675b375b26587a390a380a370a3b783a2735273a07360a287a175a173a153a180a1ba81a471a341a0316320 box27686_17_gram492_run0_eq (box27686_17_gram492_run32_eq)

def box27686_17_gram492 : Tree 12 := .close 52 0x86b1862186b9b19861a5a675b175b18475a381a321a3b793b193b57382732173a6539143b7926352a34196a092a032a0a94098409740b7a884a743a7a675b375b26587a390a380a370a3b783a2735273a07360a287a175a173a153a180a1ba81a471a341a0316320
private theorem box27686_17_gram492_checked : box27686_17_gram492.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram490_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram492_run (by decide +kernel)

def box27686_17_gram490 : Tree 12 := .split 94 0xb375b265b573b7926052b265b573b792b265b573b792b265b573b792b26592a3b573a273b7929140b26592a3b5735273b79292a032a0a9409740b26592a390a3b573a273527332a0a940b7a890a3b783a273ba81a051503132a0a940b39875a390a3b1939873a273917321735371a051503132a0a94097409140b39875a390a39873a27387a15371a03132a0a9409740b3a887a375a381a390a3a983a273a073a341a03140313270a94098408493a0735073a4718471a37143717031 1 10 (168984558204306) box27686_17_gram491 box27686_17_gram492
private theorem box27686_17_gram490_checked : box27686_17_gram490.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram488_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram490_run box27686_17_gram490_left_eq box27686_17_gram490_right_eq box27686_17_gram491_checked box27686_17_gram492_checked

def box27686_17_gram488 : Tree 12 := .split 0 0x0 1 7 (-103998431827956) box27686_17_gram489 box27686_17_gram490
private theorem box27686_17_gram488_checked : box27686_17_gram488.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram484_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram488_run box27686_17_gram488_left_eq box27686_17_gram488_right_eq box27686_17_gram489_checked box27686_17_gram490_checked

def box27686_17_gram484 : Tree 12 := .split 10 0xa983a341984084a787a380a3807387a1a471a031 3 7 (4418503317507) box27686_17_gram485 box27686_17_gram488
private theorem box27686_17_gram484_checked : box27686_17_gram484.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram483_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram484_run box27686_17_gram484_left_eq box27686_17_gram484_right_eq box27686_17_gram485_checked box27686_17_gram488_checked

private def box27686_17_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram483_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_17_gram493_run0 : Option (Grid 12) := box27686_17_gram493_run0Rows.map Grid.ofRows
private theorem box27686_17_gram493_run0_eq : (box27686_17_gram483_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_17_gram493_run0 := by decide +kernel

private theorem box27686_17_gram493_run : box27686_17_gram483_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_17_gram493_run0 :=
  box27686_17_gram493_run0_eq

def box27686_17_gram493 : Tree 12 := .close 1 0xa031
private theorem box27686_17_gram493_checked : box27686_17_gram493.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram483_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram493_run (by decide +kernel)

def box27686_17_gram483 : Tree 12 := .split 7 0x9230974140313270914343717031 1 10 (176941017136010) box27686_17_gram484 box27686_17_gram493
private theorem box27686_17_gram483_checked : box27686_17_gram483.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram482_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram483_run box27686_17_gram483_left_eq box27686_17_gram483_right_eq box27686_17_gram484_checked box27686_17_gram493_checked

private def box27686_17_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram482_right.bind (run row27686Orientation.signs 32 0xa27332a0a27332a0a94090a3a27332a0a94075a390a3a273a4718471a341a031403132a0a940a273a173a07387a1a4714371a3417031403132a081a371a3a273a173a341a031a4715371437184a771a392838273a17387a1a341a931327087a371a3a173a073a471a37143717031))).map Grid.toRows)
private def box27686_17_gram494_run0 : Option (Grid 12) := box27686_17_gram494_run0Rows.map Grid.ofRows
private theorem box27686_17_gram494_run0_eq : (box27686_17_gram482_right.bind (run row27686Orientation.signs 32 0xa27332a0a27332a0a94090a3a27332a0a94075a390a3a273a4718471a341a031403132a0a940a273a173a07387a1a4714371a3417031403132a081a371a3a273a173a341a031a4715371437184a771a392838273a17387a1a341a931327087a371a3a173a073a471a37143717031)) = box27686_17_gram494_run0 := by decide +kernel

private def box27686_17_gram494_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram494_run0.bind (run row27686Orientation.signs 23 0xa27332a0a27332a0a94090a3a27332a0a94075a390a3a273a4718471a341a031403132a0a940a273a173a07387a1))).map Grid.toRows)
private def box27686_17_gram494_run32 : Option (Grid 12) := box27686_17_gram494_run32Rows.map Grid.ofRows
private theorem box27686_17_gram494_run32_eq : (box27686_17_gram494_run0.bind (run row27686Orientation.signs 23 0xa27332a0a27332a0a94090a3a27332a0a94075a390a3a273a4718471a341a031403132a0a940a273a173a07387a1)) = box27686_17_gram494_run32 := by decide +kernel

private theorem box27686_17_gram494_run : box27686_17_gram482_right.bind (run row27686Orientation.signs 55 0xa27332a0a27332a0a94090a3a27332a0a94075a390a3a273a4718471a341a031403132a0a940a273a173a07387a1a4714371a3417031403132a081a371a3a273a173a341a031a4715371437184a771a392838273a17387a1a341a931327087a371a3a173a073a471a37143717031) = box27686_17_gram494_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0xa27332a0a27332a0a94090a3a27332a0a94075a390a3a273a4718471a341a031403132a0a940a273a173a07387a1a4714371a3417031403132a081a371a3a273a173a341a031a4715371437184a771a392838273a17387a1a341a931327087a371a3a173a073a471a37143717031 box27686_17_gram494_run0_eq (box27686_17_gram494_run32_eq)

private def box27686_17_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram494_run32 0 0 3 7 (4418503317507) false).map Grid.toRows)
private def box27686_17_gram494_left : Option (Grid 12) := box27686_17_gram494_leftRows.map Grid.ofRows
private theorem box27686_17_gram494_left_eq : splitChild? row27686Orientation.signs box27686_17_gram494_run32 0 0 3 7 (4418503317507) false = box27686_17_gram494_left := by decide +kernel

private def box27686_17_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram494_run32 0 0 3 7 (4418503317507) true).map Grid.toRows)
private def box27686_17_gram494_right : Option (Grid 12) := box27686_17_gram494_rightRows.map Grid.ofRows
private theorem box27686_17_gram494_right_eq : splitChild? row27686Orientation.signs box27686_17_gram494_run32 0 0 3 7 (4418503317507) true = box27686_17_gram494_right := by decide +kernel

private def box27686_17_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram494_left.bind (run row27686Orientation.signs 32 0x8691968198618621914086b996b898b696a586a561a5a67595a375a381a321a390a3a6938573a2738273a17321739562635287a163715371a3414031a62196a092a032a0a9409840632043a7a67587a375a392a352a381a371a321a390a380a38493a2735273a173a0738073954391436152605287a1a47184715471a37153714371a03170315031403132a0a940984081a787a375a371a321a390a380a350a3a2735273a1732173a0738073a37153714371703132a0))).map Grid.toRows)
private def box27686_17_gram495_run0 : Option (Grid 12) := box27686_17_gram495_run0Rows.map Grid.ofRows
private theorem box27686_17_gram495_run0_eq : (box27686_17_gram494_left.bind (run row27686Orientation.signs 32 0x8691968198618621914086b996b898b696a586a561a5a67595a375a381a321a390a3a6938573a2738273a17321739562635287a163715371a3414031a62196a092a032a0a9409840632043a7a67587a375a392a352a381a371a321a390a380a38493a2735273a173a0738073954391436152605287a1a47184715471a37153714371a03170315031403132a0a940984081a787a375a371a321a390a380a350a3a2735273a1732173a0738073a37153714371703132a0)) = box27686_17_gram495_run0 := by decide +kernel

private def box27686_17_gram495_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram495_run0.bind (run row27686Orientation.signs 32 0x8691968198618621914086b996b898b696a586a561a5a67595a375a381a321a390a3a6938573a2738273a17321739562635287a163715371a3414031a62196a092a032a0a9409840632043a7a67587a375a392a352a381a371a321a390a380a38493a2735273a173a0738073954391436152605287a1))).map Grid.toRows)
private def box27686_17_gram495_run32 : Option (Grid 12) := box27686_17_gram495_run32Rows.map Grid.ofRows
private theorem box27686_17_gram495_run32_eq : (box27686_17_gram495_run0.bind (run row27686Orientation.signs 32 0x8691968198618621914086b996b898b696a586a561a5a67595a375a381a321a390a3a6938573a2738273a17321739562635287a163715371a3414031a62196a092a032a0a9409840632043a7a67587a375a392a352a381a371a321a390a380a38493a2735273a173a0738073954391436152605287a1)) = box27686_17_gram495_run32 := by decide +kernel

private def box27686_17_gram495_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram495_run32.bind (run row27686Orientation.signs 27 0x8691968198618621914086b996b898b696a586a561a5a67595a375a381a321a390a3a6938573a2738273a17321739562635287a16371))).map Grid.toRows)
private def box27686_17_gram495_run64 : Option (Grid 12) := box27686_17_gram495_run64Rows.map Grid.ofRows
private theorem box27686_17_gram495_run64_eq : (box27686_17_gram495_run32.bind (run row27686Orientation.signs 27 0x8691968198618621914086b996b898b696a586a561a5a67595a375a381a321a390a3a6938573a2738273a17321739562635287a16371)) = box27686_17_gram495_run64 := by decide +kernel

private theorem box27686_17_gram495_run : box27686_17_gram494_left.bind (run row27686Orientation.signs 91 0x8691968198618621914086b996b898b696a586a561a5a67595a375a381a321a390a3a6938573a2738273a17321739562635287a163715371a3414031a62196a092a032a0a9409840632043a7a67587a375a392a352a381a371a321a390a380a38493a2735273a173a0738073954391436152605287a1a47184715471a37153714371a03170315031403132a0a940984081a787a375a371a321a390a380a350a3a2735273a1732173a0738073a37153714371703132a0) = box27686_17_gram495_run64 :=
  run_from_eq row27686Orientation.signs 32 59 0x8691968198618621914086b996b898b696a586a561a5a67595a375a381a321a390a3a6938573a2738273a17321739562635287a163715371a3414031a62196a092a032a0a9409840632043a7a67587a375a392a352a381a371a321a390a380a38493a2735273a173a0738073954391436152605287a1a47184715471a37153714371a03170315031403132a0a940984081a787a375a371a321a390a380a350a3a2735273a1732173a0738073a37153714371703132a0 box27686_17_gram495_run0_eq (run_from_eq row27686Orientation.signs 32 27 0x8691968198618621914086b996b898b696a586a561a5a67595a375a381a321a390a3a6938573a2738273a17321739562635287a163715371a3414031a62196a092a032a0a9409840632043a7a67587a375a392a352a381a371a321a390a380a38493a2735273a173a0738073954391436152605287a1 box27686_17_gram495_run32_eq (box27686_17_gram495_run64_eq))

def box27686_17_gram495 : Tree 12 := .close 91 0x8691968198618621914086b996b898b696a586a561a5a67595a375a381a321a390a3a6938573a2738273a17321739562635287a163715371a3414031a62196a092a032a0a9409840632043a7a67587a375a392a352a381a371a321a390a380a38493a2735273a173a0738073954391436152605287a1a47184715471a37153714371a03170315031403132a0a940984081a787a375a371a321a390a380a350a3a2735273a1732173a0738073a37153714371703132a0
private theorem box27686_17_gram495_checked : box27686_17_gram495.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram494_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram495_run (by decide +kernel)

private def box27686_17_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram494_right.bind (run row27686Orientation.signs 32 0x61a576a2a62161a5a62132a061a597a321a3a27382732173a62132a0a94061a521a3a273a62132a061a5a67575a381a321a390a3a2735371a341a0314031a62132a0a94043a761a5a67587a375a321a390a3a273a1732173a073a6536352a47153714371a341a031703132a0a94043a771a3a27352736372a471a341403132a043a7a273a173a0737031))).map Grid.toRows)
private def box27686_17_gram496_run0 : Option (Grid 12) := box27686_17_gram496_run0Rows.map Grid.ofRows
private theorem box27686_17_gram496_run0_eq : (box27686_17_gram494_right.bind (run row27686Orientation.signs 32 0x61a576a2a62161a5a62132a061a597a321a3a27382732173a62132a0a94061a521a3a273a62132a061a5a67575a381a321a390a3a2735371a341a0314031a62132a0a94043a761a5a67587a375a321a390a3a273a1732173a073a6536352a47153714371a341a031703132a0a94043a771a3a27352736372a471a341403132a043a7a273a173a0737031)) = box27686_17_gram496_run0 := by decide +kernel

private def box27686_17_gram496_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram496_run0.bind (run row27686Orientation.signs 32 0x61a576a2a62161a5a62132a061a597a321a3a27382732173a62132a0a94061a521a3a273a62132a061a5a67575a381a321a390a3a2735371a341a0314031a62132a0a94043a761a5a675))).map Grid.toRows)
private def box27686_17_gram496_run32 : Option (Grid 12) := box27686_17_gram496_run32Rows.map Grid.ofRows
private theorem box27686_17_gram496_run32_eq : (box27686_17_gram496_run0.bind (run row27686Orientation.signs 32 0x61a576a2a62161a5a62132a061a597a321a3a27382732173a62132a0a94061a521a3a273a62132a061a5a67575a381a321a390a3a2735371a341a0314031a62132a0a94043a761a5a675)) = box27686_17_gram496_run32 := by decide +kernel

private def box27686_17_gram496_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram496_run32.bind (run row27686Orientation.signs 5 0x61a576a2a62161a5a621))).map Grid.toRows)
private def box27686_17_gram496_run64 : Option (Grid 12) := box27686_17_gram496_run64Rows.map Grid.ofRows
private theorem box27686_17_gram496_run64_eq : (box27686_17_gram496_run32.bind (run row27686Orientation.signs 5 0x61a576a2a62161a5a621)) = box27686_17_gram496_run64 := by decide +kernel

private theorem box27686_17_gram496_run : box27686_17_gram494_right.bind (run row27686Orientation.signs 69 0x61a576a2a62161a5a62132a061a597a321a3a27382732173a62132a0a94061a521a3a273a62132a061a5a67575a381a321a390a3a2735371a341a0314031a62132a0a94043a761a5a67587a375a321a390a3a273a1732173a073a6536352a47153714371a341a031703132a0a94043a771a3a27352736372a471a341403132a043a7a273a173a0737031) = box27686_17_gram496_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x61a576a2a62161a5a62132a061a597a321a3a27382732173a62132a0a94061a521a3a273a62132a061a5a67575a381a321a390a3a2735371a341a0314031a62132a0a94043a761a5a67587a375a321a390a3a273a1732173a073a6536352a47153714371a341a031703132a0a94043a771a3a27352736372a471a341403132a043a7a273a173a0737031 box27686_17_gram496_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x61a576a2a62161a5a62132a061a597a321a3a27382732173a62132a0a94061a521a3a273a62132a061a5a67575a381a321a390a3a2735371a341a0314031a62132a0a94043a761a5a675 box27686_17_gram496_run32_eq (box27686_17_gram496_run64_eq))

private def box27686_17_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram496_run64 0 0 1 7 (-82534402485482) false).map Grid.toRows)
private def box27686_17_gram496_left : Option (Grid 12) := box27686_17_gram496_leftRows.map Grid.ofRows
private theorem box27686_17_gram496_left_eq : splitChild? row27686Orientation.signs box27686_17_gram496_run64 0 0 1 7 (-82534402485482) false = box27686_17_gram496_left := by decide +kernel

private def box27686_17_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram496_run64 0 0 1 7 (-82534402485482) true).map Grid.toRows)
private def box27686_17_gram496_right : Option (Grid 12) := box27686_17_gram496_rightRows.map Grid.ofRows
private theorem box27686_17_gram496_right_eq : splitChild? row27686Orientation.signs box27686_17_gram496_run64 0 0 1 7 (-82534402485482) true = box27686_17_gram496_right := by decide +kernel

private def box27686_17_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram496_left.bind (run row27686Orientation.signs 32 0x9174915454939573917397539562967154715371762192a0a9409740914096b843a761a5a67597a375a392a390a39873a27352732173a0739143a4715371a341a0314031a621862132a0a9409840974043a761a5a67575a390a3a1732173a0738073a471537143717031a621))).map Grid.toRows)
private def box27686_17_gram497_run0 : Option (Grid 12) := box27686_17_gram497_run0Rows.map Grid.ofRows
private theorem box27686_17_gram497_run0_eq : (box27686_17_gram496_left.bind (run row27686Orientation.signs 32 0x9174915454939573917397539562967154715371762192a0a9409740914096b843a761a5a67597a375a392a390a39873a27352732173a0739143a4715371a341a0314031a621862132a0a9409840974043a761a5a67575a390a3a1732173a0738073a471537143717031a621)) = box27686_17_gram497_run0 := by decide +kernel

private def box27686_17_gram497_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram497_run0.bind (run row27686Orientation.signs 22 0x9174915454939573917397539562967154715371762192a0a9409740914096b843a761a5a67597a375a392a3))).map Grid.toRows)
private def box27686_17_gram497_run32 : Option (Grid 12) := box27686_17_gram497_run32Rows.map Grid.ofRows
private theorem box27686_17_gram497_run32_eq : (box27686_17_gram497_run0.bind (run row27686Orientation.signs 22 0x9174915454939573917397539562967154715371762192a0a9409740914096b843a761a5a67597a375a392a3)) = box27686_17_gram497_run32 := by decide +kernel

private theorem box27686_17_gram497_run : box27686_17_gram496_left.bind (run row27686Orientation.signs 54 0x9174915454939573917397539562967154715371762192a0a9409740914096b843a761a5a67597a375a392a390a39873a27352732173a0739143a4715371a341a0314031a621862132a0a9409840974043a761a5a67575a390a3a1732173a0738073a471537143717031a621) = box27686_17_gram497_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x9174915454939573917397539562967154715371762192a0a9409740914096b843a761a5a67597a375a392a390a39873a27352732173a0739143a4715371a341a0314031a621862132a0a9409840974043a761a5a67575a390a3a1732173a0738073a471537143717031a621 box27686_17_gram497_run0_eq (box27686_17_gram497_run32_eq)

def box27686_17_gram497 : Tree 12 := .close 54 0x9174915454939573917397539562967154715371762192a0a9409740914096b843a761a5a67597a375a392a390a39873a27352732173a0739143a4715371a341a0314031a621862132a0a9409840974043a761a5a67575a390a3a1732173a0738073a471537143717031a621
private theorem box27686_17_gram497_checked : box27686_17_gram497.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram496_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram497_run (by decide +kernel)

private def box27686_17_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram496_right.bind (run row27686Orientation.signs 32 0x961060a996b898b696a561a5a67575a390a3a693a073954391439562635260529671547153714371a341a031503186217621632192a032a0a940984084a743a781a761a5a67587a375a352a371a321a390a380a350a3a2735273a1732173a0738073914387a1a4718471a371537143717031))).map Grid.toRows)
private def box27686_17_gram498_run0 : Option (Grid 12) := box27686_17_gram498_run0Rows.map Grid.ofRows
private theorem box27686_17_gram498_run0_eq : (box27686_17_gram496_right.bind (run row27686Orientation.signs 32 0x961060a996b898b696a561a5a67575a390a3a693a073954391439562635260529671547153714371a341a031503186217621632192a032a0a940984084a743a781a761a5a67587a375a352a371a321a390a380a350a3a2735273a1732173a0738073914387a1a4718471a371537143717031)) = box27686_17_gram498_run0 := by decide +kernel

private def box27686_17_gram498_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram498_run0.bind (run row27686Orientation.signs 25 0x961060a996b898b696a561a5a67575a390a3a693a073954391439562635260529671547153714371a341a031503186217621))).map Grid.toRows)
private def box27686_17_gram498_run32 : Option (Grid 12) := box27686_17_gram498_run32Rows.map Grid.ofRows
private theorem box27686_17_gram498_run32_eq : (box27686_17_gram498_run0.bind (run row27686Orientation.signs 25 0x961060a996b898b696a561a5a67575a390a3a693a073954391439562635260529671547153714371a341a031503186217621)) = box27686_17_gram498_run32 := by decide +kernel

private theorem box27686_17_gram498_run : box27686_17_gram496_right.bind (run row27686Orientation.signs 57 0x961060a996b898b696a561a5a67575a390a3a693a073954391439562635260529671547153714371a341a031503186217621632192a032a0a940984084a743a781a761a5a67587a375a352a371a321a390a380a350a3a2735273a1732173a0738073914387a1a4718471a371537143717031) = box27686_17_gram498_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x961060a996b898b696a561a5a67575a390a3a693a073954391439562635260529671547153714371a341a031503186217621632192a032a0a940984084a743a781a761a5a67587a375a352a371a321a390a380a350a3a2735273a1732173a0738073914387a1a4718471a371537143717031 box27686_17_gram498_run0_eq (box27686_17_gram498_run32_eq)

def box27686_17_gram498 : Tree 12 := .close 57 0x961060a996b898b696a561a5a67575a390a3a693a073954391439562635260529671547153714371a341a031503186217621632192a032a0a940984084a743a781a761a5a67587a375a352a371a321a390a380a350a3a2735273a1732173a0738073914387a1a4718471a371537143717031
private theorem box27686_17_gram498_checked : box27686_17_gram498.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram496_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram498_run (by decide +kernel)

def box27686_17_gram496 : Tree 12 := .split 69 0x61a576a2a62161a5a62132a061a597a321a3a27382732173a62132a0a94061a521a3a273a62132a061a5a67575a381a321a390a3a2735371a341a0314031a62132a0a94043a761a5a67587a375a321a390a3a273a1732173a073a6536352a47153714371a341a031703132a0a94043a771a3a27352736372a471a341403132a043a7a273a173a0737031 1 7 (-82534402485482) box27686_17_gram497 box27686_17_gram498
private theorem box27686_17_gram496_checked : box27686_17_gram496.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram494_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram496_run box27686_17_gram496_left_eq box27686_17_gram496_right_eq box27686_17_gram497_checked box27686_17_gram498_checked

def box27686_17_gram494 : Tree 12 := .split 55 0xa27332a0a27332a0a94090a3a27332a0a94075a390a3a273a4718471a341a031403132a0a940a273a173a07387a1a4714371a3417031403132a081a371a3a273a173a341a031a4715371437184a771a392838273a17387a1a341a931327087a371a3a173a073a471a37143717031 3 7 (4418503317507) box27686_17_gram495 box27686_17_gram496
private theorem box27686_17_gram494_checked : box27686_17_gram494.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram482_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram494_run box27686_17_gram494_left_eq box27686_17_gram494_right_eq box27686_17_gram495_checked box27686_17_gram496_checked

def box27686_17_gram482 : Tree 12 := .split 3 0x9541547175a3 1 7 (-93053471411612) box27686_17_gram483 box27686_17_gram494
theorem box27686_17_gram482_checked : box27686_17_gram482.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram474_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram482_run box27686_17_gram482_left_eq box27686_17_gram482_right_eq box27686_17_gram483_checked box27686_17_gram494_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
