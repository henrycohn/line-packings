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
private def box27686_18_gram1326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1190_right.bind (run row27686Orientation.signs 4 0x70a2a031a273a351))).map Grid.toRows)
private def box27686_18_gram1326_run0 : Option (Grid 12) := box27686_18_gram1326_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1326_run0_eq : (box27686_18_gram1190_right.bind (run row27686Orientation.signs 4 0x70a2a031a273a351)) = box27686_18_gram1326_run0 := by decide +kernel

private theorem box27686_18_gram1326_run : box27686_18_gram1190_right.bind (run row27686Orientation.signs 4 0x70a2a031a273a351) = box27686_18_gram1326_run0 :=
  box27686_18_gram1326_run0_eq

private def box27686_18_gram1326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1326_run0 0 0 3 7 (40573503311110) false).map Grid.toRows)
private def box27686_18_gram1326_left : Option (Grid 12) := box27686_18_gram1326_leftRows.map Grid.ofRows
private theorem box27686_18_gram1326_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1326_run0 0 0 3 7 (40573503311110) false = box27686_18_gram1326_left := by decide +kernel

private def box27686_18_gram1326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1326_run0 0 0 3 7 (40573503311110) true).map Grid.toRows)
private def box27686_18_gram1326_right : Option (Grid 12) := box27686_18_gram1326_rightRows.map Grid.ofRows
private theorem box27686_18_gram1326_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1326_run0 0 0 3 7 (40573503311110) true = box27686_18_gram1326_right := by decide +kernel

private def box27686_18_gram1327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1326_left.bind (run row27686Orientation.signs 32 0x617597a321a3b193762132a0a94098409140b375617521a390a3a273b781762132a0a94021a390a3b193a27321739741a031403132a0a9409140b37575a390a380a3a27380739143a07287a1b7818471a3714371a0317031403132a0a94084a743a781a790a3b193a273b37587a173a1b781b193a173914387a173a132a0a940914043a781a761a5a675b375b79497a387a375a371a390a3a273a173a65376a2a072635287a173a1a4715471a37153714371a0317031403132a0a94043a781a787a371a390a3b783a2735273a173a653a072635287a173a1a471a3714371a0317031403132a0a94043a781a787a371a3a2735273a1736372a07287a173a1a3714371a0317031403132a0b3a843a781a787a375a371a3a273a173a07287a173a1a471a37153717031327075a371a3a173a3717031))).map Grid.toRows)
private def box27686_18_gram1327_run0 : Option (Grid 12) := box27686_18_gram1327_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1327_run0_eq : (box27686_18_gram1326_left.bind (run row27686Orientation.signs 32 0x617597a321a3b193762132a0a94098409140b375617521a390a3a273b781762132a0a94021a390a3b193a27321739741a031403132a0a9409140b37575a390a380a3a27380739143a07287a1b7818471a3714371a0317031403132a0a94084a743a781a790a3b193a273b37587a173a1b781b193a173914387a173a132a0a940914043a781a761a5a675b375b79497a387a375a371a390a3a273a173a65376a2a072635287a173a1a4715471a37153714371a0317031403132a0a94043a781a787a371a390a3b783a2735273a173a653a072635287a173a1a471a3714371a0317031403132a0a94043a781a787a371a3a2735273a1736372a07287a173a1a3714371a0317031403132a0b3a843a781a787a375a371a3a273a173a07287a173a1a471a37153717031327075a371a3a173a3717031)) = box27686_18_gram1327_run0 := by decide +kernel

private def box27686_18_gram1327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1327_run0.bind (run row27686Orientation.signs 32 0x617597a321a3b193762132a0a94098409140b375617521a390a3a273b781762132a0a94021a390a3b193a27321739741a031403132a0a9409140b37575a390a380a3a27380739143a07287a1b7818471a3714371a0317031403132a0a94084a743a781a790a3b193a273b37587a173a1b781b193a173914387a173a132a0a940914043a781a761a5a675b375b79497a387a375a371a390a3a273a173a65376a2a072635287a173a1a4715471a37153714371a0317031403132a0a94043a781a787a371a390a3b783a2735273a173a653a072635287a173a1a471a3714371a0317031403132a0a94043a781a787a371a3a2735273))).map Grid.toRows)
private def box27686_18_gram1327_run32 : Option (Grid 12) := box27686_18_gram1327_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1327_run32_eq : (box27686_18_gram1327_run0.bind (run row27686Orientation.signs 32 0x617597a321a3b193762132a0a94098409140b375617521a390a3a273b781762132a0a94021a390a3b193a27321739741a031403132a0a9409140b37575a390a380a3a27380739143a07287a1b7818471a3714371a0317031403132a0a94084a743a781a790a3b193a273b37587a173a1b781b193a173914387a173a132a0a940914043a781a761a5a675b375b79497a387a375a371a390a3a273a173a65376a2a072635287a173a1a4715471a37153714371a0317031403132a0a94043a781a787a371a390a3b783a2735273a173a653a072635287a173a1a471a3714371a0317031403132a0a94043a781a787a371a3a2735273)) = box27686_18_gram1327_run32 := by decide +kernel

private def box27686_18_gram1327_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1327_run32.bind (run row27686Orientation.signs 32 0x617597a321a3b193762132a0a94098409140b375617521a390a3a273b781762132a0a94021a390a3b193a27321739741a031403132a0a9409140b37575a390a380a3a27380739143a07287a1b7818471a3714371a0317031403132a0a94084a743a781a790a3b193a273b37587a173a1b781b193a173914387a173a132a0a940914043a781a761a5a675b375b79497a387a375a371a390a3a273a173a65376a2a072635287a173a1a4715471a37153714371a031))).map Grid.toRows)
private def box27686_18_gram1327_run64 : Option (Grid 12) := box27686_18_gram1327_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1327_run64_eq : (box27686_18_gram1327_run32.bind (run row27686Orientation.signs 32 0x617597a321a3b193762132a0a94098409140b375617521a390a3a273b781762132a0a94021a390a3b193a27321739741a031403132a0a9409140b37575a390a380a3a27380739143a07287a1b7818471a3714371a0317031403132a0a94084a743a781a790a3b193a273b37587a173a1b781b193a173914387a173a132a0a940914043a781a761a5a675b375b79497a387a375a371a390a3a273a173a65376a2a072635287a173a1a4715471a37153714371a031)) = box27686_18_gram1327_run64 := by decide +kernel

private def box27686_18_gram1327_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1327_run64.bind (run row27686Orientation.signs 32 0x617597a321a3b193762132a0a94098409140b375617521a390a3a273b781762132a0a94021a390a3b193a27321739741a031403132a0a9409140b37575a390a380a3a27380739143a07287a1b7818471a3714371a0317031403132a0a94084a743a781a790a3b193a273b37587a173a1b781b193))).map Grid.toRows)
private def box27686_18_gram1327_run96 : Option (Grid 12) := box27686_18_gram1327_run96Rows.map Grid.ofRows
private theorem box27686_18_gram1327_run96_eq : (box27686_18_gram1327_run64.bind (run row27686Orientation.signs 32 0x617597a321a3b193762132a0a94098409140b375617521a390a3a273b781762132a0a94021a390a3b193a27321739741a031403132a0a9409140b37575a390a380a3a27380739143a07287a1b7818471a3714371a0317031403132a0a94084a743a781a790a3b193a273b37587a173a1b781b193)) = box27686_18_gram1327_run96 := by decide +kernel

private def box27686_18_gram1327_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1327_run96.bind (run row27686Orientation.signs 26 0x617597a321a3b193762132a0a94098409140b375617521a390a3a273b781762132a0a94021a390a3b193a27321739741a0314031))).map Grid.toRows)
private def box27686_18_gram1327_run128 : Option (Grid 12) := box27686_18_gram1327_run128Rows.map Grid.ofRows
private theorem box27686_18_gram1327_run128_eq : (box27686_18_gram1327_run96.bind (run row27686Orientation.signs 26 0x617597a321a3b193762132a0a94098409140b375617521a390a3a273b781762132a0a94021a390a3b193a27321739741a0314031)) = box27686_18_gram1327_run128 := by decide +kernel

private theorem box27686_18_gram1327_run : box27686_18_gram1326_left.bind (run row27686Orientation.signs 154 0x617597a321a3b193762132a0a94098409140b375617521a390a3a273b781762132a0a94021a390a3b193a27321739741a031403132a0a9409140b37575a390a380a3a27380739143a07287a1b7818471a3714371a0317031403132a0a94084a743a781a790a3b193a273b37587a173a1b781b193a173914387a173a132a0a940914043a781a761a5a675b375b79497a387a375a371a390a3a273a173a65376a2a072635287a173a1a4715471a37153714371a0317031403132a0a94043a781a787a371a390a3b783a2735273a173a653a072635287a173a1a471a3714371a0317031403132a0a94043a781a787a371a3a2735273a1736372a07287a173a1a3714371a0317031403132a0b3a843a781a787a375a371a3a273a173a07287a173a1a471a37153717031327075a371a3a173a3717031) = box27686_18_gram1327_run128 :=
  run_from_eq row27686Orientation.signs 32 122 0x617597a321a3b193762132a0a94098409140b375617521a390a3a273b781762132a0a94021a390a3b193a27321739741a031403132a0a9409140b37575a390a380a3a27380739143a07287a1b7818471a3714371a0317031403132a0a94084a743a781a790a3b193a273b37587a173a1b781b193a173914387a173a132a0a940914043a781a761a5a675b375b79497a387a375a371a390a3a273a173a65376a2a072635287a173a1a4715471a37153714371a0317031403132a0a94043a781a787a371a390a3b783a2735273a173a653a072635287a173a1a471a3714371a0317031403132a0a94043a781a787a371a3a2735273a1736372a07287a173a1a3714371a0317031403132a0b3a843a781a787a375a371a3a273a173a07287a173a1a471a37153717031327075a371a3a173a3717031 box27686_18_gram1327_run0_eq (run_from_eq row27686Orientation.signs 32 90 0x617597a321a3b193762132a0a94098409140b375617521a390a3a273b781762132a0a94021a390a3b193a27321739741a031403132a0a9409140b37575a390a380a3a27380739143a07287a1b7818471a3714371a0317031403132a0a94084a743a781a790a3b193a273b37587a173a1b781b193a173914387a173a132a0a940914043a781a761a5a675b375b79497a387a375a371a390a3a273a173a65376a2a072635287a173a1a4715471a37153714371a0317031403132a0a94043a781a787a371a390a3b783a2735273a173a653a072635287a173a1a471a3714371a0317031403132a0a94043a781a787a371a3a2735273 box27686_18_gram1327_run32_eq (run_from_eq row27686Orientation.signs 32 58 0x617597a321a3b193762132a0a94098409140b375617521a390a3a273b781762132a0a94021a390a3b193a27321739741a031403132a0a9409140b37575a390a380a3a27380739143a07287a1b7818471a3714371a0317031403132a0a94084a743a781a790a3b193a273b37587a173a1b781b193a173914387a173a132a0a940914043a781a761a5a675b375b79497a387a375a371a390a3a273a173a65376a2a072635287a173a1a4715471a37153714371a031 box27686_18_gram1327_run64_eq (run_from_eq row27686Orientation.signs 32 26 0x617597a321a3b193762132a0a94098409140b375617521a390a3a273b781762132a0a94021a390a3b193a27321739741a031403132a0a9409140b37575a390a380a3a27380739143a07287a1b7818471a3714371a0317031403132a0a94084a743a781a790a3b193a273b37587a173a1b781b193 box27686_18_gram1327_run96_eq (box27686_18_gram1327_run128_eq))))

private def box27686_18_gram1327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1327_run128 0 0 3 7 (29524598352762) false).map Grid.toRows)
private def box27686_18_gram1327_left : Option (Grid 12) := box27686_18_gram1327_leftRows.map Grid.ofRows
private theorem box27686_18_gram1327_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1327_run128 0 0 3 7 (29524598352762) false = box27686_18_gram1327_left := by decide +kernel

private def box27686_18_gram1327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1327_run128 0 0 3 7 (29524598352762) true).map Grid.toRows)
private def box27686_18_gram1327_right : Option (Grid 12) := box27686_18_gram1327_rightRows.map Grid.ofRows
private theorem box27686_18_gram1327_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1327_run128 0 0 3 7 (29524598352762) true = box27686_18_gram1327_right := by decide +kernel

private def box27686_18_gram1328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1327_left.bind (run row27686Orientation.signs 32 0x917661a576959675976596a375a3a653765395439143a63276325471a37153714371974132a0a940914063b943a795b6b375637575a371a390a3b573a273a0739143b7819671a3715371437197317031))).map Grid.toRows)
private def box27686_18_gram1328_run0 : Option (Grid 12) := box27686_18_gram1328_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1328_run0_eq : (box27686_18_gram1327_left.bind (run row27686Orientation.signs 32 0x917661a576959675976596a375a3a653765395439143a63276325471a37153714371974132a0a940914063b943a795b6b375637575a371a390a3b573a273a0739143b7819671a3715371437197317031)) = box27686_18_gram1328_run0 := by decide +kernel

private def box27686_18_gram1328_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1328_run0.bind (run row27686Orientation.signs 8 0x917661a576959675976596a375a3a653))).map Grid.toRows)
private def box27686_18_gram1328_run32 : Option (Grid 12) := box27686_18_gram1328_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1328_run32_eq : (box27686_18_gram1328_run0.bind (run row27686Orientation.signs 8 0x917661a576959675976596a375a3a653)) = box27686_18_gram1328_run32 := by decide +kernel

private theorem box27686_18_gram1328_run : box27686_18_gram1327_left.bind (run row27686Orientation.signs 40 0x917661a576959675976596a375a3a653765395439143a63276325471a37153714371974132a0a940914063b943a795b6b375637575a371a390a3b573a273a0739143b7819671a3715371437197317031) = box27686_18_gram1328_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x917661a576959675976596a375a3a653765395439143a63276325471a37153714371974132a0a940914063b943a795b6b375637575a371a390a3b573a273a0739143b7819671a3715371437197317031 box27686_18_gram1328_run0_eq (box27686_18_gram1328_run32_eq)

def box27686_18_gram1328 : Tree 12 := .close 40 0x917661a576959675976596a375a3a653765395439143a63276325471a37153714371974132a0a940914063b943a795b6b375637575a371a390a3b573a273a0739143b7819671a3715371437197317031
private theorem box27686_18_gram1328_checked : box27686_18_gram1328.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1327_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1328_run (by decide +kernel)

private def box27686_18_gram1329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1327_right.bind (run row27686Orientation.signs 32 0x76546493968376537632647154715371437186b963b996b843a798b6b3756375617596a375a371a3a673a6537632b781a471a3715371862132a0a940984086b963b981a7b3756375617587a375a371a321a390a380a3a2738273a17321738073a072b7819671a37153716451973170317621))).map Grid.toRows)
private def box27686_18_gram1329_run0 : Option (Grid 12) := box27686_18_gram1329_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1329_run0_eq : (box27686_18_gram1327_right.bind (run row27686Orientation.signs 32 0x76546493968376537632647154715371437186b963b996b843a798b6b3756375617596a375a371a3a673a6537632b781a471a3715371862132a0a940984086b963b981a7b3756375617587a375a371a321a390a380a3a2738273a17321738073a072b7819671a37153716451973170317621)) = box27686_18_gram1329_run0 := by decide +kernel

private def box27686_18_gram1329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1329_run0.bind (run row27686Orientation.signs 25 0x76546493968376537632647154715371437186b963b996b843a798b6b3756375617596a375a371a3a673a6537632b781a471))).map Grid.toRows)
private def box27686_18_gram1329_run32 : Option (Grid 12) := box27686_18_gram1329_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1329_run32_eq : (box27686_18_gram1329_run0.bind (run row27686Orientation.signs 25 0x76546493968376537632647154715371437186b963b996b843a798b6b3756375617596a375a371a3a673a6537632b781a471)) = box27686_18_gram1329_run32 := by decide +kernel

private theorem box27686_18_gram1329_run : box27686_18_gram1327_right.bind (run row27686Orientation.signs 57 0x76546493968376537632647154715371437186b963b996b843a798b6b3756375617596a375a371a3a673a6537632b781a471a3715371862132a0a940984086b963b981a7b3756375617587a375a371a321a390a380a3a2738273a17321738073a072b7819671a37153716451973170317621) = box27686_18_gram1329_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x76546493968376537632647154715371437186b963b996b843a798b6b3756375617596a375a371a3a673a6537632b781a471a3715371862132a0a940984086b963b981a7b3756375617587a375a371a321a390a380a3a2738273a17321738073a072b7819671a37153716451973170317621 box27686_18_gram1329_run0_eq (box27686_18_gram1329_run32_eq)

def box27686_18_gram1329 : Tree 12 := .close 57 0x76546493968376537632647154715371437186b963b996b843a798b6b3756375617596a375a371a3a673a6537632b781a471a3715371862132a0a940984086b963b981a7b3756375617587a375a371a321a390a380a3a2738273a17321738073a072b7819671a37153716451973170317621
private theorem box27686_18_gram1329_checked : box27686_18_gram1329.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1327_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1329_run (by decide +kernel)

def box27686_18_gram1327 : Tree 12 := .split 154 0x617597a321a3b193762132a0a94098409140b375617521a390a3a273b781762132a0a94021a390a3b193a27321739741a031403132a0a9409140b37575a390a380a3a27380739143a07287a1b7818471a3714371a0317031403132a0a94084a743a781a790a3b193a273b37587a173a1b781b193a173914387a173a132a0a940914043a781a761a5a675b375b79497a387a375a371a390a3a273a173a65376a2a072635287a173a1a4715471a37153714371a0317031403132a0a94043a781a787a371a390a3b783a2735273a173a653a072635287a173a1a471a3714371a0317031403132a0a94043a781a787a371a3a2735273a1736372a07287a173a1a3714371a0317031403132a0b3a843a781a787a375a371a3a273a173a07287a173a1a471a37153717031327075a371a3a173a3717031 3 7 (29524598352762) box27686_18_gram1328 box27686_18_gram1329
private theorem box27686_18_gram1327_checked : box27686_18_gram1327.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1326_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1327_run box27686_18_gram1327_left_eq box27686_18_gram1327_right_eq box27686_18_gram1328_checked box27686_18_gram1329_checked

private def box27686_18_gram1330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1326_right.bind (run row27686Orientation.signs 5 0x32707031a17575a371a3))).map Grid.toRows)
private def box27686_18_gram1330_run0 : Option (Grid 12) := box27686_18_gram1330_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1330_run0_eq : (box27686_18_gram1326_right.bind (run row27686Orientation.signs 5 0x32707031a17575a371a3)) = box27686_18_gram1330_run0 := by decide +kernel

private theorem box27686_18_gram1330_run : box27686_18_gram1326_right.bind (run row27686Orientation.signs 5 0x32707031a17575a371a3) = box27686_18_gram1330_run0 :=
  box27686_18_gram1330_run0_eq

private def box27686_18_gram1330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1330_run0 0 0 1 7 (-49210034083629) false).map Grid.toRows)
private def box27686_18_gram1330_left : Option (Grid 12) := box27686_18_gram1330_leftRows.map Grid.ofRows
private theorem box27686_18_gram1330_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1330_run0 0 0 1 7 (-49210034083629) false = box27686_18_gram1330_left := by decide +kernel

private def box27686_18_gram1330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1330_run0 0 0 1 7 (-49210034083629) true).map Grid.toRows)
private def box27686_18_gram1330_right : Option (Grid 12) := box27686_18_gram1330_rightRows.map Grid.ofRows
private theorem box27686_18_gram1330_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1330_run0 0 0 1 7 (-49210034083629) true = box27686_18_gram1330_right := by decide +kernel

private def box27686_18_gram1331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1330_left.bind (run row27686Orientation.signs 4 0xa273a072a3717031))).map Grid.toRows)
private def box27686_18_gram1331_run0 : Option (Grid 12) := box27686_18_gram1331_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1331_run0_eq : (box27686_18_gram1330_left.bind (run row27686Orientation.signs 4 0xa273a072a3717031)) = box27686_18_gram1331_run0 := by decide +kernel

private theorem box27686_18_gram1331_run : box27686_18_gram1330_left.bind (run row27686Orientation.signs 4 0xa273a072a3717031) = box27686_18_gram1331_run0 :=
  box27686_18_gram1331_run0_eq

private def box27686_18_gram1331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1331_run0 0 0 1 10 (175319639580121) false).map Grid.toRows)
private def box27686_18_gram1331_left : Option (Grid 12) := box27686_18_gram1331_leftRows.map Grid.ofRows
private theorem box27686_18_gram1331_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1331_run0 0 0 1 10 (175319639580121) false = box27686_18_gram1331_left := by decide +kernel

private def box27686_18_gram1331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1331_run0 0 0 1 10 (175319639580121) true).map Grid.toRows)
private def box27686_18_gram1331_right : Option (Grid 12) := box27686_18_gram1331_rightRows.map Grid.ofRows
private theorem box27686_18_gram1331_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1331_run0 0 0 1 10 (175319639580121) true = box27686_18_gram1331_right := by decide +kernel

private def box27686_18_gram1332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1331_left.bind (run row27686Orientation.signs 5 0x43a7a67575a1a47132a0))).map Grid.toRows)
private def box27686_18_gram1332_run0 : Option (Grid 12) := box27686_18_gram1332_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1332_run0_eq : (box27686_18_gram1331_left.bind (run row27686Orientation.signs 5 0x43a7a67575a1a47132a0)) = box27686_18_gram1332_run0 := by decide +kernel

private theorem box27686_18_gram1332_run : box27686_18_gram1331_left.bind (run row27686Orientation.signs 5 0x43a7a67575a1a47132a0) = box27686_18_gram1332_run0 :=
  box27686_18_gram1332_run0_eq

private def box27686_18_gram1332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1332_run0 0 0 3 7 (52482361949914) false).map Grid.toRows)
private def box27686_18_gram1332_left : Option (Grid 12) := box27686_18_gram1332_leftRows.map Grid.ofRows
private theorem box27686_18_gram1332_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1332_run0 0 0 3 7 (52482361949914) false = box27686_18_gram1332_left := by decide +kernel

private def box27686_18_gram1332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1332_run0 0 0 3 7 (52482361949914) true).map Grid.toRows)
private def box27686_18_gram1332_right : Option (Grid 12) := box27686_18_gram1332_rightRows.map Grid.ofRows
private theorem box27686_18_gram1332_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1332_run0 0 0 3 7 (52482361949914) true = box27686_18_gram1332_right := by decide +kernel

private def box27686_18_gram1333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1332_left.bind (run row27686Orientation.signs 32 0x61a58273a62132a0a94021a761a521a390a3a273a62132a061a5a67521a3a2732173a65376a26472635242a032a0a94084a781a7a2735273637287a15371a031403132a043a787a375a381a3a273a072a371537143717031))).map Grid.toRows)
private def box27686_18_gram1333_run0 : Option (Grid 12) := box27686_18_gram1333_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1333_run0_eq : (box27686_18_gram1332_left.bind (run row27686Orientation.signs 32 0x61a58273a62132a0a94021a761a521a390a3a273a62132a061a5a67521a3a2732173a65376a26472635242a032a0a94084a781a7a2735273637287a15371a031403132a043a787a375a381a3a273a072a371537143717031)) = box27686_18_gram1333_run0 := by decide +kernel

private def box27686_18_gram1333_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1333_run0.bind (run row27686Orientation.signs 12 0x61a58273a62132a0a94021a761a521a390a3a273a62132a0))).map Grid.toRows)
private def box27686_18_gram1333_run32 : Option (Grid 12) := box27686_18_gram1333_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1333_run32_eq : (box27686_18_gram1333_run0.bind (run row27686Orientation.signs 12 0x61a58273a62132a0a94021a761a521a390a3a273a62132a0)) = box27686_18_gram1333_run32 := by decide +kernel

private theorem box27686_18_gram1333_run : box27686_18_gram1332_left.bind (run row27686Orientation.signs 44 0x61a58273a62132a0a94021a761a521a390a3a273a62132a061a5a67521a3a2732173a65376a26472635242a032a0a94084a781a7a2735273637287a15371a031403132a043a787a375a381a3a273a072a371537143717031) = box27686_18_gram1333_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x61a58273a62132a0a94021a761a521a390a3a273a62132a061a5a67521a3a2732173a65376a26472635242a032a0a94084a781a7a2735273637287a15371a031403132a043a787a375a381a3a273a072a371537143717031 box27686_18_gram1333_run0_eq (box27686_18_gram1333_run32_eq)

private def box27686_18_gram1333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1333_run32 0 0 1 7 (-59261235146829) false).map Grid.toRows)
private def box27686_18_gram1333_left : Option (Grid 12) := box27686_18_gram1333_leftRows.map Grid.ofRows
private theorem box27686_18_gram1333_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1333_run32 0 0 1 7 (-59261235146829) false = box27686_18_gram1333_left := by decide +kernel

private def box27686_18_gram1333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1333_run32 0 0 1 7 (-59261235146829) true).map Grid.toRows)
private def box27686_18_gram1333_right : Option (Grid 12) := box27686_18_gram1333_rightRows.map Grid.ofRows
private theorem box27686_18_gram1333_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1333_run32 0 0 1 7 (-59261235146829) true = box27686_18_gram1333_right := by decide +kernel

private def box27686_18_gram1334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1333_left.bind (run row27686Orientation.signs 32 0x7691768196719761762186b996b821a798b6617597a375a3a273217391439671537197318621762132a0a9409840914043a721a7617597a375a381a390a380a3a273217380739143a072a4718471a3715371437170317621))).map Grid.toRows)
private def box27686_18_gram1334_run0 : Option (Grid 12) := box27686_18_gram1334_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1334_run0_eq : (box27686_18_gram1333_left.bind (run row27686Orientation.signs 32 0x7691768196719761762186b996b821a798b6617597a375a3a273217391439671537197318621762132a0a9409840914043a721a7617597a375a381a390a380a3a273217380739143a072a4718471a3715371437170317621)) = box27686_18_gram1334_run0 := by decide +kernel

private def box27686_18_gram1334_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1334_run0.bind (run row27686Orientation.signs 12 0x7691768196719761762186b996b821a798b6617597a375a3))).map Grid.toRows)
private def box27686_18_gram1334_run32 : Option (Grid 12) := box27686_18_gram1334_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1334_run32_eq : (box27686_18_gram1334_run0.bind (run row27686Orientation.signs 12 0x7691768196719761762186b996b821a798b6617597a375a3)) = box27686_18_gram1334_run32 := by decide +kernel

private theorem box27686_18_gram1334_run : box27686_18_gram1333_left.bind (run row27686Orientation.signs 44 0x7691768196719761762186b996b821a798b6617597a375a3a273217391439671537197318621762132a0a9409840914043a721a7617597a375a381a390a380a3a273217380739143a072a4718471a3715371437170317621) = box27686_18_gram1334_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x7691768196719761762186b996b821a798b6617597a375a3a273217391439671537197318621762132a0a9409840914043a721a7617597a375a381a390a380a3a273217380739143a072a4718471a3715371437170317621 box27686_18_gram1334_run0_eq (box27686_18_gram1334_run32_eq)

def box27686_18_gram1334 : Tree 12 := .close 44 0x7691768196719761762186b996b821a798b6617597a375a3a273217391439671537197318621762132a0a9409840914043a721a7617597a375a381a390a380a3a273217380739143a072a4718471a3715371437170317621
private theorem box27686_18_gram1334_checked : box27686_18_gram1334.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1333_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1334_run (by decide +kernel)

private def box27686_18_gram1335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1333_right.bind (run row27686Orientation.signs 32 0x6490648086b960a996b898b690a380a380a19671847164719731a0314031a621862176216021a94098409140821081a721a7617587a375a321a390a380a3a27380739143a07287a18471a3715371437170317621))).map Grid.toRows)
private def box27686_18_gram1335_run0 : Option (Grid 12) := box27686_18_gram1335_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1335_run0_eq : (box27686_18_gram1333_right.bind (run row27686Orientation.signs 32 0x6490648086b960a996b898b690a380a380a19671847164719731a0314031a621862176216021a94098409140821081a721a7617587a375a321a390a380a3a27380739143a07287a18471a3715371437170317621)) = box27686_18_gram1335_run0 := by decide +kernel

private def box27686_18_gram1335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1335_run0.bind (run row27686Orientation.signs 10 0x6490648086b960a996b898b690a380a380a19671))).map Grid.toRows)
private def box27686_18_gram1335_run32 : Option (Grid 12) := box27686_18_gram1335_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1335_run32_eq : (box27686_18_gram1335_run0.bind (run row27686Orientation.signs 10 0x6490648086b960a996b898b690a380a380a19671)) = box27686_18_gram1335_run32 := by decide +kernel

private theorem box27686_18_gram1335_run : box27686_18_gram1333_right.bind (run row27686Orientation.signs 42 0x6490648086b960a996b898b690a380a380a19671847164719731a0314031a621862176216021a94098409140821081a721a7617587a375a321a390a380a3a27380739143a07287a18471a3715371437170317621) = box27686_18_gram1335_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x6490648086b960a996b898b690a380a380a19671847164719731a0314031a621862176216021a94098409140821081a721a7617587a375a321a390a380a3a27380739143a07287a18471a3715371437170317621 box27686_18_gram1335_run0_eq (box27686_18_gram1335_run32_eq)

def box27686_18_gram1335 : Tree 12 := .close 42 0x6490648086b960a996b898b690a380a380a19671847164719731a0314031a621862176216021a94098409140821081a721a7617587a375a321a390a380a3a27380739143a07287a18471a3715371437170317621
private theorem box27686_18_gram1335_checked : box27686_18_gram1335.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1333_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1335_run (by decide +kernel)

def box27686_18_gram1333 : Tree 12 := .split 44 0x61a58273a62132a0a94021a761a521a390a3a273a62132a061a5a67521a3a2732173a65376a26472635242a032a0a94084a781a7a2735273637287a15371a031403132a043a787a375a381a3a273a072a371537143717031 1 7 (-59261235146829) box27686_18_gram1334 box27686_18_gram1335
private theorem box27686_18_gram1333_checked : box27686_18_gram1333.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1332_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1333_run box27686_18_gram1333_left_eq box27686_18_gram1333_right_eq box27686_18_gram1334_checked box27686_18_gram1335_checked

private def box27686_18_gram1336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1332_right.bind (run row27686Orientation.signs 32 0x61a576a2a62161a5a62161a5a62121a761a5a2732173a62132a021a761a5a2732173a653635232a0a273527332a0a273637287a1a031403132a0a273a072a37153717031))).map Grid.toRows)
private def box27686_18_gram1336_run0 : Option (Grid 12) := box27686_18_gram1336_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1336_run0_eq : (box27686_18_gram1332_right.bind (run row27686Orientation.signs 32 0x61a576a2a62161a5a62161a5a62121a761a5a2732173a62132a021a761a5a2732173a653635232a0a273527332a0a273637287a1a031403132a0a273a072a37153717031)) = box27686_18_gram1336_run0 := by decide +kernel

private def box27686_18_gram1336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1336_run0.bind (run row27686Orientation.signs 2 0x61a576a2))).map Grid.toRows)
private def box27686_18_gram1336_run32 : Option (Grid 12) := box27686_18_gram1336_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1336_run32_eq : (box27686_18_gram1336_run0.bind (run row27686Orientation.signs 2 0x61a576a2)) = box27686_18_gram1336_run32 := by decide +kernel

private theorem box27686_18_gram1336_run : box27686_18_gram1332_right.bind (run row27686Orientation.signs 34 0x61a576a2a62161a5a62161a5a62121a761a5a2732173a62132a021a761a5a2732173a653635232a0a273527332a0a273637287a1a031403132a0a273a072a37153717031) = box27686_18_gram1336_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x61a576a2a62161a5a62161a5a62121a761a5a2732173a62132a021a761a5a2732173a653635232a0a273527332a0a273637287a1a031403132a0a273a072a37153717031 box27686_18_gram1336_run0_eq (box27686_18_gram1336_run32_eq)

private def box27686_18_gram1336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1336_run32 0 0 1 7 (-59261235146829) false).map Grid.toRows)
private def box27686_18_gram1336_left : Option (Grid 12) := box27686_18_gram1336_leftRows.map Grid.ofRows
private theorem box27686_18_gram1336_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1336_run32 0 0 1 7 (-59261235146829) false = box27686_18_gram1336_left := by decide +kernel

private def box27686_18_gram1336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1336_run32 0 0 1 7 (-59261235146829) true).map Grid.toRows)
private def box27686_18_gram1336_right : Option (Grid 12) := box27686_18_gram1336_rightRows.map Grid.ofRows
private theorem box27686_18_gram1336_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1336_run32 0 0 1 7 (-59261235146829) true = box27686_18_gram1336_right := by decide +kernel

private def box27686_18_gram1337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1336_left.bind (run row27686Orientation.signs 32 0x96b898b69671862176219840974091402130321086b921a7617597a390a3a273827380a196718471974197314031762132a0a94098402130321084a732a721a7617587a381a380a3a27321739143a07275a1a471a371437170317621))).map Grid.toRows)
private def box27686_18_gram1337_run0 : Option (Grid 12) := box27686_18_gram1337_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1337_run0_eq : (box27686_18_gram1336_left.bind (run row27686Orientation.signs 32 0x96b898b69671862176219840974091402130321086b921a7617597a390a3a273827380a196718471974197314031762132a0a94098402130321084a732a721a7617587a381a380a3a27321739143a07275a1a471a371437170317621)) = box27686_18_gram1337_run0 := by decide +kernel

private def box27686_18_gram1337_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1337_run0.bind (run row27686Orientation.signs 14 0x96b898b69671862176219840974091402130321086b921a7617597a3))).map Grid.toRows)
private def box27686_18_gram1337_run32 : Option (Grid 12) := box27686_18_gram1337_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1337_run32_eq : (box27686_18_gram1337_run0.bind (run row27686Orientation.signs 14 0x96b898b69671862176219840974091402130321086b921a7617597a3)) = box27686_18_gram1337_run32 := by decide +kernel

private theorem box27686_18_gram1337_run : box27686_18_gram1336_left.bind (run row27686Orientation.signs 46 0x96b898b69671862176219840974091402130321086b921a7617597a390a3a273827380a196718471974197314031762132a0a94098402130321084a732a721a7617587a381a380a3a27321739143a07275a1a471a371437170317621) = box27686_18_gram1337_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x96b898b69671862176219840974091402130321086b921a7617597a390a3a273827380a196718471974197314031762132a0a94098402130321084a732a721a7617587a381a380a3a27321739143a07275a1a471a371437170317621 box27686_18_gram1337_run0_eq (box27686_18_gram1337_run32_eq)

def box27686_18_gram1337 : Tree 12 := .close 46 0x96b898b69671862176219840974091402130321086b921a7617597a390a3a273827380a196718471974197314031762132a0a94098402130321084a732a721a7617587a381a380a3a27321739143a07275a1a471a371437170317621
private theorem box27686_18_gram1337_checked : box27686_18_gram1337.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1336_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1337_run (by decide +kernel)

private def box27686_18_gram1338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1336_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371))).map Grid.toRows)
private def box27686_18_gram1338_run0 : Option (Grid 12) := box27686_18_gram1338_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1338_run0_eq : (box27686_18_gram1336_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371)) = box27686_18_gram1338_run0 := by decide +kernel

private theorem box27686_18_gram1338_run : box27686_18_gram1336_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371) = box27686_18_gram1338_run0 :=
  box27686_18_gram1338_run0_eq

def box27686_18_gram1338 : Tree 12 := .close 5 0x312032a721a7a273a371
private theorem box27686_18_gram1338_checked : box27686_18_gram1338.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1336_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1338_run (by decide +kernel)

def box27686_18_gram1336 : Tree 12 := .split 34 0x61a576a2a62161a5a62161a5a62121a761a5a2732173a62132a021a761a5a2732173a653635232a0a273527332a0a273637287a1a031403132a0a273a072a37153717031 1 7 (-59261235146829) box27686_18_gram1337 box27686_18_gram1338
private theorem box27686_18_gram1336_checked : box27686_18_gram1336.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1332_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1336_run box27686_18_gram1336_left_eq box27686_18_gram1336_right_eq box27686_18_gram1337_checked box27686_18_gram1338_checked

def box27686_18_gram1332 : Tree 12 := .split 5 0x43a7a67575a1a47132a0 3 7 (52482361949914) box27686_18_gram1333 box27686_18_gram1336
private theorem box27686_18_gram1332_checked : box27686_18_gram1332.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1331_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1332_run box27686_18_gram1332_left_eq box27686_18_gram1332_right_eq box27686_18_gram1333_checked box27686_18_gram1336_checked

private def box27686_18_gram1339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1331_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_18_gram1339_run0 : Option (Grid 12) := box27686_18_gram1339_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1339_run0_eq : (box27686_18_gram1331_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_18_gram1339_run0 := by decide +kernel

private theorem box27686_18_gram1339_run : box27686_18_gram1331_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_18_gram1339_run0 :=
  box27686_18_gram1339_run0_eq

def box27686_18_gram1339 : Tree 12 := .close 1 0xa031
private theorem box27686_18_gram1339_checked : box27686_18_gram1339.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1331_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1339_run (by decide +kernel)

def box27686_18_gram1331 : Tree 12 := .split 4 0xa273a072a3717031 1 10 (175319639580121) box27686_18_gram1332 box27686_18_gram1339
private theorem box27686_18_gram1331_checked : box27686_18_gram1331.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1330_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1331_run box27686_18_gram1331_left_eq box27686_18_gram1331_right_eq box27686_18_gram1332_checked box27686_18_gram1339_checked

private def box27686_18_gram1340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1330_right.bind (run row27686Orientation.signs 19 0xa372a231a3212130321032a721a721a3a27373a1a37132a0a17571a3a273a07273a1a3717031))).map Grid.toRows)
private def box27686_18_gram1340_run0 : Option (Grid 12) := box27686_18_gram1340_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1340_run0_eq : (box27686_18_gram1330_right.bind (run row27686Orientation.signs 19 0xa372a231a3212130321032a721a721a3a27373a1a37132a0a17571a3a273a07273a1a3717031)) = box27686_18_gram1340_run0 := by decide +kernel

private theorem box27686_18_gram1340_run : box27686_18_gram1330_right.bind (run row27686Orientation.signs 19 0xa372a231a3212130321032a721a721a3a27373a1a37132a0a17571a3a273a07273a1a3717031) = box27686_18_gram1340_run0 :=
  box27686_18_gram1340_run0_eq

def box27686_18_gram1340 : Tree 12 := .close 19 0xa372a231a3212130321032a721a721a3a27373a1a37132a0a17571a3a273a07273a1a3717031
private theorem box27686_18_gram1340_checked : box27686_18_gram1340.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1330_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1340_run (by decide +kernel)

def box27686_18_gram1330 : Tree 12 := .split 5 0x32707031a17575a371a3 1 7 (-49210034083629) box27686_18_gram1331 box27686_18_gram1340
private theorem box27686_18_gram1330_checked : box27686_18_gram1330.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1326_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1330_run box27686_18_gram1330_left_eq box27686_18_gram1330_right_eq box27686_18_gram1331_checked box27686_18_gram1340_checked

def box27686_18_gram1326 : Tree 12 := .split 4 0x70a2a031a273a351 3 7 (40573503311110) box27686_18_gram1327 box27686_18_gram1330
theorem box27686_18_gram1326_checked : box27686_18_gram1326.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1190_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1326_run box27686_18_gram1326_left_eq box27686_18_gram1326_right_eq box27686_18_gram1327_checked box27686_18_gram1330_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
