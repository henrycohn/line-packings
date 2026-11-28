module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram2036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1778_right.bind (run row27686Orientation.signs 10 0x70a2a031a17575a371a3a37171a373a1a471a371))).map Grid.toRows)
private def box27686_25_gram2036_run0 : Option (Grid 12) := box27686_25_gram2036_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2036_run0_eq : (box27686_25_gram1778_right.bind (run row27686Orientation.signs 10 0x70a2a031a17575a371a3a37171a373a1a471a371)) = box27686_25_gram2036_run0 := by decide +kernel

private theorem box27686_25_gram2036_run : box27686_25_gram1778_right.bind (run row27686Orientation.signs 10 0x70a2a031a17575a371a3a37171a373a1a471a371) = box27686_25_gram2036_run0 :=
  box27686_25_gram2036_run0_eq

private def box27686_25_gram2036_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2036_run0 0 0 3 7 (49401254145986) false).map Grid.toRows)
private def box27686_25_gram2036_left : Option (Grid 12) := box27686_25_gram2036_leftRows.map Grid.ofRows
private theorem box27686_25_gram2036_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2036_run0 0 0 3 7 (49401254145986) false = box27686_25_gram2036_left := by decide +kernel

private def box27686_25_gram2036_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2036_run0 0 0 3 7 (49401254145986) true).map Grid.toRows)
private def box27686_25_gram2036_right : Option (Grid 12) := box27686_25_gram2036_rightRows.map Grid.ofRows
private theorem box27686_25_gram2036_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2036_run0 0 0 3 7 (49401254145986) true = box27686_25_gram2036_right := by decide +kernel

private def box27686_25_gram2037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2036_left.bind (run row27686Orientation.signs 32 0x81b6b1766175b1939143b78143718621762143a721a7b375b175617575a391a381a371a321a3a2738273a17373a1b781b571a471a3715371762132a0a94021a761a5a675b18487a375a381a371a321a390a3b193a273a173a6539143a072635287a173a1b781a4718471a3715371a031703132a0a940914084a743a7b794b38497a375a3a2735273a173904376a26372a07287a173a1a471a37153714371a931a0317031403132a0a94084a743a781a787a375a371a3a273a1739143a07287a173a1a471a37153714371a03170314031327043a775a381a371a3a173a3717031))).map Grid.toRows)
private def box27686_25_gram2037_run0 : Option (Grid 12) := box27686_25_gram2037_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2037_run0_eq : (box27686_25_gram2036_left.bind (run row27686Orientation.signs 32 0x81b6b1766175b1939143b78143718621762143a721a7b375b175617575a391a381a371a321a3a2738273a17373a1b781b571a471a3715371762132a0a94021a761a5a675b18487a375a381a371a321a390a3b193a273a173a6539143a072635287a173a1b781a4718471a3715371a031703132a0a940914084a743a7b794b38497a375a3a2735273a173904376a26372a07287a173a1a471a37153714371a931a0317031403132a0a94084a743a781a787a375a371a3a273a1739143a07287a173a1a471a37153714371a03170314031327043a775a381a371a3a173a3717031)) = box27686_25_gram2037_run0 := by decide +kernel

private def box27686_25_gram2037_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2037_run0.bind (run row27686Orientation.signs 32 0x81b6b1766175b1939143b78143718621762143a721a7b375b175617575a391a381a371a321a3a2738273a17373a1b781b571a471a3715371762132a0a94021a761a5a675b18487a375a381a371a321a390a3b193a273a173a6539143a072635287a173a1b781a4718471a3715371a031703132a0a940914084a743a7b794b38497a375a3a2735273a173904376a26372a07287a173a1a471a37153714371a931))).map Grid.toRows)
private def box27686_25_gram2037_run32 : Option (Grid 12) := box27686_25_gram2037_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2037_run32_eq : (box27686_25_gram2037_run0.bind (run row27686Orientation.signs 32 0x81b6b1766175b1939143b78143718621762143a721a7b375b175617575a391a381a371a321a3a2738273a17373a1b781b571a471a3715371762132a0a94021a761a5a675b18487a375a381a371a321a390a3b193a273a173a6539143a072635287a173a1b781a4718471a3715371a031703132a0a940914084a743a7b794b38497a375a3a2735273a173904376a26372a07287a173a1a471a37153714371a931)) = box27686_25_gram2037_run32 := by decide +kernel

private def box27686_25_gram2037_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2037_run32.bind (run row27686Orientation.signs 32 0x81b6b1766175b1939143b78143718621762143a721a7b375b175617575a391a381a371a321a3a2738273a17373a1b781b571a471a3715371762132a0a94021a761a5a675b18487a375a381a371a321a390a3b193a273a173a6539143a0726352))).map Grid.toRows)
private def box27686_25_gram2037_run64 : Option (Grid 12) := box27686_25_gram2037_run64Rows.map Grid.ofRows
private theorem box27686_25_gram2037_run64_eq : (box27686_25_gram2037_run32.bind (run row27686Orientation.signs 32 0x81b6b1766175b1939143b78143718621762143a721a7b375b175617575a391a381a371a321a3a2738273a17373a1b781b571a471a3715371762132a0a94021a761a5a675b18487a375a381a371a321a390a3b193a273a173a6539143a0726352)) = box27686_25_gram2037_run64 := by decide +kernel

private def box27686_25_gram2037_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2037_run64.bind (run row27686Orientation.signs 16 0x81b6b1766175b1939143b78143718621762143a721a7b375b175617575a391a3))).map Grid.toRows)
private def box27686_25_gram2037_run96 : Option (Grid 12) := box27686_25_gram2037_run96Rows.map Grid.ofRows
private theorem box27686_25_gram2037_run96_eq : (box27686_25_gram2037_run64.bind (run row27686Orientation.signs 16 0x81b6b1766175b1939143b78143718621762143a721a7b375b175617575a391a3)) = box27686_25_gram2037_run96 := by decide +kernel

private theorem box27686_25_gram2037_run : box27686_25_gram2036_left.bind (run row27686Orientation.signs 112 0x81b6b1766175b1939143b78143718621762143a721a7b375b175617575a391a381a371a321a3a2738273a17373a1b781b571a471a3715371762132a0a94021a761a5a675b18487a375a381a371a321a390a3b193a273a173a6539143a072635287a173a1b781a4718471a3715371a031703132a0a940914084a743a7b794b38497a375a3a2735273a173904376a26372a07287a173a1a471a37153714371a931a0317031403132a0a94084a743a781a787a375a371a3a273a1739143a07287a173a1a471a37153714371a03170314031327043a775a381a371a3a173a3717031) = box27686_25_gram2037_run96 :=
  run_from_eq row27686Orientation.signs 32 80 0x81b6b1766175b1939143b78143718621762143a721a7b375b175617575a391a381a371a321a3a2738273a17373a1b781b571a471a3715371762132a0a94021a761a5a675b18487a375a381a371a321a390a3b193a273a173a6539143a072635287a173a1b781a4718471a3715371a031703132a0a940914084a743a7b794b38497a375a3a2735273a173904376a26372a07287a173a1a471a37153714371a931a0317031403132a0a94084a743a781a787a375a371a3a273a1739143a07287a173a1a471a37153714371a03170314031327043a775a381a371a3a173a3717031 box27686_25_gram2037_run0_eq (run_from_eq row27686Orientation.signs 32 48 0x81b6b1766175b1939143b78143718621762143a721a7b375b175617575a391a381a371a321a3a2738273a17373a1b781b571a471a3715371762132a0a94021a761a5a675b18487a375a381a371a321a390a3b193a273a173a6539143a072635287a173a1b781a4718471a3715371a031703132a0a940914084a743a7b794b38497a375a3a2735273a173904376a26372a07287a173a1a471a37153714371a931 box27686_25_gram2037_run32_eq (run_from_eq row27686Orientation.signs 32 16 0x81b6b1766175b1939143b78143718621762143a721a7b375b175617575a391a381a371a321a3a2738273a17373a1b781b571a471a3715371762132a0a94021a761a5a675b18487a375a381a371a321a390a3b193a273a173a6539143a0726352 box27686_25_gram2037_run64_eq (box27686_25_gram2037_run96_eq)))

def box27686_25_gram2037 : Tree 12 := .close 112 0x81b6b1766175b1939143b78143718621762143a721a7b375b175617575a391a381a371a321a3a2738273a17373a1b781b571a471a3715371762132a0a94021a761a5a675b18487a375a381a371a321a390a3b193a273a173a6539143a072635287a173a1b781a4718471a3715371a031703132a0a940914084a743a7b794b38497a375a3a2735273a173904376a26372a07287a173a1a471a37153714371a931a0317031403132a0a94084a743a781a787a375a371a3a273a1739143a07287a173a1a471a37153714371a03170314031327043a775a381a371a3a173a3717031
private theorem box27686_25_gram2037_checked : box27686_25_gram2037.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2036_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2037_run (by decide +kernel)

private def box27686_25_gram2038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2036_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_25_gram2038_run0 : Option (Grid 12) := box27686_25_gram2038_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2038_run0_eq : (box27686_25_gram2036_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_25_gram2038_run0 := by decide +kernel

private theorem box27686_25_gram2038_run : box27686_25_gram2036_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_25_gram2038_run0 :=
  box27686_25_gram2038_run0_eq

private def box27686_25_gram2038_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2038_run0 0 0 1 10 (176622227179782) false).map Grid.toRows)
private def box27686_25_gram2038_left : Option (Grid 12) := box27686_25_gram2038_leftRows.map Grid.ofRows
private theorem box27686_25_gram2038_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2038_run0 0 0 1 10 (176622227179782) false = box27686_25_gram2038_left := by decide +kernel

private def box27686_25_gram2038_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2038_run0 0 0 1 10 (176622227179782) true).map Grid.toRows)
private def box27686_25_gram2038_right : Option (Grid 12) := box27686_25_gram2038_rightRows.map Grid.ofRows
private theorem box27686_25_gram2038_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2038_run0 0 0 1 10 (176622227179782) true = box27686_25_gram2038_right := by decide +kernel

private def box27686_25_gram2039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2038_left.bind (run row27686Orientation.signs 1 0x3270))).map Grid.toRows)
private def box27686_25_gram2039_run0 : Option (Grid 12) := box27686_25_gram2039_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2039_run0_eq : (box27686_25_gram2038_left.bind (run row27686Orientation.signs 1 0x3270)) = box27686_25_gram2039_run0 := by decide +kernel

private theorem box27686_25_gram2039_run : box27686_25_gram2038_left.bind (run row27686Orientation.signs 1 0x3270) = box27686_25_gram2039_run0 :=
  box27686_25_gram2039_run0_eq

private def box27686_25_gram2039_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2039_run0 0 0 1 7 (-58166850241623) false).map Grid.toRows)
private def box27686_25_gram2039_left : Option (Grid 12) := box27686_25_gram2039_leftRows.map Grid.ofRows
private theorem box27686_25_gram2039_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2039_run0 0 0 1 7 (-58166850241623) false = box27686_25_gram2039_left := by decide +kernel

private def box27686_25_gram2039_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2039_run0 0 0 1 7 (-58166850241623) true).map Grid.toRows)
private def box27686_25_gram2039_right : Option (Grid 12) := box27686_25_gram2039_rightRows.map Grid.ofRows
private theorem box27686_25_gram2039_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2039_run0 0 0 1 7 (-58166850241623) true = box27686_25_gram2039_right := by decide +kernel

private def box27686_25_gram2040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2039_left.bind (run row27686Orientation.signs 13 0x76a270a232a0a27387a1a031403143a7a07275a1a471a3717031))).map Grid.toRows)
private def box27686_25_gram2040_run0 : Option (Grid 12) := box27686_25_gram2040_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2040_run0_eq : (box27686_25_gram2039_left.bind (run row27686Orientation.signs 13 0x76a270a232a0a27387a1a031403143a7a07275a1a471a3717031)) = box27686_25_gram2040_run0 := by decide +kernel

private theorem box27686_25_gram2040_run : box27686_25_gram2039_left.bind (run row27686Orientation.signs 13 0x76a270a232a0a27387a1a031403143a7a07275a1a471a3717031) = box27686_25_gram2040_run0 :=
  box27686_25_gram2040_run0_eq

private def box27686_25_gram2040_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2040_run0 0 0 3 7 (58156099449945) false).map Grid.toRows)
private def box27686_25_gram2040_left : Option (Grid 12) := box27686_25_gram2040_leftRows.map Grid.ofRows
private theorem box27686_25_gram2040_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2040_run0 0 0 3 7 (58156099449945) false = box27686_25_gram2040_left := by decide +kernel

private def box27686_25_gram2040_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2040_run0 0 0 3 7 (58156099449945) true).map Grid.toRows)
private def box27686_25_gram2040_right : Option (Grid 12) := box27686_25_gram2040_rightRows.map Grid.ofRows
private theorem box27686_25_gram2040_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2040_run0 0 0 3 7 (58156099449945) true = box27686_25_gram2040_right := by decide +kernel

private def box27686_25_gram2041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2040_left.bind (run row27686Orientation.signs 32 0x108380728162826186b996b898b661a598739671a62186217621974086b921a7617597a375a321a390a39873a273827370a296715371762132a0a9409740914021a761a5a67597a375a321a390a3a27370a2a62132a0a940984084a721a761a5a67521a390a380a3a273a6539143635287a180a15371a031403132a0a94043a787a375a381a3a27352736372a072a3715371437170313270))).map Grid.toRows)
private def box27686_25_gram2041_run0 : Option (Grid 12) := box27686_25_gram2041_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2041_run0_eq : (box27686_25_gram2040_left.bind (run row27686Orientation.signs 32 0x108380728162826186b996b898b661a598739671a62186217621974086b921a7617597a375a321a390a39873a273827370a296715371762132a0a9409740914021a761a5a67597a375a321a390a3a27370a2a62132a0a940984084a721a761a5a67521a390a380a3a273a6539143635287a180a15371a031403132a0a94043a787a375a381a3a27352736372a072a3715371437170313270)) = box27686_25_gram2041_run0 := by decide +kernel

private def box27686_25_gram2041_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2041_run0.bind (run row27686Orientation.signs 32 0x108380728162826186b996b898b661a598739671a62186217621974086b921a7617597a375a321a390a39873a273827370a296715371762132a0a9409740914021a761a5a67597a375a321a390a3a27370a2a62132a0a940))).map Grid.toRows)
private def box27686_25_gram2041_run32 : Option (Grid 12) := box27686_25_gram2041_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2041_run32_eq : (box27686_25_gram2041_run0.bind (run row27686Orientation.signs 32 0x108380728162826186b996b898b661a598739671a62186217621974086b921a7617597a375a321a390a39873a273827370a296715371762132a0a9409740914021a761a5a67597a375a321a390a3a27370a2a62132a0a940)) = box27686_25_gram2041_run32 := by decide +kernel

private def box27686_25_gram2041_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2041_run32.bind (run row27686Orientation.signs 12 0x108380728162826186b996b898b661a598739671a6218621))).map Grid.toRows)
private def box27686_25_gram2041_run64 : Option (Grid 12) := box27686_25_gram2041_run64Rows.map Grid.ofRows
private theorem box27686_25_gram2041_run64_eq : (box27686_25_gram2041_run32.bind (run row27686Orientation.signs 12 0x108380728162826186b996b898b661a598739671a6218621)) = box27686_25_gram2041_run64 := by decide +kernel

private theorem box27686_25_gram2041_run : box27686_25_gram2040_left.bind (run row27686Orientation.signs 76 0x108380728162826186b996b898b661a598739671a62186217621974086b921a7617597a375a321a390a39873a273827370a296715371762132a0a9409740914021a761a5a67597a375a321a390a3a27370a2a62132a0a940984084a721a761a5a67521a390a380a3a273a6539143635287a180a15371a031403132a0a94043a787a375a381a3a27352736372a072a3715371437170313270) = box27686_25_gram2041_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x108380728162826186b996b898b661a598739671a62186217621974086b921a7617597a375a321a390a39873a273827370a296715371762132a0a9409740914021a761a5a67597a375a321a390a3a27370a2a62132a0a940984084a721a761a5a67521a390a380a3a273a6539143635287a180a15371a031403132a0a94043a787a375a381a3a27352736372a072a3715371437170313270 box27686_25_gram2041_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x108380728162826186b996b898b661a598739671a62186217621974086b921a7617597a375a321a390a39873a273827370a296715371762132a0a9409740914021a761a5a67597a375a321a390a3a27370a2a62132a0a940 box27686_25_gram2041_run32_eq (box27686_25_gram2041_run64_eq))

def box27686_25_gram2041 : Tree 12 := .close 76 0x108380728162826186b996b898b661a598739671a62186217621974086b921a7617597a375a321a390a39873a273827370a296715371762132a0a9409740914021a761a5a67597a375a321a390a3a27370a2a62132a0a940984084a721a761a5a67521a390a380a3a273a6539143635287a180a15371a031403132a0a94043a787a375a381a3a27352736372a072a3715371437170313270
private theorem box27686_25_gram2041_checked : box27686_25_gram2041.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2040_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2041_run (by decide +kernel)

private def box27686_25_gram2042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2040_right.bind (run row27686Orientation.signs 32 0x96b898b69671862186b996b898b661a59671a6218621762197402130321021a76175a273827376212130321021a761a597a3a27382a1a621a94098402130321021a761a580a3a273a653914370a2635280a18471a031403132a0213084a743a732a787a381a3a27352736372a072a3715371437170313270))).map Grid.toRows)
private def box27686_25_gram2042_run0 : Option (Grid 12) := box27686_25_gram2042_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2042_run0_eq : (box27686_25_gram2040_right.bind (run row27686Orientation.signs 32 0x96b898b69671862186b996b898b661a59671a6218621762197402130321021a76175a273827376212130321021a761a597a3a27382a1a621a94098402130321021a761a580a3a273a653914370a2635280a18471a031403132a0213084a743a732a787a381a3a27352736372a072a3715371437170313270)) = box27686_25_gram2042_run0 := by decide +kernel

private def box27686_25_gram2042_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2042_run0.bind (run row27686Orientation.signs 28 0x96b898b69671862186b996b898b661a59671a6218621762197402130321021a76175a273827376212130321021a761a597a3a27382a1a621))).map Grid.toRows)
private def box27686_25_gram2042_run32 : Option (Grid 12) := box27686_25_gram2042_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2042_run32_eq : (box27686_25_gram2042_run0.bind (run row27686Orientation.signs 28 0x96b898b69671862186b996b898b661a59671a6218621762197402130321021a76175a273827376212130321021a761a597a3a27382a1a621)) = box27686_25_gram2042_run32 := by decide +kernel

private theorem box27686_25_gram2042_run : box27686_25_gram2040_right.bind (run row27686Orientation.signs 60 0x96b898b69671862186b996b898b661a59671a6218621762197402130321021a76175a273827376212130321021a761a597a3a27382a1a621a94098402130321021a761a580a3a273a653914370a2635280a18471a031403132a0213084a743a732a787a381a3a27352736372a072a3715371437170313270) = box27686_25_gram2042_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x96b898b69671862186b996b898b661a59671a6218621762197402130321021a76175a273827376212130321021a761a597a3a27382a1a621a94098402130321021a761a580a3a273a653914370a2635280a18471a031403132a0213084a743a732a787a381a3a27352736372a072a3715371437170313270 box27686_25_gram2042_run0_eq (box27686_25_gram2042_run32_eq)

def box27686_25_gram2042 : Tree 12 := .close 60 0x96b898b69671862186b996b898b661a59671a6218621762197402130321021a76175a273827376212130321021a761a597a3a27382a1a621a94098402130321021a761a580a3a273a653914370a2635280a18471a031403132a0213084a743a732a787a381a3a27352736372a072a3715371437170313270
private theorem box27686_25_gram2042_checked : box27686_25_gram2042.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2040_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2042_run (by decide +kernel)

def box27686_25_gram2040 : Tree 12 := .split 13 0x76a270a232a0a27387a1a031403143a7a07275a1a471a3717031 3 7 (58156099449945) box27686_25_gram2041 box27686_25_gram2042
private theorem box27686_25_gram2040_checked : box27686_25_gram2040.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2039_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2040_run box27686_25_gram2040_left_eq box27686_25_gram2040_right_eq box27686_25_gram2041_checked box27686_25_gram2042_checked

private def box27686_25_gram2043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2039_right.bind (run row27686Orientation.signs 12 0x312032a721a7a273a37132a032a7a273a07273a1a3717031))).map Grid.toRows)
private def box27686_25_gram2043_run0 : Option (Grid 12) := box27686_25_gram2043_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2043_run0_eq : (box27686_25_gram2039_right.bind (run row27686Orientation.signs 12 0x312032a721a7a273a37132a032a7a273a07273a1a3717031)) = box27686_25_gram2043_run0 := by decide +kernel

private theorem box27686_25_gram2043_run : box27686_25_gram2039_right.bind (run row27686Orientation.signs 12 0x312032a721a7a273a37132a032a7a273a07273a1a3717031) = box27686_25_gram2043_run0 :=
  box27686_25_gram2043_run0_eq

def box27686_25_gram2043 : Tree 12 := .close 12 0x312032a721a7a273a37132a032a7a273a07273a1a3717031
private theorem box27686_25_gram2043_checked : box27686_25_gram2043.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2039_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2043_run (by decide +kernel)

def box27686_25_gram2039 : Tree 12 := .split 1 0x3270 1 7 (-58166850241623) box27686_25_gram2040 box27686_25_gram2043
private theorem box27686_25_gram2039_checked : box27686_25_gram2039.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2038_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2039_run box27686_25_gram2039_left_eq box27686_25_gram2039_right_eq box27686_25_gram2040_checked box27686_25_gram2043_checked

private def box27686_25_gram2044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2038_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_25_gram2044_run0 : Option (Grid 12) := box27686_25_gram2044_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2044_run0_eq : (box27686_25_gram2038_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_25_gram2044_run0 := by decide +kernel

private theorem box27686_25_gram2044_run : box27686_25_gram2038_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_25_gram2044_run0 :=
  box27686_25_gram2044_run0_eq

def box27686_25_gram2044 : Tree 12 := .close 1 0xa031
private theorem box27686_25_gram2044_checked : box27686_25_gram2044.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2038_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2044_run (by decide +kernel)

def box27686_25_gram2038 : Tree 12 := .split 1 0x7031 1 10 (176622227179782) box27686_25_gram2039 box27686_25_gram2044
private theorem box27686_25_gram2038_checked : box27686_25_gram2038.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2036_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2038_run box27686_25_gram2038_left_eq box27686_25_gram2038_right_eq box27686_25_gram2039_checked box27686_25_gram2044_checked

def box27686_25_gram2036 : Tree 12 := .split 10 0x70a2a031a17575a371a3a37171a373a1a471a371 3 7 (49401254145986) box27686_25_gram2037 box27686_25_gram2038
theorem box27686_25_gram2036_checked : box27686_25_gram2036.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1778_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2036_run box27686_25_gram2036_left_eq box27686_25_gram2036_right_eq box27686_25_gram2037_checked box27686_25_gram2038_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
