module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram3226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3218_right.bind (run row27686Orientation.signs 4 0x507375a154a17031))).map Grid.toRows)
private def box27686_31_gram3226_run0 : Option (Grid 12) := box27686_31_gram3226_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3226_run0_eq : (box27686_31_gram3218_right.bind (run row27686Orientation.signs 4 0x507375a154a17031)) = box27686_31_gram3226_run0 := by decide +kernel

private theorem box27686_31_gram3226_run : box27686_31_gram3218_right.bind (run row27686Orientation.signs 4 0x507375a154a17031) = box27686_31_gram3226_run0 :=
  box27686_31_gram3226_run0_eq

private def box27686_31_gram3226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3226_run0 0 0 3 7 (74960377582070) false).map Grid.toRows)
private def box27686_31_gram3226_left : Option (Grid 12) := box27686_31_gram3226_leftRows.map Grid.ofRows
private theorem box27686_31_gram3226_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3226_run0 0 0 3 7 (74960377582070) false = box27686_31_gram3226_left := by decide +kernel

private def box27686_31_gram3226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3226_run0 0 0 3 7 (74960377582070) true).map Grid.toRows)
private def box27686_31_gram3226_right : Option (Grid 12) := box27686_31_gram3226_rightRows.map Grid.ofRows
private theorem box27686_31_gram3226_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3226_run0 0 0 3 7 (74960377582070) true = box27686_31_gram3226_right := by decide +kernel

private def box27686_31_gram3227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3226_left.bind (run row27686Orientation.signs 21 0x762121a761a5a2737653635252732173a65363525031327032a752736372a072a3715371437170313270))).map Grid.toRows)
private def box27686_31_gram3227_run0 : Option (Grid 12) := box27686_31_gram3227_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3227_run0_eq : (box27686_31_gram3226_left.bind (run row27686Orientation.signs 21 0x762121a761a5a2737653635252732173a65363525031327032a752736372a072a3715371437170313270)) = box27686_31_gram3227_run0 := by decide +kernel

private theorem box27686_31_gram3227_run : box27686_31_gram3226_left.bind (run row27686Orientation.signs 21 0x762121a761a5a2737653635252732173a65363525031327032a752736372a072a3715371437170313270) = box27686_31_gram3227_run0 :=
  box27686_31_gram3227_run0_eq

private def box27686_31_gram3227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3227_run0 0 0 1 10 (148073848626440) false).map Grid.toRows)
private def box27686_31_gram3227_left : Option (Grid 12) := box27686_31_gram3227_leftRows.map Grid.ofRows
private theorem box27686_31_gram3227_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3227_run0 0 0 1 10 (148073848626440) false = box27686_31_gram3227_left := by decide +kernel

private def box27686_31_gram3227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3227_run0 0 0 1 10 (148073848626440) true).map Grid.toRows)
private def box27686_31_gram3227_right : Option (Grid 12) := box27686_31_gram3227_rightRows.map Grid.ofRows
private theorem box27686_31_gram3227_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3227_run0 0 0 1 10 (148073848626440) true = box27686_31_gram3227_right := by decide +kernel

private def box27686_31_gram3228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3227_left.bind (run row27686Orientation.signs 9 0x403132a06175a27387a175a182a1a371a051))).map Grid.toRows)
private def box27686_31_gram3228_run0 : Option (Grid 12) := box27686_31_gram3228_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3228_run0_eq : (box27686_31_gram3227_left.bind (run row27686Orientation.signs 9 0x403132a06175a27387a175a182a1a371a051)) = box27686_31_gram3228_run0 := by decide +kernel

private theorem box27686_31_gram3228_run : box27686_31_gram3227_left.bind (run row27686Orientation.signs 9 0x403132a06175a27387a175a182a1a371a051) = box27686_31_gram3228_run0 :=
  box27686_31_gram3228_run0_eq

private def box27686_31_gram3228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3228_run0 0 0 1 7 (-57611850238481) false).map Grid.toRows)
private def box27686_31_gram3228_left : Option (Grid 12) := box27686_31_gram3228_leftRows.map Grid.ofRows
private theorem box27686_31_gram3228_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3228_run0 0 0 1 7 (-57611850238481) false = box27686_31_gram3228_left := by decide +kernel

private def box27686_31_gram3228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3228_run0 0 0 1 7 (-57611850238481) true).map Grid.toRows)
private def box27686_31_gram3228_right : Option (Grid 12) := box27686_31_gram3228_rightRows.map Grid.ofRows
private theorem box27686_31_gram3228_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3228_run0 0 0 1 7 (-57611850238481) true = box27686_31_gram3228_right := by decide +kernel

private def box27686_31_gram3229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3228_left.bind (run row27686Orientation.signs 29 0x86b996b898b69843967197318621762182a09840213084a743a732a781a721a7617587a380a3a273a0739143a07275a1a471a371437170317621))).map Grid.toRows)
private def box27686_31_gram3229_run0 : Option (Grid 12) := box27686_31_gram3229_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3229_run0_eq : (box27686_31_gram3228_left.bind (run row27686Orientation.signs 29 0x86b996b898b69843967197318621762182a09840213084a743a732a781a721a7617587a380a3a273a0739143a07275a1a471a371437170317621)) = box27686_31_gram3229_run0 := by decide +kernel

private theorem box27686_31_gram3229_run : box27686_31_gram3228_left.bind (run row27686Orientation.signs 29 0x86b996b898b69843967197318621762182a09840213084a743a732a781a721a7617587a380a3a273a0739143a07275a1a471a371437170317621) = box27686_31_gram3229_run0 :=
  box27686_31_gram3229_run0_eq

def box27686_31_gram3229 : Tree 12 := .close 29 0x86b996b898b69843967197318621762182a09840213084a743a732a781a721a7617587a380a3a273a0739143a07275a1a471a371437170317621
private theorem box27686_31_gram3229_checked : box27686_31_gram3229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3228_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3229_run (by decide +kernel)

private def box27686_31_gram3230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3228_right.bind (run row27686Orientation.signs 28 0x86b996b898b6987387a1967197318621762198a082a0a940213032a721a7617587a380a3a27391439043a07275a1a471a371437170317621))).map Grid.toRows)
private def box27686_31_gram3230_run0 : Option (Grid 12) := box27686_31_gram3230_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3230_run0_eq : (box27686_31_gram3228_right.bind (run row27686Orientation.signs 28 0x86b996b898b6987387a1967197318621762198a082a0a940213032a721a7617587a380a3a27391439043a07275a1a471a371437170317621)) = box27686_31_gram3230_run0 := by decide +kernel

private theorem box27686_31_gram3230_run : box27686_31_gram3228_right.bind (run row27686Orientation.signs 28 0x86b996b898b6987387a1967197318621762198a082a0a940213032a721a7617587a380a3a27391439043a07275a1a471a371437170317621) = box27686_31_gram3230_run0 :=
  box27686_31_gram3230_run0_eq

def box27686_31_gram3230 : Tree 12 := .close 28 0x86b996b898b6987387a1967197318621762198a082a0a940213032a721a7617587a380a3a27391439043a07275a1a471a371437170317621
private theorem box27686_31_gram3230_checked : box27686_31_gram3230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3228_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3230_run (by decide +kernel)

def box27686_31_gram3228 : Tree 12 := .split 9 0x403132a06175a27387a175a182a1a371a051 1 7 (-57611850238481) box27686_31_gram3229 box27686_31_gram3230
private theorem box27686_31_gram3228_checked : box27686_31_gram3228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3227_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3228_run box27686_31_gram3228_left_eq box27686_31_gram3228_right_eq box27686_31_gram3229_checked box27686_31_gram3230_checked

private def box27686_31_gram3231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3227_right.bind (run row27686Orientation.signs 32 0x81b6b17661a5b175b764b4936493b193b783a673817387637632643186b963b996b8b39898b6b58686b996b898b685a19671647163718621762198409740213086b984a798b661a590a381a287a19671a6218621762132a0a94098409740213086b984a721a798b661a590a38573a2738273807381a287a19671a6218621762132a0a94098409740213086b984a721a798b661a590a3a2738273807381a270a287a19671a05197315031a6218621762132a0a94098409740213084a721a76175a2738273817380739143904387a153714031762132a0213043a732a721a7617587a3a27375a180a1a471a371a051))).map Grid.toRows)
private def box27686_31_gram3231_run0 : Option (Grid 12) := box27686_31_gram3231_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3231_run0_eq : (box27686_31_gram3227_right.bind (run row27686Orientation.signs 32 0x81b6b17661a5b175b764b4936493b193b783a673817387637632643186b963b996b8b39898b6b58686b996b898b685a19671647163718621762198409740213086b984a798b661a590a381a287a19671a6218621762132a0a94098409740213086b984a721a798b661a590a38573a2738273807381a287a19671a6218621762132a0a94098409740213086b984a721a798b661a590a3a2738273807381a270a287a19671a05197315031a6218621762132a0a94098409740213084a721a76175a2738273817380739143904387a153714031762132a0213043a732a721a7617587a3a27375a180a1a471a371a051)) = box27686_31_gram3231_run0 := by decide +kernel

private def box27686_31_gram3231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3231_run0.bind (run row27686Orientation.signs 32 0x81b6b17661a5b175b764b4936493b193b783a673817387637632643186b963b996b8b39898b6b58686b996b898b685a19671647163718621762198409740213086b984a798b661a590a381a287a19671a6218621762132a0a94098409740213086b984a721a798b661a590a38573a2738273807381a287a19671a6218621762132a0a94098409740213086b984a721a798b661a590a3a2738273807381a270a287a19671a05197315031a6218621))).map Grid.toRows)
private def box27686_31_gram3231_run32 : Option (Grid 12) := box27686_31_gram3231_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3231_run32_eq : (box27686_31_gram3231_run0.bind (run row27686Orientation.signs 32 0x81b6b17661a5b175b764b4936493b193b783a673817387637632643186b963b996b8b39898b6b58686b996b898b685a19671647163718621762198409740213086b984a798b661a590a381a287a19671a6218621762132a0a94098409740213086b984a721a798b661a590a38573a2738273807381a287a19671a6218621762132a0a94098409740213086b984a721a798b661a590a3a2738273807381a270a287a19671a05197315031a6218621)) = box27686_31_gram3231_run32 := by decide +kernel

private def box27686_31_gram3231_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3231_run32.bind (run row27686Orientation.signs 32 0x81b6b17661a5b175b764b4936493b193b783a673817387637632643186b963b996b8b39898b6b58686b996b898b685a19671647163718621762198409740213086b984a798b661a590a381a287a19671a6218621762132a0a94098409740213086b984a721a798b661a590a38573))).map Grid.toRows)
private def box27686_31_gram3231_run64 : Option (Grid 12) := box27686_31_gram3231_run64Rows.map Grid.ofRows
private theorem box27686_31_gram3231_run64_eq : (box27686_31_gram3231_run32.bind (run row27686Orientation.signs 32 0x81b6b17661a5b175b764b4936493b193b783a673817387637632643186b963b996b8b39898b6b58686b996b898b685a19671647163718621762198409740213086b984a798b661a590a381a287a19671a6218621762132a0a94098409740213086b984a721a798b661a590a38573)) = box27686_31_gram3231_run64 := by decide +kernel

private def box27686_31_gram3231_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3231_run64.bind (run row27686Orientation.signs 23 0x81b6b17661a5b175b764b4936493b193b783a673817387637632643186b963b996b8b39898b6b58686b996b898b6))).map Grid.toRows)
private def box27686_31_gram3231_run96 : Option (Grid 12) := box27686_31_gram3231_run96Rows.map Grid.ofRows
private theorem box27686_31_gram3231_run96_eq : (box27686_31_gram3231_run64.bind (run row27686Orientation.signs 23 0x81b6b17661a5b175b764b4936493b193b783a673817387637632643186b963b996b8b39898b6b58686b996b898b6)) = box27686_31_gram3231_run96 := by decide +kernel

private theorem box27686_31_gram3231_run : box27686_31_gram3227_right.bind (run row27686Orientation.signs 119 0x81b6b17661a5b175b764b4936493b193b783a673817387637632643186b963b996b8b39898b6b58686b996b898b685a19671647163718621762198409740213086b984a798b661a590a381a287a19671a6218621762132a0a94098409740213086b984a721a798b661a590a38573a2738273807381a287a19671a6218621762132a0a94098409740213086b984a721a798b661a590a3a2738273807381a270a287a19671a05197315031a6218621762132a0a94098409740213084a721a76175a2738273817380739143904387a153714031762132a0213043a732a721a7617587a3a27375a180a1a471a371a051) = box27686_31_gram3231_run96 :=
  run_from_eq row27686Orientation.signs 32 87 0x81b6b17661a5b175b764b4936493b193b783a673817387637632643186b963b996b8b39898b6b58686b996b898b685a19671647163718621762198409740213086b984a798b661a590a381a287a19671a6218621762132a0a94098409740213086b984a721a798b661a590a38573a2738273807381a287a19671a6218621762132a0a94098409740213086b984a721a798b661a590a3a2738273807381a270a287a19671a05197315031a6218621762132a0a94098409740213084a721a76175a2738273817380739143904387a153714031762132a0213043a732a721a7617587a3a27375a180a1a471a371a051 box27686_31_gram3231_run0_eq (run_from_eq row27686Orientation.signs 32 55 0x81b6b17661a5b175b764b4936493b193b783a673817387637632643186b963b996b8b39898b6b58686b996b898b685a19671647163718621762198409740213086b984a798b661a590a381a287a19671a6218621762132a0a94098409740213086b984a721a798b661a590a38573a2738273807381a287a19671a6218621762132a0a94098409740213086b984a721a798b661a590a3a2738273807381a270a287a19671a05197315031a6218621 box27686_31_gram3231_run32_eq (run_from_eq row27686Orientation.signs 32 23 0x81b6b17661a5b175b764b4936493b193b783a673817387637632643186b963b996b8b39898b6b58686b996b898b685a19671647163718621762198409740213086b984a798b661a590a381a287a19671a6218621762132a0a94098409740213086b984a721a798b661a590a38573 box27686_31_gram3231_run64_eq (box27686_31_gram3231_run96_eq)))

def box27686_31_gram3231 : Tree 12 := .close 119 0x81b6b17661a5b175b764b4936493b193b783a673817387637632643186b963b996b8b39898b6b58686b996b898b685a19671647163718621762198409740213086b984a798b661a590a381a287a19671a6218621762132a0a94098409740213086b984a721a798b661a590a38573a2738273807381a287a19671a6218621762132a0a94098409740213086b984a721a798b661a590a3a2738273807381a270a287a19671a05197315031a6218621762132a0a94098409740213084a721a76175a2738273817380739143904387a153714031762132a0213043a732a721a7617587a3a27375a180a1a471a371a051
private theorem box27686_31_gram3231_checked : box27686_31_gram3231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3227_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3231_run (by decide +kernel)

def box27686_31_gram3227 : Tree 12 := .split 21 0x762121a761a5a2737653635252732173a65363525031327032a752736372a072a3715371437170313270 1 10 (148073848626440) box27686_31_gram3228 box27686_31_gram3231
private theorem box27686_31_gram3227_checked : box27686_31_gram3227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3226_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3227_run box27686_31_gram3227_left_eq box27686_31_gram3227_right_eq box27686_31_gram3228_checked box27686_31_gram3231_checked

private def box27686_31_gram3232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3226_right.bind (run row27686Orientation.signs 17 0x64516175762176536352615221305273327032a7a2736372a072a371537170313270))).map Grid.toRows)
private def box27686_31_gram3232_run0 : Option (Grid 12) := box27686_31_gram3232_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3232_run0_eq : (box27686_31_gram3226_right.bind (run row27686Orientation.signs 17 0x64516175762176536352615221305273327032a7a2736372a072a371537170313270)) = box27686_31_gram3232_run0 := by decide +kernel

private theorem box27686_31_gram3232_run : box27686_31_gram3226_right.bind (run row27686Orientation.signs 17 0x64516175762176536352615221305273327032a7a2736372a072a371537170313270) = box27686_31_gram3232_run0 :=
  box27686_31_gram3232_run0_eq

private def box27686_31_gram3232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3232_run0 0 0 1 10 (148073848626440) false).map Grid.toRows)
private def box27686_31_gram3232_left : Option (Grid 12) := box27686_31_gram3232_leftRows.map Grid.ofRows
private theorem box27686_31_gram3232_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3232_run0 0 0 1 10 (148073848626440) false = box27686_31_gram3232_left := by decide +kernel

private def box27686_31_gram3232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3232_run0 0 0 1 10 (148073848626440) true).map Grid.toRows)
private def box27686_31_gram3232_right : Option (Grid 12) := box27686_31_gram3232_rightRows.map Grid.ofRows
private theorem box27686_31_gram3232_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3232_run0 0 0 1 10 (148073848626440) true = box27686_31_gram3232_right := by decide +kernel

private def box27686_31_gram3233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3232_left.bind (run row27686Orientation.signs 4 0x61a54031a62143a7))).map Grid.toRows)
private def box27686_31_gram3233_run0 : Option (Grid 12) := box27686_31_gram3233_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3233_run0_eq : (box27686_31_gram3232_left.bind (run row27686Orientation.signs 4 0x61a54031a62143a7)) = box27686_31_gram3233_run0 := by decide +kernel

private theorem box27686_31_gram3233_run : box27686_31_gram3232_left.bind (run row27686Orientation.signs 4 0x61a54031a62143a7) = box27686_31_gram3233_run0 :=
  box27686_31_gram3233_run0_eq

private def box27686_31_gram3233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3233_run0 0 0 1 7 (-57611850238481) false).map Grid.toRows)
private def box27686_31_gram3233_left : Option (Grid 12) := box27686_31_gram3233_leftRows.map Grid.ofRows
private theorem box27686_31_gram3233_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3233_run0 0 0 1 7 (-57611850238481) false = box27686_31_gram3233_left := by decide +kernel

private def box27686_31_gram3233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3233_run0 0 0 1 7 (-57611850238481) true).map Grid.toRows)
private def box27686_31_gram3233_right : Option (Grid 12) := box27686_31_gram3233_rightRows.map Grid.ofRows
private theorem box27686_31_gram3233_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3233_run0 0 0 1 7 (-57611850238481) true = box27686_31_gram3233_right := by decide +kernel

private def box27686_31_gram3234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3233_left.bind (run row27686Orientation.signs 22 0x96b898b6984396718671974176219840213084a743a732a7617587a380a38073914375a1a471a37143717621))).map Grid.toRows)
private def box27686_31_gram3234_run0 : Option (Grid 12) := box27686_31_gram3234_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3234_run0_eq : (box27686_31_gram3233_left.bind (run row27686Orientation.signs 22 0x96b898b6984396718671974176219840213084a743a732a7617587a380a38073914375a1a471a37143717621)) = box27686_31_gram3234_run0 := by decide +kernel

private theorem box27686_31_gram3234_run : box27686_31_gram3233_left.bind (run row27686Orientation.signs 22 0x96b898b6984396718671974176219840213084a743a732a7617587a380a38073914375a1a471a37143717621) = box27686_31_gram3234_run0 :=
  box27686_31_gram3234_run0_eq

def box27686_31_gram3234 : Tree 12 := .close 22 0x96b898b6984396718671974176219840213084a743a732a7617587a380a38073914375a1a471a37143717621
private theorem box27686_31_gram3234_checked : box27686_31_gram3234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3233_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3234_run (by decide +kernel)

private def box27686_31_gram3235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3233_right.bind (run row27686Orientation.signs 27 0x96b898b686739671637197317621632198402130321084a732a721a7617587a3a27380739143904387a175a1a471a371437170317621))).map Grid.toRows)
private def box27686_31_gram3235_run0 : Option (Grid 12) := box27686_31_gram3235_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3235_run0_eq : (box27686_31_gram3233_right.bind (run row27686Orientation.signs 27 0x96b898b686739671637197317621632198402130321084a732a721a7617587a3a27380739143904387a175a1a471a371437170317621)) = box27686_31_gram3235_run0 := by decide +kernel

private theorem box27686_31_gram3235_run : box27686_31_gram3233_right.bind (run row27686Orientation.signs 27 0x96b898b686739671637197317621632198402130321084a732a721a7617587a3a27380739143904387a175a1a471a371437170317621) = box27686_31_gram3235_run0 :=
  box27686_31_gram3235_run0_eq

def box27686_31_gram3235 : Tree 12 := .close 27 0x96b898b686739671637197317621632198402130321084a732a721a7617587a3a27380739143904387a175a1a471a371437170317621
private theorem box27686_31_gram3235_checked : box27686_31_gram3235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3233_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3235_run (by decide +kernel)

def box27686_31_gram3233 : Tree 12 := .split 4 0x61a54031a62143a7 1 7 (-57611850238481) box27686_31_gram3234 box27686_31_gram3235
private theorem box27686_31_gram3233_checked : box27686_31_gram3233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3232_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3233_run box27686_31_gram3233_left_eq box27686_31_gram3233_right_eq box27686_31_gram3234_checked box27686_31_gram3235_checked

private def box27686_31_gram3236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3232_right.bind (run row27686Orientation.signs 32 0x81b6b176b764b493b193b783914381a2b162647143a721a7b3a661a587a3a273a372a6716371a6218621762163212130321021a761a5a2738273a671762132a0213032a721a7617587a3a27375a1a471a371a0517621))).map Grid.toRows)
private def box27686_31_gram3236_run0 : Option (Grid 12) := box27686_31_gram3236_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3236_run0_eq : (box27686_31_gram3232_right.bind (run row27686Orientation.signs 32 0x81b6b176b764b493b193b783914381a2b162647143a721a7b3a661a587a3a273a372a6716371a6218621762163212130321021a761a5a2738273a671762132a0213032a721a7617587a3a27375a1a471a371a0517621)) = box27686_31_gram3236_run0 := by decide +kernel

private def box27686_31_gram3236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3236_run0.bind (run row27686Orientation.signs 11 0x81b6b176b764b493b193b783914381a2b162647143a7))).map Grid.toRows)
private def box27686_31_gram3236_run32 : Option (Grid 12) := box27686_31_gram3236_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3236_run32_eq : (box27686_31_gram3236_run0.bind (run row27686Orientation.signs 11 0x81b6b176b764b493b193b783914381a2b162647143a7)) = box27686_31_gram3236_run32 := by decide +kernel

private theorem box27686_31_gram3236_run : box27686_31_gram3232_right.bind (run row27686Orientation.signs 43 0x81b6b176b764b493b193b783914381a2b162647143a721a7b3a661a587a3a273a372a6716371a6218621762163212130321021a761a5a2738273a671762132a0213032a721a7617587a3a27375a1a471a371a0517621) = box27686_31_gram3236_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x81b6b176b764b493b193b783914381a2b162647143a721a7b3a661a587a3a273a372a6716371a6218621762163212130321021a761a5a2738273a671762132a0213032a721a7617587a3a27375a1a471a371a0517621 box27686_31_gram3236_run0_eq (box27686_31_gram3236_run32_eq)

def box27686_31_gram3236 : Tree 12 := .close 43 0x81b6b176b764b493b193b783914381a2b162647143a721a7b3a661a587a3a273a372a6716371a6218621762163212130321021a761a5a2738273a671762132a0213032a721a7617587a3a27375a1a471a371a0517621
private theorem box27686_31_gram3236_checked : box27686_31_gram3236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3232_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3236_run (by decide +kernel)

def box27686_31_gram3232 : Tree 12 := .split 17 0x64516175762176536352615221305273327032a7a2736372a072a371537170313270 1 10 (148073848626440) box27686_31_gram3233 box27686_31_gram3236
private theorem box27686_31_gram3232_checked : box27686_31_gram3232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3226_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3232_run box27686_31_gram3232_left_eq box27686_31_gram3232_right_eq box27686_31_gram3233_checked box27686_31_gram3236_checked

def box27686_31_gram3226 : Tree 12 := .split 4 0x507375a154a17031 3 7 (74960377582070) box27686_31_gram3227 box27686_31_gram3232
theorem box27686_31_gram3226_checked : box27686_31_gram3226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3218_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3226_run box27686_31_gram3226_left_eq box27686_31_gram3226_right_eq box27686_31_gram3227_checked box27686_31_gram3232_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
