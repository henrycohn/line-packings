module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram2212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2200_right.bind (run row27686Orientation.signs 7 0x61a5a0314031a62143a7a273a371))).map Grid.toRows)
private def box27686_28_gram2212_run0 : Option (Grid 12) := box27686_28_gram2212_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2212_run0_eq : (box27686_28_gram2200_right.bind (run row27686Orientation.signs 7 0x61a5a0314031a62143a7a273a371)) = box27686_28_gram2212_run0 := by decide +kernel

private theorem box27686_28_gram2212_run : box27686_28_gram2200_right.bind (run row27686Orientation.signs 7 0x61a5a0314031a62143a7a273a371) = box27686_28_gram2212_run0 :=
  box27686_28_gram2212_run0_eq

private def box27686_28_gram2212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2212_run0 0 0 1 7 (-39887057426491) false).map Grid.toRows)
private def box27686_28_gram2212_left : Option (Grid 12) := box27686_28_gram2212_leftRows.map Grid.ofRows
private theorem box27686_28_gram2212_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2212_run0 0 0 1 7 (-39887057426491) false = box27686_28_gram2212_left := by decide +kernel

private def box27686_28_gram2212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2212_run0 0 0 1 7 (-39887057426491) true).map Grid.toRows)
private def box27686_28_gram2212_right : Option (Grid 12) := box27686_28_gram2212_rightRows.map Grid.ofRows
private theorem box27686_28_gram2212_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2212_run0 0 0 1 7 (-39887057426491) true = box27686_28_gram2212_right := by decide +kernel

private def box27686_28_gram2213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2212_left.bind (run row27686Orientation.signs 4 0x9574547175a1a471))).map Grid.toRows)
private def box27686_28_gram2213_run0 : Option (Grid 12) := box27686_28_gram2213_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2213_run0_eq : (box27686_28_gram2212_left.bind (run row27686Orientation.signs 4 0x9574547175a1a471)) = box27686_28_gram2213_run0 := by decide +kernel

private theorem box27686_28_gram2213_run : box27686_28_gram2212_left.bind (run row27686Orientation.signs 4 0x9574547175a1a471) = box27686_28_gram2213_run0 :=
  box27686_28_gram2213_run0_eq

private def box27686_28_gram2213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2213_run0 0 0 3 7 (26836568162469) false).map Grid.toRows)
private def box27686_28_gram2213_left : Option (Grid 12) := box27686_28_gram2213_leftRows.map Grid.ofRows
private theorem box27686_28_gram2213_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2213_run0 0 0 3 7 (26836568162469) false = box27686_28_gram2213_left := by decide +kernel

private def box27686_28_gram2213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2213_run0 0 0 3 7 (26836568162469) true).map Grid.toRows)
private def box27686_28_gram2213_right : Option (Grid 12) := box27686_28_gram2213_rightRows.map Grid.ofRows
private theorem box27686_28_gram2213_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2213_run0 0 0 3 7 (26836568162469) true = box27686_28_gram2213_right := by decide +kernel

private def box27686_28_gram2214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2213_left.bind (run row27686Orientation.signs 32 0x7632637161a5827363527632a6212130321061a5a2735273217363522130321052732173a940213032102130321090a321735031a621a94095402130321075a390a353716450a9402130321064a5a97475a381732173a073507391436072703287a15371503140312130321043a787a375a32173a371537143717031))).map Grid.toRows)
private def box27686_28_gram2214_run0 : Option (Grid 12) := box27686_28_gram2214_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2214_run0_eq : (box27686_28_gram2213_left.bind (run row27686Orientation.signs 32 0x7632637161a5827363527632a6212130321061a5a2735273217363522130321052732173a940213032102130321090a321735031a621a94095402130321075a390a353716450a9402130321064a5a97475a381732173a073507391436072703287a15371503140312130321043a787a375a32173a371537143717031)) = box27686_28_gram2214_run0 := by decide +kernel

private def box27686_28_gram2214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2214_run0.bind (run row27686Orientation.signs 30 0x7632637161a5827363527632a6212130321061a5a2735273217363522130321052732173a940213032102130321090a321735031a621a94095402130))).map Grid.toRows)
private def box27686_28_gram2214_run32 : Option (Grid 12) := box27686_28_gram2214_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2214_run32_eq : (box27686_28_gram2214_run0.bind (run row27686Orientation.signs 30 0x7632637161a5827363527632a6212130321061a5a2735273217363522130321052732173a940213032102130321090a321735031a621a94095402130)) = box27686_28_gram2214_run32 := by decide +kernel

private theorem box27686_28_gram2214_run : box27686_28_gram2213_left.bind (run row27686Orientation.signs 62 0x7632637161a5827363527632a6212130321061a5a2735273217363522130321052732173a940213032102130321090a321735031a621a94095402130321075a390a353716450a9402130321064a5a97475a381732173a073507391436072703287a15371503140312130321043a787a375a32173a371537143717031) = box27686_28_gram2214_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x7632637161a5827363527632a6212130321061a5a2735273217363522130321052732173a940213032102130321090a321735031a621a94095402130321075a390a353716450a9402130321064a5a97475a381732173a073507391436072703287a15371503140312130321043a787a375a32173a371537143717031 box27686_28_gram2214_run0_eq (box27686_28_gram2214_run32_eq)

private def box27686_28_gram2214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2214_run32 0 0 1 10 (135870877542342) false).map Grid.toRows)
private def box27686_28_gram2214_left : Option (Grid 12) := box27686_28_gram2214_leftRows.map Grid.ofRows
private theorem box27686_28_gram2214_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2214_run32 0 0 1 10 (135870877542342) false = box27686_28_gram2214_left := by decide +kernel

private def box27686_28_gram2214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2214_run32 0 0 1 10 (135870877542342) true).map Grid.toRows)
private def box27686_28_gram2214_right : Option (Grid 12) := box27686_28_gram2214_rightRows.map Grid.ofRows
private theorem box27686_28_gram2214_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2214_run32 0 0 1 10 (135870877542342) true = box27686_28_gram2214_right := by decide +kernel

private def box27686_28_gram2215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2214_left.bind (run row27686Orientation.signs 16 0x914061a590a385739143a6218621a94043a761a5817387a175a182a1a471a621))).map Grid.toRows)
private def box27686_28_gram2215_run0 : Option (Grid 12) := box27686_28_gram2215_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2215_run0_eq : (box27686_28_gram2214_left.bind (run row27686Orientation.signs 16 0x914061a590a385739143a6218621a94043a761a5817387a175a182a1a471a621)) = box27686_28_gram2215_run0 := by decide +kernel

private theorem box27686_28_gram2215_run : box27686_28_gram2214_left.bind (run row27686Orientation.signs 16 0x914061a590a385739143a6218621a94043a761a5817387a175a182a1a471a621) = box27686_28_gram2215_run0 :=
  box27686_28_gram2215_run0_eq

private def box27686_28_gram2215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2215_run0 0 0 1 7 (-45441405010381) false).map Grid.toRows)
private def box27686_28_gram2215_left : Option (Grid 12) := box27686_28_gram2215_leftRows.map Grid.ofRows
private theorem box27686_28_gram2215_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2215_run0 0 0 1 7 (-45441405010381) false = box27686_28_gram2215_left := by decide +kernel

private def box27686_28_gram2215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2215_run0 0 0 1 7 (-45441405010381) true).map Grid.toRows)
private def box27686_28_gram2215_right : Option (Grid 12) := box27686_28_gram2215_rightRows.map Grid.ofRows
private theorem box27686_28_gram2215_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2215_run0 0 0 1 7 (-45441405010381) true = box27686_28_gram2215_right := by decide +kernel

private def box27686_28_gram2216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2215_left.bind (run row27686Orientation.signs 32 0x61b8b19898b6b193987381739671867197317621984086b9b39884a798b661a587a380a381732173a07380739853954391439671a4715471a3715371437197317031a6217621))).map Grid.toRows)
private def box27686_28_gram2216_run0 : Option (Grid 12) := box27686_28_gram2216_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2216_run0_eq : (box27686_28_gram2215_left.bind (run row27686Orientation.signs 32 0x61b8b19898b6b193987381739671867197317621984086b9b39884a798b661a587a380a381732173a07380739853954391439671a4715471a3715371437197317031a6217621)) = box27686_28_gram2216_run0 := by decide +kernel

private def box27686_28_gram2216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2216_run0.bind (run row27686Orientation.signs 3 0x61b8b19898b6))).map Grid.toRows)
private def box27686_28_gram2216_run32 : Option (Grid 12) := box27686_28_gram2216_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2216_run32_eq : (box27686_28_gram2216_run0.bind (run row27686Orientation.signs 3 0x61b8b19898b6)) = box27686_28_gram2216_run32 := by decide +kernel

private theorem box27686_28_gram2216_run : box27686_28_gram2215_left.bind (run row27686Orientation.signs 35 0x61b8b19898b6b193987381739671867197317621984086b9b39884a798b661a587a380a381732173a07380739853954391439671a4715471a3715371437197317031a6217621) = box27686_28_gram2216_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x61b8b19898b6b193987381739671867197317621984086b9b39884a798b661a587a380a381732173a07380739853954391439671a4715471a3715371437197317031a6217621 box27686_28_gram2216_run0_eq (box27686_28_gram2216_run32_eq)

def box27686_28_gram2216 : Tree 12 := .close 35 0x61b8b19898b6b193987381739671867197317621984086b9b39884a798b661a587a380a381732173a07380739853954391439671a4715471a3715371437197317031a6217621
private theorem box27686_28_gram2216_checked : box27686_28_gram2216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2215_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2216_run (by decide +kernel)

private def box27686_28_gram2217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2215_right.bind (run row27686Orientation.signs 22 0xb265b283b5735273b791b571b371b1766175b794b193b7839143b162763287a175a163715371437197317621))).map Grid.toRows)
private def box27686_28_gram2217_run0 : Option (Grid 12) := box27686_28_gram2217_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2217_run0_eq : (box27686_28_gram2215_right.bind (run row27686Orientation.signs 22 0xb265b283b5735273b791b571b371b1766175b794b193b7839143b162763287a175a163715371437197317621)) = box27686_28_gram2217_run0 := by decide +kernel

private theorem box27686_28_gram2217_run : box27686_28_gram2215_right.bind (run row27686Orientation.signs 22 0xb265b283b5735273b791b571b371b1766175b794b193b7839143b162763287a175a163715371437197317621) = box27686_28_gram2217_run0 :=
  box27686_28_gram2217_run0_eq

def box27686_28_gram2217 : Tree 12 := .close 22 0xb265b283b5735273b791b571b371b1766175b794b193b7839143b162763287a175a163715371437197317621
private theorem box27686_28_gram2217_checked : box27686_28_gram2217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2215_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2217_run (by decide +kernel)

def box27686_28_gram2215 : Tree 12 := .split 16 0x914061a590a385739143a6218621a94043a761a5817387a175a182a1a471a621 1 7 (-45441405010381) box27686_28_gram2216 box27686_28_gram2217
private theorem box27686_28_gram2215_checked : box27686_28_gram2215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2214_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2215_run box27686_28_gram2215_left_eq box27686_28_gram2215_right_eq box27686_28_gram2216_checked box27686_28_gram2217_checked

private def box27686_28_gram2218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2214_right.bind (run row27686Orientation.signs 32 0xa165a67361736352763263b996b8b39898b69853954354718621964086b998b661a5647575a390a38573527381739853954360726052763287a1967154716371537197315031a621862176216490a940914086b998b661a575a390a38573827352738173985397539543914360726352605287a196716471547153719731a0314031a62186217621a940914043a761a587a375a390a38573a27352738173a0739753954387a175a154a182a1a471a371a031a621))).map Grid.toRows)
private def box27686_28_gram2218_run0 : Option (Grid 12) := box27686_28_gram2218_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2218_run0_eq : (box27686_28_gram2214_right.bind (run row27686Orientation.signs 32 0xa165a67361736352763263b996b8b39898b69853954354718621964086b998b661a5647575a390a38573527381739853954360726052763287a1967154716371537197315031a621862176216490a940914086b998b661a575a390a38573827352738173985397539543914360726352605287a196716471547153719731a0314031a62186217621a940914043a761a587a375a390a38573a27352738173a0739753954387a175a154a182a1a471a371a031a621)) = box27686_28_gram2218_run0 := by decide +kernel

private def box27686_28_gram2218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2218_run0.bind (run row27686Orientation.signs 32 0xa165a67361736352763263b996b8b39898b69853954354718621964086b998b661a5647575a390a38573527381739853954360726052763287a1967154716371537197315031a621862176216490a940914086b998b661a575a390a38573827352738173985397539543914360726352605287a1))).map Grid.toRows)
private def box27686_28_gram2218_run32 : Option (Grid 12) := box27686_28_gram2218_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2218_run32_eq : (box27686_28_gram2218_run0.bind (run row27686Orientation.signs 32 0xa165a67361736352763263b996b8b39898b69853954354718621964086b998b661a5647575a390a38573527381739853954360726052763287a1967154716371537197315031a621862176216490a940914086b998b661a575a390a38573827352738173985397539543914360726352605287a1)) = box27686_28_gram2218_run32 := by decide +kernel

private def box27686_28_gram2218_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2218_run32.bind (run row27686Orientation.signs 26 0xa165a67361736352763263b996b8b39898b69853954354718621964086b998b661a5647575a390a3857352738173985395436072))).map Grid.toRows)
private def box27686_28_gram2218_run64 : Option (Grid 12) := box27686_28_gram2218_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2218_run64_eq : (box27686_28_gram2218_run32.bind (run row27686Orientation.signs 26 0xa165a67361736352763263b996b8b39898b69853954354718621964086b998b661a5647575a390a3857352738173985395436072)) = box27686_28_gram2218_run64 := by decide +kernel

private theorem box27686_28_gram2218_run : box27686_28_gram2214_right.bind (run row27686Orientation.signs 90 0xa165a67361736352763263b996b8b39898b69853954354718621964086b998b661a5647575a390a38573527381739853954360726052763287a1967154716371537197315031a621862176216490a940914086b998b661a575a390a38573827352738173985397539543914360726352605287a196716471547153719731a0314031a62186217621a940914043a761a587a375a390a38573a27352738173a0739753954387a175a154a182a1a471a371a031a621) = box27686_28_gram2218_run64 :=
  run_from_eq row27686Orientation.signs 32 58 0xa165a67361736352763263b996b8b39898b69853954354718621964086b998b661a5647575a390a38573527381739853954360726052763287a1967154716371537197315031a621862176216490a940914086b998b661a575a390a38573827352738173985397539543914360726352605287a196716471547153719731a0314031a62186217621a940914043a761a587a375a390a38573a27352738173a0739753954387a175a154a182a1a471a371a031a621 box27686_28_gram2218_run0_eq (run_from_eq row27686Orientation.signs 32 26 0xa165a67361736352763263b996b8b39898b69853954354718621964086b998b661a5647575a390a38573527381739853954360726052763287a1967154716371537197315031a621862176216490a940914086b998b661a575a390a38573827352738173985397539543914360726352605287a1 box27686_28_gram2218_run32_eq (box27686_28_gram2218_run64_eq))

def box27686_28_gram2218 : Tree 12 := .close 90 0xa165a67361736352763263b996b8b39898b69853954354718621964086b998b661a5647575a390a38573527381739853954360726052763287a1967154716371537197315031a621862176216490a940914086b998b661a575a390a38573827352738173985397539543914360726352605287a196716471547153719731a0314031a62186217621a940914043a761a587a375a390a38573a27352738173a0739753954387a175a154a182a1a471a371a031a621
private theorem box27686_28_gram2218_checked : box27686_28_gram2218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2214_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2218_run (by decide +kernel)

def box27686_28_gram2214 : Tree 12 := .split 62 0x7632637161a5827363527632a6212130321061a5a2735273217363522130321052732173a940213032102130321090a321735031a621a94095402130321075a390a353716450a9402130321064a5a97475a381732173a073507391436072703287a15371503140312130321043a787a375a32173a371537143717031 1 10 (135870877542342) box27686_28_gram2215 box27686_28_gram2218
private theorem box27686_28_gram2214_checked : box27686_28_gram2214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2213_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2214_run box27686_28_gram2214_left_eq box27686_28_gram2214_right_eq box27686_28_gram2215_checked box27686_28_gram2218_checked

private def box27686_28_gram2219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2213_right.bind (run row27686Orientation.signs 14 0x21303210217321303210217321303210217321303210217343717031))).map Grid.toRows)
private def box27686_28_gram2219_run0 : Option (Grid 12) := box27686_28_gram2219_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2219_run0_eq : (box27686_28_gram2213_right.bind (run row27686Orientation.signs 14 0x21303210217321303210217321303210217321303210217343717031)) = box27686_28_gram2219_run0 := by decide +kernel

private theorem box27686_28_gram2219_run : box27686_28_gram2213_right.bind (run row27686Orientation.signs 14 0x21303210217321303210217321303210217321303210217343717031) = box27686_28_gram2219_run0 :=
  box27686_28_gram2219_run0_eq

private def box27686_28_gram2219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2219_run0 0 0 1 10 (135870877542342) false).map Grid.toRows)
private def box27686_28_gram2219_left : Option (Grid 12) := box27686_28_gram2219_leftRows.map Grid.ofRows
private theorem box27686_28_gram2219_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2219_run0 0 0 1 10 (135870877542342) false = box27686_28_gram2219_left := by decide +kernel

private def box27686_28_gram2219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2219_run0 0 0 1 10 (135870877542342) true).map Grid.toRows)
private def box27686_28_gram2219_right : Option (Grid 12) := box27686_28_gram2219_rightRows.map Grid.ofRows
private theorem box27686_28_gram2219_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2219_run0 0 0 1 10 (135870877542342) true = box27686_28_gram2219_right := by decide +kernel

private def box27686_28_gram2220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2219_left.bind (run row27686Orientation.signs 32 0xa940914090a3817387a18621a94090a38573817387a1a0515031a94061a590a3827381735073914387a153714031a621a94043a761a5a97487a3a273a07375a182a1a471a371a621))).map Grid.toRows)
private def box27686_28_gram2220_run0 : Option (Grid 12) := box27686_28_gram2220_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2220_run0_eq : (box27686_28_gram2219_left.bind (run row27686Orientation.signs 32 0xa940914090a3817387a18621a94090a38573817387a1a0515031a94061a590a3827381735073914387a153714031a621a94043a761a5a97487a3a273a07375a182a1a471a371a621)) = box27686_28_gram2220_run0 := by decide +kernel

private def box27686_28_gram2220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2220_run0.bind (run row27686Orientation.signs 4 0xa940914090a38173))).map Grid.toRows)
private def box27686_28_gram2220_run32 : Option (Grid 12) := box27686_28_gram2220_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2220_run32_eq : (box27686_28_gram2220_run0.bind (run row27686Orientation.signs 4 0xa940914090a38173)) = box27686_28_gram2220_run32 := by decide +kernel

private theorem box27686_28_gram2220_run : box27686_28_gram2219_left.bind (run row27686Orientation.signs 36 0xa940914090a3817387a18621a94090a38573817387a1a0515031a94061a590a3827381735073914387a153714031a621a94043a761a5a97487a3a273a07375a182a1a471a371a621) = box27686_28_gram2220_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xa940914090a3817387a18621a94090a38573817387a1a0515031a94061a590a3827381735073914387a153714031a621a94043a761a5a97487a3a273a07375a182a1a471a371a621 box27686_28_gram2220_run0_eq (box27686_28_gram2220_run32_eq)

private def box27686_28_gram2220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2220_run32 0 0 1 7 (-45441405010381) false).map Grid.toRows)
private def box27686_28_gram2220_left : Option (Grid 12) := box27686_28_gram2220_leftRows.map Grid.ofRows
private theorem box27686_28_gram2220_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2220_run32 0 0 1 7 (-45441405010381) false = box27686_28_gram2220_left := by decide +kernel

private def box27686_28_gram2220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2220_run32 0 0 1 7 (-45441405010381) true).map Grid.toRows)
private def box27686_28_gram2220_right : Option (Grid 12) := box27686_28_gram2220_rightRows.map Grid.ofRows
private theorem box27686_28_gram2220_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2220_run32 0 0 1 7 (-45441405010381) true = box27686_28_gram2220_right := by decide +kernel

private def box27686_28_gram2221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2220_left.bind (run row27686Orientation.signs 32 0x63b8b39898b686a585a398738573635296719731a6217621984086b984a798b687a352732173807398539543914375a196719571a4715471a37153714371973170317621))).map Grid.toRows)
private def box27686_28_gram2221_run0 : Option (Grid 12) := box27686_28_gram2221_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2221_run0_eq : (box27686_28_gram2220_left.bind (run row27686Orientation.signs 32 0x63b8b39898b686a585a398738573635296719731a6217621984086b984a798b687a352732173807398539543914375a196719571a4715471a37153714371973170317621)) = box27686_28_gram2221_run0 := by decide +kernel

private def box27686_28_gram2221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2221_run0.bind (run row27686Orientation.signs 2 0x63b8b398))).map Grid.toRows)
private def box27686_28_gram2221_run32 : Option (Grid 12) := box27686_28_gram2221_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2221_run32_eq : (box27686_28_gram2221_run0.bind (run row27686Orientation.signs 2 0x63b8b398)) = box27686_28_gram2221_run32 := by decide +kernel

private theorem box27686_28_gram2221_run : box27686_28_gram2220_left.bind (run row27686Orientation.signs 34 0x63b8b39898b686a585a398738573635296719731a6217621984086b984a798b687a352732173807398539543914375a196719571a4715471a37153714371973170317621) = box27686_28_gram2221_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x63b8b39898b686a585a398738573635296719731a6217621984086b984a798b687a352732173807398539543914375a196719571a4715471a37153714371973170317621 box27686_28_gram2221_run0_eq (box27686_28_gram2221_run32_eq)

def box27686_28_gram2221 : Tree 12 := .close 34 0x63b8b39898b686a585a398738573635296719731a6217621984086b984a798b687a352732173807398539543914375a196719571a4715471a37153714371973170317621
private theorem box27686_28_gram2221_checked : box27686_28_gram2221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2220_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2221_run (by decide +kernel)

private def box27686_28_gram2222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2220_right.bind (run row27686Orientation.signs 32 0x86212130321086b996b898b661a5617575a382a3a27382738173217387a182a19671867153719731a621762198402130321086b984a798b6617587a375a390a380a381732173a0738073985395439143763287a175a154a196719571a471a371637153714371973170317621))).map Grid.toRows)
private def box27686_28_gram2222_run0 : Option (Grid 12) := box27686_28_gram2222_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2222_run0_eq : (box27686_28_gram2220_right.bind (run row27686Orientation.signs 32 0x86212130321086b996b898b661a5617575a382a3a27382738173217387a182a19671867153719731a621762198402130321086b984a798b6617587a375a390a380a381732173a0738073985395439143763287a175a154a196719571a471a371637153714371973170317621)) = box27686_28_gram2222_run0 := by decide +kernel

private def box27686_28_gram2222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2222_run0.bind (run row27686Orientation.signs 22 0x86212130321086b996b898b661a5617575a382a3a27382738173217387a182a19671867153719731a6217621))).map Grid.toRows)
private def box27686_28_gram2222_run32 : Option (Grid 12) := box27686_28_gram2222_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2222_run32_eq : (box27686_28_gram2222_run0.bind (run row27686Orientation.signs 22 0x86212130321086b996b898b661a5617575a382a3a27382738173217387a182a19671867153719731a6217621)) = box27686_28_gram2222_run32 := by decide +kernel

private theorem box27686_28_gram2222_run : box27686_28_gram2220_right.bind (run row27686Orientation.signs 54 0x86212130321086b996b898b661a5617575a382a3a27382738173217387a182a19671867153719731a621762198402130321086b984a798b6617587a375a390a380a381732173a0738073985395439143763287a175a154a196719571a471a371637153714371973170317621) = box27686_28_gram2222_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x86212130321086b996b898b661a5617575a382a3a27382738173217387a182a19671867153719731a621762198402130321086b984a798b6617587a375a390a380a381732173a0738073985395439143763287a175a154a196719571a471a371637153714371973170317621 box27686_28_gram2222_run0_eq (box27686_28_gram2222_run32_eq)

def box27686_28_gram2222 : Tree 12 := .close 54 0x86212130321086b996b898b661a5617575a382a3a27382738173217387a182a19671867153719731a621762198402130321086b984a798b6617587a375a390a380a381732173a0738073985395439143763287a175a154a196719571a471a371637153714371973170317621
private theorem box27686_28_gram2222_checked : box27686_28_gram2222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2220_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2222_run (by decide +kernel)

def box27686_28_gram2220 : Tree 12 := .split 36 0xa940914090a3817387a18621a94090a38573817387a1a0515031a94061a590a3827381735073914387a153714031a621a94043a761a5a97487a3a273a07375a182a1a471a371a621 1 7 (-45441405010381) box27686_28_gram2221 box27686_28_gram2222
private theorem box27686_28_gram2220_checked : box27686_28_gram2220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2219_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2220_run box27686_28_gram2220_left_eq box27686_28_gram2220_right_eq box27686_28_gram2221_checked box27686_28_gram2222_checked

private def box27686_28_gram2223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2219_right.bind (run row27686Orientation.signs 20 0x8621914061a5857382738173914353714031a62143a761a587a3a27387a175a182a1a471a371a621))).map Grid.toRows)
private def box27686_28_gram2223_run0 : Option (Grid 12) := box27686_28_gram2223_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2223_run0_eq : (box27686_28_gram2219_right.bind (run row27686Orientation.signs 20 0x8621914061a5857382738173914353714031a62143a761a587a3a27387a175a182a1a471a371a621)) = box27686_28_gram2223_run0 := by decide +kernel

private theorem box27686_28_gram2223_run : box27686_28_gram2219_right.bind (run row27686Orientation.signs 20 0x8621914061a5857382738173914353714031a62143a761a587a3a27387a175a182a1a471a371a621) = box27686_28_gram2223_run0 :=
  box27686_28_gram2223_run0_eq

private def box27686_28_gram2223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2223_run0 0 0 1 7 (-45441405010381) false).map Grid.toRows)
private def box27686_28_gram2223_left : Option (Grid 12) := box27686_28_gram2223_leftRows.map Grid.ofRows
private theorem box27686_28_gram2223_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2223_run0 0 0 1 7 (-45441405010381) false = box27686_28_gram2223_left := by decide +kernel

private def box27686_28_gram2223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2223_run0 0 0 1 7 (-45441405010381) true).map Grid.toRows)
private def box27686_28_gram2223_right : Option (Grid 12) := box27686_28_gram2223_rightRows.map Grid.ofRows
private theorem box27686_28_gram2223_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2223_run0 0 0 1 7 (-45441405010381) true = box27686_28_gram2223_right := by decide +kernel

private def box27686_28_gram2224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2223_left.bind (run row27686Orientation.signs 22 0x63b996b8b39898b69671637197318621762186b998b621739853954391439671957154715371437197317621))).map Grid.toRows)
private def box27686_28_gram2224_run0 : Option (Grid 12) := box27686_28_gram2224_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2224_run0_eq : (box27686_28_gram2223_left.bind (run row27686Orientation.signs 22 0x63b996b8b39898b69671637197318621762186b998b621739853954391439671957154715371437197317621)) = box27686_28_gram2224_run0 := by decide +kernel

private theorem box27686_28_gram2224_run : box27686_28_gram2223_left.bind (run row27686Orientation.signs 22 0x63b996b8b39898b69671637197318621762186b998b621739853954391439671957154715371437197317621) = box27686_28_gram2224_run0 :=
  box27686_28_gram2224_run0_eq

def box27686_28_gram2224 : Tree 12 := .close 22 0x63b996b8b39898b69671637197318621762186b998b621739853954391439671957154715371437197317621
private theorem box27686_28_gram2224_checked : box27686_28_gram2224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2223_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2224_run (by decide +kernel)

private def box27686_28_gram2225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2223_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637575a3985395439671547153719731862176212130321086b998b6617575a385738173217398539543914387a175a154a196719571a471a3715371437197317621))).map Grid.toRows)
private def box27686_28_gram2225_run0 : Option (Grid 12) := box27686_28_gram2225_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2225_run0_eq : (box27686_28_gram2223_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637575a3985395439671547153719731862176212130321086b998b6617575a385738173217398539543914387a175a154a196719571a471a3715371437197317621)) = box27686_28_gram2225_run0 := by decide +kernel

private def box27686_28_gram2225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2225_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b66375))).map Grid.toRows)
private def box27686_28_gram2225_run32 : Option (Grid 12) := box27686_28_gram2225_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2225_run32_eq : (box27686_28_gram2225_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b66375)) = box27686_28_gram2225_run32 := by decide +kernel

private theorem box27686_28_gram2225_run : box27686_28_gram2223_right.bind (run row27686Orientation.signs 37 0x63b996b8b39898b6637575a3985395439671547153719731862176212130321086b998b6617575a385738173217398539543914387a175a154a196719571a471a3715371437197317621) = box27686_28_gram2225_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x63b996b8b39898b6637575a3985395439671547153719731862176212130321086b998b6617575a385738173217398539543914387a175a154a196719571a471a3715371437197317621 box27686_28_gram2225_run0_eq (box27686_28_gram2225_run32_eq)

def box27686_28_gram2225 : Tree 12 := .close 37 0x63b996b8b39898b6637575a3985395439671547153719731862176212130321086b998b6617575a385738173217398539543914387a175a154a196719571a471a3715371437197317621
private theorem box27686_28_gram2225_checked : box27686_28_gram2225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2223_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2225_run (by decide +kernel)

def box27686_28_gram2223 : Tree 12 := .split 20 0x8621914061a5857382738173914353714031a62143a761a587a3a27387a175a182a1a471a371a621 1 7 (-45441405010381) box27686_28_gram2224 box27686_28_gram2225
private theorem box27686_28_gram2223_checked : box27686_28_gram2223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2219_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2223_run box27686_28_gram2223_left_eq box27686_28_gram2223_right_eq box27686_28_gram2224_checked box27686_28_gram2225_checked

def box27686_28_gram2219 : Tree 12 := .split 14 0x21303210217321303210217321303210217321303210217343717031 1 10 (135870877542342) box27686_28_gram2220 box27686_28_gram2223
private theorem box27686_28_gram2219_checked : box27686_28_gram2219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2213_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2219_run box27686_28_gram2219_left_eq box27686_28_gram2219_right_eq box27686_28_gram2220_checked box27686_28_gram2223_checked

def box27686_28_gram2213 : Tree 12 := .split 4 0x9574547175a1a471 3 7 (26836568162469) box27686_28_gram2214 box27686_28_gram2219
private theorem box27686_28_gram2213_checked : box27686_28_gram2213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2212_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2213_run box27686_28_gram2213_left_eq box27686_28_gram2213_right_eq box27686_28_gram2214_checked box27686_28_gram2219_checked

private def box27686_28_gram2226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2212_right.bind (run row27686Orientation.signs 32 0x21b661a5b265b593b193b283b571b371a6219540914021303210b17661a56175b79475a390a3b193b7838273527321739543b16276326371537197315031a62176215021a94095409140213032106175b384957475a390a32173914353719731a031503140317621a94091402130321084a743a7a97487a375a352732173a07387a175a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_28_gram2226_run0 : Option (Grid 12) := box27686_28_gram2226_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2226_run0_eq : (box27686_28_gram2212_right.bind (run row27686Orientation.signs 32 0x21b661a5b265b593b193b283b571b371a6219540914021303210b17661a56175b79475a390a3b193b7838273527321739543b16276326371537197315031a62176215021a94095409140213032106175b384957475a390a32173914353719731a031503140317621a94091402130321084a743a7a97487a375a352732173a07387a175a1a4715471a371537143717031)) = box27686_28_gram2226_run0 := by decide +kernel

private def box27686_28_gram2226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2226_run0.bind (run row27686Orientation.signs 32 0x21b661a5b265b593b193b283b571b371a6219540914021303210b17661a56175b79475a390a3b193b7838273527321739543b16276326371537197315031a62176215021a94095409140213032106175))).map Grid.toRows)
private def box27686_28_gram2226_run32 : Option (Grid 12) := box27686_28_gram2226_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2226_run32_eq : (box27686_28_gram2226_run0.bind (run row27686Orientation.signs 32 0x21b661a5b265b593b193b283b571b371a6219540914021303210b17661a56175b79475a390a3b193b7838273527321739543b16276326371537197315031a62176215021a94095409140213032106175)) = box27686_28_gram2226_run32 := by decide +kernel

private def box27686_28_gram2226_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2226_run32.bind (run row27686Orientation.signs 8 0x21b661a5b265b593b193b283b571b371))).map Grid.toRows)
private def box27686_28_gram2226_run64 : Option (Grid 12) := box27686_28_gram2226_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2226_run64_eq : (box27686_28_gram2226_run32.bind (run row27686Orientation.signs 8 0x21b661a5b265b593b193b283b571b371)) = box27686_28_gram2226_run64 := by decide +kernel

private theorem box27686_28_gram2226_run : box27686_28_gram2212_right.bind (run row27686Orientation.signs 72 0x21b661a5b265b593b193b283b571b371a6219540914021303210b17661a56175b79475a390a3b193b7838273527321739543b16276326371537197315031a62176215021a94095409140213032106175b384957475a390a32173914353719731a031503140317621a94091402130321084a743a7a97487a375a352732173a07387a175a1a4715471a371537143717031) = box27686_28_gram2226_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x21b661a5b265b593b193b283b571b371a6219540914021303210b17661a56175b79475a390a3b193b7838273527321739543b16276326371537197315031a62176215021a94095409140213032106175b384957475a390a32173914353719731a031503140317621a94091402130321084a743a7a97487a375a352732173a07387a175a1a4715471a371537143717031 box27686_28_gram2226_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x21b661a5b265b593b193b283b571b371a6219540914021303210b17661a56175b79475a390a3b193b7838273527321739543b16276326371537197315031a62176215021a94095409140213032106175 box27686_28_gram2226_run32_eq (box27686_28_gram2226_run64_eq))

def box27686_28_gram2226 : Tree 12 := .close 72 0x21b661a5b265b593b193b283b571b371a6219540914021303210b17661a56175b79475a390a3b193b7838273527321739543b16276326371537197315031a62176215021a94095409140213032106175b384957475a390a32173914353719731a031503140317621a94091402130321084a743a7a97487a375a352732173a07387a175a1a4715471a371537143717031
private theorem box27686_28_gram2226_checked : box27686_28_gram2226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2212_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2226_run (by decide +kernel)

def box27686_28_gram2212 : Tree 12 := .split 7 0x61a5a0314031a62143a7a273a371 1 7 (-39887057426491) box27686_28_gram2213 box27686_28_gram2226
theorem box27686_28_gram2212_checked : box27686_28_gram2212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2200_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2212_run box27686_28_gram2212_left_eq box27686_28_gram2212_right_eq box27686_28_gram2213_checked box27686_28_gram2226_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
