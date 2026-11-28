module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram1418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1406_right.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_20_gram1418_run0 : Option (Grid 12) := box27686_20_gram1418_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1418_run0_eq : (box27686_20_gram1406_right.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_20_gram1418_run0 := by decide +kernel

private theorem box27686_20_gram1418_run : box27686_20_gram1406_right.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_20_gram1418_run0 :=
  box27686_20_gram1418_run0_eq

private def box27686_20_gram1418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1418_run0 0 0 1 7 (-58767201607449) false).map Grid.toRows)
private def box27686_20_gram1418_left : Option (Grid 12) := box27686_20_gram1418_leftRows.map Grid.ofRows
private theorem box27686_20_gram1418_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1418_run0 0 0 1 7 (-58767201607449) false = box27686_20_gram1418_left := by decide +kernel

private def box27686_20_gram1418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1418_run0 0 0 1 7 (-58767201607449) true).map Grid.toRows)
private def box27686_20_gram1418_right : Option (Grid 12) := box27686_20_gram1418_rightRows.map Grid.ofRows
private theorem box27686_20_gram1418_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1418_run0 0 0 1 7 (-58767201607449) true = box27686_20_gram1418_right := by decide +kernel

private def box27686_20_gram1419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1418_left.bind (run row27686Orientation.signs 7 0x637276a23270a273a073a0727031))).map Grid.toRows)
private def box27686_20_gram1419_run0 : Option (Grid 12) := box27686_20_gram1419_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1419_run0_eq : (box27686_20_gram1418_left.bind (run row27686Orientation.signs 7 0x637276a23270a273a073a0727031)) = box27686_20_gram1419_run0 := by decide +kernel

private theorem box27686_20_gram1419_run : box27686_20_gram1418_left.bind (run row27686Orientation.signs 7 0x637276a23270a273a073a0727031) = box27686_20_gram1419_run0 :=
  box27686_20_gram1419_run0_eq

private def box27686_20_gram1419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1419_run0 0 0 1 10 (149823418420768) false).map Grid.toRows)
private def box27686_20_gram1419_left : Option (Grid 12) := box27686_20_gram1419_leftRows.map Grid.ofRows
private theorem box27686_20_gram1419_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1419_run0 0 0 1 10 (149823418420768) false = box27686_20_gram1419_left := by decide +kernel

private def box27686_20_gram1419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1419_run0 0 0 1 10 (149823418420768) true).map Grid.toRows)
private def box27686_20_gram1419_right : Option (Grid 12) := box27686_20_gram1419_rightRows.map Grid.ofRows
private theorem box27686_20_gram1419_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1419_run0 0 0 1 10 (149823418420768) true = box27686_20_gram1419_right := by decide +kernel

private def box27686_20_gram1420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1419_left.bind (run row27686Orientation.signs 5 0x5273537187a175a1a471))).map Grid.toRows)
private def box27686_20_gram1420_run0 : Option (Grid 12) := box27686_20_gram1420_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1420_run0_eq : (box27686_20_gram1419_left.bind (run row27686Orientation.signs 5 0x5273537187a175a1a471)) = box27686_20_gram1420_run0 := by decide +kernel

private theorem box27686_20_gram1420_run : box27686_20_gram1419_left.bind (run row27686Orientation.signs 5 0x5273537187a175a1a471) = box27686_20_gram1420_run0 :=
  box27686_20_gram1420_run0_eq

private def box27686_20_gram1420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1420_run0 0 0 3 7 (59167126360859) false).map Grid.toRows)
private def box27686_20_gram1420_left : Option (Grid 12) := box27686_20_gram1420_leftRows.map Grid.ofRows
private theorem box27686_20_gram1420_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1420_run0 0 0 3 7 (59167126360859) false = box27686_20_gram1420_left := by decide +kernel

private def box27686_20_gram1420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1420_run0 0 0 3 7 (59167126360859) true).map Grid.toRows)
private def box27686_20_gram1420_right : Option (Grid 12) := box27686_20_gram1420_rightRows.map Grid.ofRows
private theorem box27686_20_gram1420_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1420_run0 0 0 3 7 (59167126360859) true = box27686_20_gram1420_right := by decide +kernel

private def box27686_20_gram1421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1420_left.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b6617596718621762186b961a582a196719731a621762198409740914061a5a2738273217380739143904397314031a621327084a743a761a587a3a2732173a653765391436352a3715371437170313270))).map Grid.toRows)
private def box27686_20_gram1421_run0 : Option (Grid 12) := box27686_20_gram1421_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1421_run0_eq : (box27686_20_gram1420_left.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b6617596718621762186b961a582a196719731a621762198409740914061a5a2738273217380739143904397314031a621327084a743a761a587a3a2732173a653765391436352a3715371437170313270)) = box27686_20_gram1421_run0 := by decide +kernel

private def box27686_20_gram1421_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1421_run0.bind (run row27686Orientation.signs 15 0xa283a273a382826186b996b898b6617596718621762186b961a582a19671))).map Grid.toRows)
private def box27686_20_gram1421_run32 : Option (Grid 12) := box27686_20_gram1421_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1421_run32_eq : (box27686_20_gram1421_run0.bind (run row27686Orientation.signs 15 0xa283a273a382826186b996b898b6617596718621762186b961a582a19671)) = box27686_20_gram1421_run32 := by decide +kernel

private theorem box27686_20_gram1421_run : box27686_20_gram1420_left.bind (run row27686Orientation.signs 47 0xa283a273a382826186b996b898b6617596718621762186b961a582a196719731a621762198409740914061a5a2738273217380739143904397314031a621327084a743a761a587a3a2732173a653765391436352a3715371437170313270) = box27686_20_gram1421_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xa283a273a382826186b996b898b6617596718621762186b961a582a196719731a621762198409740914061a5a2738273217380739143904397314031a621327084a743a761a587a3a2732173a653765391436352a3715371437170313270 box27686_20_gram1421_run0_eq (box27686_20_gram1421_run32_eq)

def box27686_20_gram1421 : Tree 12 := .close 47 0xa283a273a382826186b996b898b6617596718621762186b961a582a196719731a621762198409740914061a5a2738273217380739143904397314031a621327084a743a761a587a3a2732173a653765391436352a3715371437170313270
private theorem box27686_20_gram1421_checked : box27686_20_gram1421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1420_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1421_run (by decide +kernel)

private def box27686_20_gram1422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1420_right.bind (run row27686Orientation.signs 32 0x96b898b698738732967182618621762186b961758193967176219840974061a584938273217380737653914390434031a6213270984084a743a761a587a3a27321738073a6536352a3715371973170313270))).map Grid.toRows)
private def box27686_20_gram1422_run0 : Option (Grid 12) := box27686_20_gram1422_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1422_run0_eq : (box27686_20_gram1420_right.bind (run row27686Orientation.signs 32 0x96b898b698738732967182618621762186b961758193967176219840974061a584938273217380737653914390434031a6213270984084a743a761a587a3a27321738073a6536352a3715371973170313270)) = box27686_20_gram1422_run0 := by decide +kernel

private def box27686_20_gram1422_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1422_run0.bind (run row27686Orientation.signs 9 0x96b898b698738732967182618621762186b9))).map Grid.toRows)
private def box27686_20_gram1422_run32 : Option (Grid 12) := box27686_20_gram1422_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1422_run32_eq : (box27686_20_gram1422_run0.bind (run row27686Orientation.signs 9 0x96b898b698738732967182618621762186b9)) = box27686_20_gram1422_run32 := by decide +kernel

private theorem box27686_20_gram1422_run : box27686_20_gram1420_right.bind (run row27686Orientation.signs 41 0x96b898b698738732967182618621762186b961758193967176219840974061a584938273217380737653914390434031a6213270984084a743a761a587a3a27321738073a6536352a3715371973170313270) = box27686_20_gram1422_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x96b898b698738732967182618621762186b961758193967176219840974061a584938273217380737653914390434031a6213270984084a743a761a587a3a27321738073a6536352a3715371973170313270 box27686_20_gram1422_run0_eq (box27686_20_gram1422_run32_eq)

def box27686_20_gram1422 : Tree 12 := .close 41 0x96b898b698738732967182618621762186b961758193967176219840974061a584938273217380737653914390434031a6213270984084a743a761a587a3a27321738073a6536352a3715371973170313270
private theorem box27686_20_gram1422_checked : box27686_20_gram1422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1420_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1422_run (by decide +kernel)

def box27686_20_gram1420 : Tree 12 := .split 5 0x5273537187a175a1a471 3 7 (59167126360859) box27686_20_gram1421 box27686_20_gram1422
private theorem box27686_20_gram1420_checked : box27686_20_gram1420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1419_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1420_run box27686_20_gram1420_left_eq box27686_20_gram1420_right_eq box27686_20_gram1421_checked box27686_20_gram1422_checked

private def box27686_20_gram1423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1419_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a621a9409840914021a761a590a3a2732173a62132a0a94061a590a3a2739741a62132a0a94061a576a282a1a0515031a62161a5a273217380735073a653914363525371403132a084a743a721a7a67587a3a273527387a175a1a471a371))).map Grid.toRows)
private def box27686_20_gram1423_run0 : Option (Grid 12) := box27686_20_gram1423_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1423_run0_eq : (box27686_20_gram1419_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a621a9409840914021a761a590a3a2732173a62132a0a94061a590a3a2739741a62132a0a94061a576a282a1a0515031a62161a5a273217380735073a653914363525371403132a084a743a721a7a67587a3a273527387a175a1a471a371)) = box27686_20_gram1423_run0 := by decide +kernel

private def box27686_20_gram1423_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1423_run0.bind (run row27686Orientation.signs 18 0x61a5a62161a5a621a9409840914021a761a590a3a2732173a62132a0a94061a590a3a273))).map Grid.toRows)
private def box27686_20_gram1423_run32 : Option (Grid 12) := box27686_20_gram1423_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1423_run32_eq : (box27686_20_gram1423_run0.bind (run row27686Orientation.signs 18 0x61a5a62161a5a621a9409840914021a761a590a3a2732173a62132a0a94061a590a3a273)) = box27686_20_gram1423_run32 := by decide +kernel

private theorem box27686_20_gram1423_run : box27686_20_gram1419_right.bind (run row27686Orientation.signs 50 0x61a5a62161a5a621a9409840914021a761a590a3a2732173a62132a0a94061a590a3a2739741a62132a0a94061a576a282a1a0515031a62161a5a273217380735073a653914363525371403132a084a743a721a7a67587a3a273527387a175a1a471a371) = box27686_20_gram1423_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x61a5a62161a5a621a9409840914021a761a590a3a2732173a62132a0a94061a590a3a2739741a62132a0a94061a576a282a1a0515031a62161a5a273217380735073a653914363525371403132a084a743a721a7a67587a3a273527387a175a1a471a371 box27686_20_gram1423_run0_eq (box27686_20_gram1423_run32_eq)

private def box27686_20_gram1423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1423_run32 0 0 3 7 (59167126360859) false).map Grid.toRows)
private def box27686_20_gram1423_left : Option (Grid 12) := box27686_20_gram1423_leftRows.map Grid.ofRows
private theorem box27686_20_gram1423_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1423_run32 0 0 3 7 (59167126360859) false = box27686_20_gram1423_left := by decide +kernel

private def box27686_20_gram1423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1423_run32 0 0 3 7 (59167126360859) true).map Grid.toRows)
private def box27686_20_gram1423_right : Option (Grid 12) := box27686_20_gram1423_rightRows.map Grid.ofRows
private theorem box27686_20_gram1423_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1423_run32 0 0 3 7 (59167126360859) true = box27686_20_gram1423_right := by decide +kernel

private def box27686_20_gram1424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1423_left.bind (run row27686Orientation.signs 32 0x96b898b6967197318621762198409740914086b921a761a590a3a273827321738073914396714031a621762132a0a9409840974084a743a787a390a380a3a273217380739143a072a37143717031))).map Grid.toRows)
private def box27686_20_gram1424_run0 : Option (Grid 12) := box27686_20_gram1424_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1424_run0_eq : (box27686_20_gram1423_left.bind (run row27686Orientation.signs 32 0x96b898b6967197318621762198409740914086b921a761a590a3a273827321738073914396714031a621762132a0a9409840974084a743a787a390a380a3a273217380739143a072a37143717031)) = box27686_20_gram1424_run0 := by decide +kernel

private def box27686_20_gram1424_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1424_run0.bind (run row27686Orientation.signs 7 0x96b898b696719731862176219840))).map Grid.toRows)
private def box27686_20_gram1424_run32 : Option (Grid 12) := box27686_20_gram1424_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1424_run32_eq : (box27686_20_gram1424_run0.bind (run row27686Orientation.signs 7 0x96b898b696719731862176219840)) = box27686_20_gram1424_run32 := by decide +kernel

private theorem box27686_20_gram1424_run : box27686_20_gram1423_left.bind (run row27686Orientation.signs 39 0x96b898b6967197318621762198409740914086b921a761a590a3a273827321738073914396714031a621762132a0a9409840974084a743a787a390a380a3a273217380739143a072a37143717031) = box27686_20_gram1424_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x96b898b6967197318621762198409740914086b921a761a590a3a273827321738073914396714031a621762132a0a9409840974084a743a787a390a380a3a273217380739143a072a37143717031 box27686_20_gram1424_run0_eq (box27686_20_gram1424_run32_eq)

def box27686_20_gram1424 : Tree 12 := .close 39 0x96b898b6967197318621762198409740914086b921a761a590a3a273827321738073914396714031a621762132a0a9409840974084a743a787a390a380a3a273217380739143a072a37143717031
private theorem box27686_20_gram1424_checked : box27686_20_gram1424.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1423_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1424_run (by decide +kernel)

private def box27686_20_gram1425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1423_right.bind (run row27686Orientation.signs 32 0x96b898b696719741862176219840974086b921a798b661a590a3a273827321738073914396714031a6218621762132a0a94098409740914086b984a743a732a721a761a587a390a3a2738273217380739143a0729671a371437197317031a6217621))).map Grid.toRows)
private def box27686_20_gram1425_run0 : Option (Grid 12) := box27686_20_gram1425_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1425_run0_eq : (box27686_20_gram1423_right.bind (run row27686Orientation.signs 32 0x96b898b696719741862176219840974086b921a798b661a590a3a273827321738073914396714031a6218621762132a0a94098409740914086b984a743a732a721a761a587a390a3a2738273217380739143a0729671a371437197317031a6217621)) = box27686_20_gram1425_run0 := by decide +kernel

private def box27686_20_gram1425_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1425_run0.bind (run row27686Orientation.signs 17 0x96b898b696719741862176219840974086b921a798b661a590a3a273827321738073))).map Grid.toRows)
private def box27686_20_gram1425_run32 : Option (Grid 12) := box27686_20_gram1425_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1425_run32_eq : (box27686_20_gram1425_run0.bind (run row27686Orientation.signs 17 0x96b898b696719741862176219840974086b921a798b661a590a3a273827321738073)) = box27686_20_gram1425_run32 := by decide +kernel

private theorem box27686_20_gram1425_run : box27686_20_gram1423_right.bind (run row27686Orientation.signs 49 0x96b898b696719741862176219840974086b921a798b661a590a3a273827321738073914396714031a6218621762132a0a94098409740914086b984a743a732a721a761a587a390a3a2738273217380739143a0729671a371437197317031a6217621) = box27686_20_gram1425_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x96b898b696719741862176219840974086b921a798b661a590a3a273827321738073914396714031a6218621762132a0a94098409740914086b984a743a732a721a761a587a390a3a2738273217380739143a0729671a371437197317031a6217621 box27686_20_gram1425_run0_eq (box27686_20_gram1425_run32_eq)

def box27686_20_gram1425 : Tree 12 := .close 49 0x96b898b696719741862176219840974086b921a798b661a590a3a273827321738073914396714031a6218621762132a0a94098409740914086b984a743a732a721a761a587a390a3a2738273217380739143a0729671a371437197317031a6217621
private theorem box27686_20_gram1425_checked : box27686_20_gram1425.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1423_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1425_run (by decide +kernel)

def box27686_20_gram1423 : Tree 12 := .split 50 0x61a5a62161a5a621a9409840914021a761a590a3a2732173a62132a0a94061a590a3a2739741a62132a0a94061a576a282a1a0515031a62161a5a273217380735073a653914363525371403132a084a743a721a7a67587a3a273527387a175a1a471a371 3 7 (59167126360859) box27686_20_gram1424 box27686_20_gram1425
private theorem box27686_20_gram1423_checked : box27686_20_gram1423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1419_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1423_run box27686_20_gram1423_left_eq box27686_20_gram1423_right_eq box27686_20_gram1424_checked box27686_20_gram1425_checked

def box27686_20_gram1419 : Tree 12 := .split 7 0x637276a23270a273a073a0727031 1 10 (149823418420768) box27686_20_gram1420 box27686_20_gram1423
private theorem box27686_20_gram1419_checked : box27686_20_gram1419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1418_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1419_run box27686_20_gram1419_left_eq box27686_20_gram1419_right_eq box27686_20_gram1420_checked box27686_20_gram1423_checked

private def box27686_20_gram1426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1418_right.bind (run row27686Orientation.signs 31 0x61a576a2a62161a5a62161a5a2732173a653635232a0a2735273a0737051503132a0a273a0735073637253719731403132709143a07275a1a37143717031))).map Grid.toRows)
private def box27686_20_gram1426_run0 : Option (Grid 12) := box27686_20_gram1426_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1426_run0_eq : (box27686_20_gram1418_right.bind (run row27686Orientation.signs 31 0x61a576a2a62161a5a62161a5a2732173a653635232a0a2735273a0737051503132a0a273a0735073637253719731403132709143a07275a1a37143717031)) = box27686_20_gram1426_run0 := by decide +kernel

private theorem box27686_20_gram1426_run : box27686_20_gram1418_right.bind (run row27686Orientation.signs 31 0x61a576a2a62161a5a62161a5a2732173a653635232a0a2735273a0737051503132a0a273a0735073637253719731403132709143a07275a1a37143717031) = box27686_20_gram1426_run0 :=
  box27686_20_gram1426_run0_eq

private def box27686_20_gram1426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1426_run0 0 0 1 10 (149823418420768) false).map Grid.toRows)
private def box27686_20_gram1426_left : Option (Grid 12) := box27686_20_gram1426_leftRows.map Grid.ofRows
private theorem box27686_20_gram1426_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1426_run0 0 0 1 10 (149823418420768) false = box27686_20_gram1426_left := by decide +kernel

private def box27686_20_gram1426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1426_run0 0 0 1 10 (149823418420768) true).map Grid.toRows)
private def box27686_20_gram1426_right : Option (Grid 12) := box27686_20_gram1426_rightRows.map Grid.ofRows
private theorem box27686_20_gram1426_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1426_run0 0 0 1 10 (149823418420768) true = box27686_20_gram1426_right := by decide +kernel

private def box27686_20_gram1427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1426_left.bind (run row27686Orientation.signs 16 0x617576216175762132a0a273217332a0a273a0515031537187a175a1a471a371))).map Grid.toRows)
private def box27686_20_gram1427_run0 : Option (Grid 12) := box27686_20_gram1427_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1427_run0_eq : (box27686_20_gram1426_left.bind (run row27686Orientation.signs 16 0x617576216175762132a0a273217332a0a273a0515031537187a175a1a471a371)) = box27686_20_gram1427_run0 := by decide +kernel

private theorem box27686_20_gram1427_run : box27686_20_gram1426_left.bind (run row27686Orientation.signs 16 0x617576216175762132a0a273217332a0a273a0515031537187a175a1a471a371) = box27686_20_gram1427_run0 :=
  box27686_20_gram1427_run0_eq

private def box27686_20_gram1427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1427_run0 0 0 3 7 (59167126360859) false).map Grid.toRows)
private def box27686_20_gram1427_left : Option (Grid 12) := box27686_20_gram1427_leftRows.map Grid.ofRows
private theorem box27686_20_gram1427_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1427_run0 0 0 3 7 (59167126360859) false = box27686_20_gram1427_left := by decide +kernel

private def box27686_20_gram1427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1427_run0 0 0 3 7 (59167126360859) true).map Grid.toRows)
private def box27686_20_gram1427_right : Option (Grid 12) := box27686_20_gram1427_rightRows.map Grid.ofRows
private theorem box27686_20_gram1427_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1427_run0 0 0 3 7 (59167126360859) true = box27686_20_gram1427_right := by decide +kernel

private def box27686_20_gram1428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1427_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698a29671637182618621762192a086b998b661a58273217396719731a6218621762132a0a9409840914061a5a2738273217380739143904382a1a051705150314031a62132a084a743a787a3a2732173a072a371537143717031))).map Grid.toRows)
private def box27686_20_gram1428_run0 : Option (Grid 12) := box27686_20_gram1428_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1428_run0_eq : (box27686_20_gram1427_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698a29671637182618621762192a086b998b661a58273217396719731a6218621762132a0a9409840914061a5a2738273217380739143904382a1a051705150314031a62132a084a743a787a3a2732173a072a371537143717031)) = box27686_20_gram1428_run0 := by decide +kernel

private def box27686_20_gram1428_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1428_run0.bind (run row27686Orientation.signs 17 0x63b996b8b39898b698a29671637182618621762192a086b998b661a5827321739671))).map Grid.toRows)
private def box27686_20_gram1428_run32 : Option (Grid 12) := box27686_20_gram1428_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1428_run32_eq : (box27686_20_gram1428_run0.bind (run row27686Orientation.signs 17 0x63b996b8b39898b698a29671637182618621762192a086b998b661a5827321739671)) = box27686_20_gram1428_run32 := by decide +kernel

private theorem box27686_20_gram1428_run : box27686_20_gram1427_left.bind (run row27686Orientation.signs 49 0x63b996b8b39898b698a29671637182618621762192a086b998b661a58273217396719731a6218621762132a0a9409840914061a5a2738273217380739143904382a1a051705150314031a62132a084a743a787a3a2732173a072a371537143717031) = box27686_20_gram1428_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x63b996b8b39898b698a29671637182618621762192a086b998b661a58273217396719731a6218621762132a0a9409840914061a5a2738273217380739143904382a1a051705150314031a62132a084a743a787a3a2732173a072a371537143717031 box27686_20_gram1428_run0_eq (box27686_20_gram1428_run32_eq)

def box27686_20_gram1428 : Tree 12 := .close 49 0x63b996b8b39898b698a29671637182618621762192a086b998b661a58273217396719731a6218621762132a0a9409840914061a5a2738273217380739143904382a1a051705150314031a62132a084a743a787a3a2732173a072a371537143717031
private theorem box27686_20_gram1428_checked : box27686_20_gram1428.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1427_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1428_run (by decide +kernel)

private def box27686_20_gram1429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1427_right.bind (run row27686Orientation.signs 32 0x632132a0213063b996b8b39832a721a798b661a5a273a073a38296718261a6218621762198a0a94086b998b661a590a3a2738273217396719731a6218621762198a032a0a94061a5a2738273217380739143904382a1a05150314031a62132a043a787a3a2732173a073a072a37153717031))).map Grid.toRows)
private def box27686_20_gram1429_run0 : Option (Grid 12) := box27686_20_gram1429_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1429_run0_eq : (box27686_20_gram1427_right.bind (run row27686Orientation.signs 32 0x632132a0213063b996b8b39832a721a798b661a5a273a073a38296718261a6218621762198a0a94086b998b661a590a3a2738273217396719731a6218621762198a032a0a94061a5a2738273217380739143904382a1a05150314031a62132a043a787a3a2732173a073a072a37153717031)) = box27686_20_gram1429_run0 := by decide +kernel

private def box27686_20_gram1429_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1429_run0.bind (run row27686Orientation.signs 25 0x632132a0213063b996b8b39832a721a798b661a5a273a073a38296718261a6218621762198a0a94086b998b661a590a3a273))).map Grid.toRows)
private def box27686_20_gram1429_run32 : Option (Grid 12) := box27686_20_gram1429_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1429_run32_eq : (box27686_20_gram1429_run0.bind (run row27686Orientation.signs 25 0x632132a0213063b996b8b39832a721a798b661a5a273a073a38296718261a6218621762198a0a94086b998b661a590a3a273)) = box27686_20_gram1429_run32 := by decide +kernel

private theorem box27686_20_gram1429_run : box27686_20_gram1427_right.bind (run row27686Orientation.signs 57 0x632132a0213063b996b8b39832a721a798b661a5a273a073a38296718261a6218621762198a0a94086b998b661a590a3a2738273217396719731a6218621762198a032a0a94061a5a2738273217380739143904382a1a05150314031a62132a043a787a3a2732173a073a072a37153717031) = box27686_20_gram1429_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x632132a0213063b996b8b39832a721a798b661a5a273a073a38296718261a6218621762198a0a94086b998b661a590a3a2738273217396719731a6218621762198a032a0a94061a5a2738273217380739143904382a1a05150314031a62132a043a787a3a2732173a073a072a37153717031 box27686_20_gram1429_run0_eq (box27686_20_gram1429_run32_eq)

def box27686_20_gram1429 : Tree 12 := .close 57 0x632132a0213063b996b8b39832a721a798b661a5a273a073a38296718261a6218621762198a0a94086b998b661a590a3a2738273217396719731a6218621762198a032a0a94061a5a2738273217380739143904382a1a05150314031a62132a043a787a3a2732173a073a072a37153717031
private theorem box27686_20_gram1429_checked : box27686_20_gram1429.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1427_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1429_run (by decide +kernel)

def box27686_20_gram1427 : Tree 12 := .split 16 0x617576216175762132a0a273217332a0a273a0515031537187a175a1a471a371 3 7 (59167126360859) box27686_20_gram1428 box27686_20_gram1429
private theorem box27686_20_gram1427_checked : box27686_20_gram1427.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1426_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1427_run box27686_20_gram1427_left_eq box27686_20_gram1427_right_eq box27686_20_gram1428_checked box27686_20_gram1429_checked

private def box27686_20_gram1430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1426_right.bind (run row27686Orientation.signs 32 0x76323261763132a063b996b8b39898b6862186b996b898b661a59671a62186219840914086b921a798b661a597a390a3a273827321739671a62186217621632132a0a94098409740914086b921a798b661a590a3a273827321739671a6218621762132a0a94098409740914021a761a590a380a3a27382732173a0515031a62132a0a94021a7617590a3a2732173a07353717051762132a0a94084a782a721a787a3a273a07387a175a180a1a471a371))).map Grid.toRows)
private def box27686_20_gram1430_run0 : Option (Grid 12) := box27686_20_gram1430_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1430_run0_eq : (box27686_20_gram1426_right.bind (run row27686Orientation.signs 32 0x76323261763132a063b996b8b39898b6862186b996b898b661a59671a62186219840914086b921a798b661a597a390a3a273827321739671a62186217621632132a0a94098409740914086b921a798b661a590a3a273827321739671a6218621762132a0a94098409740914021a761a590a380a3a27382732173a0515031a62132a0a94021a7617590a3a2732173a07353717051762132a0a94084a782a721a787a3a273a07387a175a180a1a471a371)) = box27686_20_gram1430_run0 := by decide +kernel

private def box27686_20_gram1430_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1430_run0.bind (run row27686Orientation.signs 32 0x76323261763132a063b996b8b39898b6862186b996b898b661a59671a62186219840914086b921a798b661a597a390a3a273827321739671a62186217621632132a0a94098409740914086b921a798b661a590a3a273827321739671a6218621762132a0a94098409740914021a761a5))).map Grid.toRows)
private def box27686_20_gram1430_run32 : Option (Grid 12) := box27686_20_gram1430_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1430_run32_eq : (box27686_20_gram1430_run0.bind (run row27686Orientation.signs 32 0x76323261763132a063b996b8b39898b6862186b996b898b661a59671a62186219840914086b921a798b661a597a390a3a273827321739671a62186217621632132a0a94098409740914086b921a798b661a590a3a273827321739671a6218621762132a0a94098409740914021a761a5)) = box27686_20_gram1430_run32 := by decide +kernel

private def box27686_20_gram1430_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1430_run32.bind (run row27686Orientation.signs 24 0x76323261763132a063b996b8b39898b6862186b996b898b661a59671a62186219840914086b921a798b661a597a390a3))).map Grid.toRows)
private def box27686_20_gram1430_run64 : Option (Grid 12) := box27686_20_gram1430_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1430_run64_eq : (box27686_20_gram1430_run32.bind (run row27686Orientation.signs 24 0x76323261763132a063b996b8b39898b6862186b996b898b661a59671a62186219840914086b921a798b661a597a390a3)) = box27686_20_gram1430_run64 := by decide +kernel

private theorem box27686_20_gram1430_run : box27686_20_gram1426_right.bind (run row27686Orientation.signs 88 0x76323261763132a063b996b8b39898b6862186b996b898b661a59671a62186219840914086b921a798b661a597a390a3a273827321739671a62186217621632132a0a94098409740914086b921a798b661a590a3a273827321739671a6218621762132a0a94098409740914021a761a590a380a3a27382732173a0515031a62132a0a94021a7617590a3a2732173a07353717051762132a0a94084a782a721a787a3a273a07387a175a180a1a471a371) = box27686_20_gram1430_run64 :=
  run_from_eq row27686Orientation.signs 32 56 0x76323261763132a063b996b8b39898b6862186b996b898b661a59671a62186219840914086b921a798b661a597a390a3a273827321739671a62186217621632132a0a94098409740914086b921a798b661a590a3a273827321739671a6218621762132a0a94098409740914021a761a590a380a3a27382732173a0515031a62132a0a94021a7617590a3a2732173a07353717051762132a0a94084a782a721a787a3a273a07387a175a180a1a471a371 box27686_20_gram1430_run0_eq (run_from_eq row27686Orientation.signs 32 24 0x76323261763132a063b996b8b39898b6862186b996b898b661a59671a62186219840914086b921a798b661a597a390a3a273827321739671a62186217621632132a0a94098409740914086b921a798b661a590a3a273827321739671a6218621762132a0a94098409740914021a761a5 box27686_20_gram1430_run32_eq (box27686_20_gram1430_run64_eq))

def box27686_20_gram1430 : Tree 12 := .close 88 0x76323261763132a063b996b8b39898b6862186b996b898b661a59671a62186219840914086b921a798b661a597a390a3a273827321739671a62186217621632132a0a94098409740914086b921a798b661a590a3a273827321739671a6218621762132a0a94098409740914021a761a590a380a3a27382732173a0515031a62132a0a94021a7617590a3a2732173a07353717051762132a0a94084a782a721a787a3a273a07387a175a180a1a471a371
private theorem box27686_20_gram1430_checked : box27686_20_gram1430.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1426_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1430_run (by decide +kernel)

def box27686_20_gram1426 : Tree 12 := .split 31 0x61a576a2a62161a5a62161a5a2732173a653635232a0a2735273a0737051503132a0a273a0735073637253719731403132709143a07275a1a37143717031 1 10 (149823418420768) box27686_20_gram1427 box27686_20_gram1430
private theorem box27686_20_gram1426_checked : box27686_20_gram1426.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1418_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1426_run box27686_20_gram1426_left_eq box27686_20_gram1426_right_eq box27686_20_gram1427_checked box27686_20_gram1430_checked

def box27686_20_gram1418 : Tree 12 := .split 2 0x43a7a371 1 7 (-58767201607449) box27686_20_gram1419 box27686_20_gram1426
theorem box27686_20_gram1418_checked : box27686_20_gram1418.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1406_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1418_run box27686_20_gram1418_left_eq box27686_20_gram1418_right_eq box27686_20_gram1419_checked box27686_20_gram1426_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
