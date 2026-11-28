module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram2747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2746_left.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
private def box27686_29_gram2747_run0 : Option (Grid 12) := box27686_29_gram2747_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2747_run0_eq : (box27686_29_gram2746_left.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_29_gram2747_run0 := by decide +kernel

private theorem box27686_29_gram2747_run : box27686_29_gram2746_left.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_29_gram2747_run0 :=
  box27686_29_gram2747_run0_eq

private def box27686_29_gram2747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2747_run0 0 0 1 7 (-62419363790849) false).map Grid.toRows)
private def box27686_29_gram2747_left : Option (Grid 12) := box27686_29_gram2747_leftRows.map Grid.ofRows
private theorem box27686_29_gram2747_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2747_run0 0 0 1 7 (-62419363790849) false = box27686_29_gram2747_left := by decide +kernel

private def box27686_29_gram2747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2747_run0 0 0 1 7 (-62419363790849) true).map Grid.toRows)
private def box27686_29_gram2747_right : Option (Grid 12) := box27686_29_gram2747_rightRows.map Grid.ofRows
private theorem box27686_29_gram2747_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2747_run0 0 0 1 7 (-62419363790849) true = box27686_29_gram2747_right := by decide +kernel

private def box27686_29_gram2748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2747_left.bind (run row27686Orientation.signs 23 0x9840847187a181939840849384a098408073a051403184a787a3a0739143504375a154a1a471a371637143717031))).map Grid.toRows)
private def box27686_29_gram2748_run0 : Option (Grid 12) := box27686_29_gram2748_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2748_run0_eq : (box27686_29_gram2747_left.bind (run row27686Orientation.signs 23 0x9840847187a181939840849384a098408073a051403184a787a3a0739143504375a154a1a471a371637143717031)) = box27686_29_gram2748_run0 := by decide +kernel

private theorem box27686_29_gram2748_run : box27686_29_gram2747_left.bind (run row27686Orientation.signs 23 0x9840847187a181939840849384a098408073a051403184a787a3a0739143504375a154a1a471a371637143717031) = box27686_29_gram2748_run0 :=
  box27686_29_gram2748_run0_eq

private def box27686_29_gram2748_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2748_run0 0 0 3 7 (74241901894555) false).map Grid.toRows)
private def box27686_29_gram2748_left : Option (Grid 12) := box27686_29_gram2748_leftRows.map Grid.ofRows
private theorem box27686_29_gram2748_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2748_run0 0 0 3 7 (74241901894555) false = box27686_29_gram2748_left := by decide +kernel

private def box27686_29_gram2748_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2748_run0 0 0 3 7 (74241901894555) true).map Grid.toRows)
private def box27686_29_gram2748_right : Option (Grid 12) := box27686_29_gram2748_rightRows.map Grid.ofRows
private theorem box27686_29_gram2748_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2748_run0 0 0 3 7 (74241901894555) true = box27686_29_gram2748_right := by decide +kernel

private def box27686_29_gram2749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2748_left.bind (run row27686Orientation.signs 15 0x637298402173403132708493819380737653914363725371437170313270))).map Grid.toRows)
private def box27686_29_gram2749_run0 : Option (Grid 12) := box27686_29_gram2749_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2749_run0_eq : (box27686_29_gram2748_left.bind (run row27686Orientation.signs 15 0x637298402173403132708493819380737653914363725371437170313270)) = box27686_29_gram2749_run0 := by decide +kernel

private theorem box27686_29_gram2749_run : box27686_29_gram2748_left.bind (run row27686Orientation.signs 15 0x637298402173403132708493819380737653914363725371437170313270) = box27686_29_gram2749_run0 :=
  box27686_29_gram2749_run0_eq

private def box27686_29_gram2749_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2749_run0 0 0 1 10 (124953344986881) false).map Grid.toRows)
private def box27686_29_gram2749_left : Option (Grid 12) := box27686_29_gram2749_leftRows.map Grid.ofRows
private theorem box27686_29_gram2749_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2749_run0 0 0 1 10 (124953344986881) false = box27686_29_gram2749_left := by decide +kernel

private def box27686_29_gram2749_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2749_run0 0 0 1 10 (124953344986881) true).map Grid.toRows)
private def box27686_29_gram2749_right : Option (Grid 12) := box27686_29_gram2749_rightRows.map Grid.ofRows
private theorem box27686_29_gram2749_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2749_run0 0 0 1 10 (124953344986881) true = box27686_29_gram2749_right := by decide +kernel

private def box27686_29_gram2750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2749_left.bind (run row27686Orientation.signs 32 0x21b66175b1627632b281826186b963a996b8b19861a5b184917496a39783b18382737653635287a1a6218621a9409840b39861a58493819352739173a6536352537187419031403132a0984043a7a6759174a9839783a27382735273a073807387a175a184a182a1a471a371))).map Grid.toRows)
private def box27686_29_gram2750_run0 : Option (Grid 12) := box27686_29_gram2750_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2750_run0_eq : (box27686_29_gram2749_left.bind (run row27686Orientation.signs 32 0x21b66175b1627632b281826186b963a996b8b19861a5b184917496a39783b18382737653635287a1a6218621a9409840b39861a58493819352739173a6536352537187419031403132a0984043a7a6759174a9839783a27382735273a073807387a175a184a182a1a471a371)) = box27686_29_gram2750_run0 := by decide +kernel

private def box27686_29_gram2750_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2750_run0.bind (run row27686Orientation.signs 22 0x21b66175b1627632b281826186b963a996b8b19861a5b184917496a39783b18382737653635287a1a6218621))).map Grid.toRows)
private def box27686_29_gram2750_run32 : Option (Grid 12) := box27686_29_gram2750_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2750_run32_eq : (box27686_29_gram2750_run0.bind (run row27686Orientation.signs 22 0x21b66175b1627632b281826186b963a996b8b19861a5b184917496a39783b18382737653635287a1a6218621)) = box27686_29_gram2750_run32 := by decide +kernel

private theorem box27686_29_gram2750_run : box27686_29_gram2749_left.bind (run row27686Orientation.signs 54 0x21b66175b1627632b281826186b963a996b8b19861a5b184917496a39783b18382737653635287a1a6218621a9409840b39861a58493819352739173a6536352537187419031403132a0984043a7a6759174a9839783a27382735273a073807387a175a184a182a1a471a371) = box27686_29_gram2750_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x21b66175b1627632b281826186b963a996b8b19861a5b184917496a39783b18382737653635287a1a6218621a9409840b39861a58493819352739173a6536352537187419031403132a0984043a7a6759174a9839783a27382735273a073807387a175a184a182a1a471a371 box27686_29_gram2750_run0_eq (box27686_29_gram2750_run32_eq)

def box27686_29_gram2750 : Tree 12 := .close 54 0x21b66175b1627632b281826186b963a996b8b19861a5b184917496a39783b18382737653635287a1a6218621a9409840b39861a58493819352739173a6536352537187419031403132a0984043a7a6759174a9839783a27382735273a073807387a175a184a182a1a471a371
private theorem box27686_29_gram2750_checked : box27686_29_gram2750.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2749_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2750_run (by decide +kernel)

private def box27686_29_gram2751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2749_right.bind (run row27686Orientation.signs 32 0x98b696759671957186217621984086b996b861a598a396a39783827380737653635287a184a1a6218621a940974061a58193a27382735273a6539143904363525371403132a043a7a675a98397835273a07387a175a182a1a471a371a051))).map Grid.toRows)
private def box27686_29_gram2751_run0 : Option (Grid 12) := box27686_29_gram2751_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2751_run0_eq : (box27686_29_gram2749_right.bind (run row27686Orientation.signs 32 0x98b696759671957186217621984086b996b861a598a396a39783827380737653635287a184a1a6218621a940974061a58193a27382735273a6539143904363525371403132a043a7a675a98397835273a07387a175a182a1a471a371a051)) = box27686_29_gram2751_run0 := by decide +kernel

private def box27686_29_gram2751_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2751_run0.bind (run row27686Orientation.signs 15 0x98b696759671957186217621984086b996b861a598a396a3978382738073))).map Grid.toRows)
private def box27686_29_gram2751_run32 : Option (Grid 12) := box27686_29_gram2751_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2751_run32_eq : (box27686_29_gram2751_run0.bind (run row27686Orientation.signs 15 0x98b696759671957186217621984086b996b861a598a396a3978382738073)) = box27686_29_gram2751_run32 := by decide +kernel

private theorem box27686_29_gram2751_run : box27686_29_gram2749_right.bind (run row27686Orientation.signs 47 0x98b696759671957186217621984086b996b861a598a396a39783827380737653635287a184a1a6218621a940974061a58193a27382735273a6539143904363525371403132a043a7a675a98397835273a07387a175a182a1a471a371a051) = box27686_29_gram2751_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x98b696759671957186217621984086b996b861a598a396a39783827380737653635287a184a1a6218621a940974061a58193a27382735273a6539143904363525371403132a043a7a675a98397835273a07387a175a182a1a471a371a051 box27686_29_gram2751_run0_eq (box27686_29_gram2751_run32_eq)

def box27686_29_gram2751 : Tree 12 := .close 47 0x98b696759671957186217621984086b996b861a598a396a39783827380737653635287a184a1a6218621a940974061a58193a27382735273a6539143904363525371403132a043a7a675a98397835273a07387a175a182a1a471a371a051
private theorem box27686_29_gram2751_checked : box27686_29_gram2751.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2749_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2751_run (by decide +kernel)

def box27686_29_gram2749 : Tree 12 := .split 15 0x637298402173403132708493819380737653914363725371437170313270 1 10 (124953344986881) box27686_29_gram2750 box27686_29_gram2751
private theorem box27686_29_gram2749_checked : box27686_29_gram2749.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2748_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2749_run box27686_29_gram2749_left_eq box27686_29_gram2749_right_eq box27686_29_gram2750_checked box27686_29_gram2751_checked

private def box27686_29_gram2752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2748_right.bind (run row27686Orientation.signs 11 0x63728193217376539143637232706371537143717031))).map Grid.toRows)
private def box27686_29_gram2752_run0 : Option (Grid 12) := box27686_29_gram2752_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2752_run0_eq : (box27686_29_gram2748_right.bind (run row27686Orientation.signs 11 0x63728193217376539143637232706371537143717031)) = box27686_29_gram2752_run0 := by decide +kernel

private theorem box27686_29_gram2752_run : box27686_29_gram2748_right.bind (run row27686Orientation.signs 11 0x63728193217376539143637232706371537143717031) = box27686_29_gram2752_run0 :=
  box27686_29_gram2752_run0_eq

private def box27686_29_gram2752_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2752_run0 0 0 1 10 (124953344986881) false).map Grid.toRows)
private def box27686_29_gram2752_left : Option (Grid 12) := box27686_29_gram2752_leftRows.map Grid.ofRows
private theorem box27686_29_gram2752_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2752_run0 0 0 1 10 (124953344986881) false = box27686_29_gram2752_left := by decide +kernel

private def box27686_29_gram2752_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2752_run0 0 0 1 10 (124953344986881) true).map Grid.toRows)
private def box27686_29_gram2752_right : Option (Grid 12) := box27686_29_gram2752_rightRows.map Grid.ofRows
private theorem box27686_29_gram2752_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2752_run0 0 0 1 10 (124953344986881) true = box27686_29_gram2752_right := by decide +kernel

private def box27686_29_gram2753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2752_left.bind (run row27686Orientation.signs 32 0x98b696759671957197318621762121a0984096b861a59174978382738073765387a184a1a05190315031a6218621984061a58193a27382739173a6536352537184a032a0917497835273a073807387a175a182a1a471a371a051))).map Grid.toRows)
private def box27686_29_gram2753_run0 : Option (Grid 12) := box27686_29_gram2753_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2753_run0_eq : (box27686_29_gram2752_left.bind (run row27686Orientation.signs 32 0x98b696759671957197318621762121a0984096b861a59174978382738073765387a184a1a05190315031a6218621984061a58193a27382739173a6536352537184a032a0917497835273a073807387a175a182a1a471a371a051)) = box27686_29_gram2753_run0 := by decide +kernel

private def box27686_29_gram2753_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2753_run0.bind (run row27686Orientation.signs 13 0x98b696759671957197318621762121a0984096b861a591749783))).map Grid.toRows)
private def box27686_29_gram2753_run32 : Option (Grid 12) := box27686_29_gram2753_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2753_run32_eq : (box27686_29_gram2753_run0.bind (run row27686Orientation.signs 13 0x98b696759671957197318621762121a0984096b861a591749783)) = box27686_29_gram2753_run32 := by decide +kernel

private theorem box27686_29_gram2753_run : box27686_29_gram2752_left.bind (run row27686Orientation.signs 45 0x98b696759671957197318621762121a0984096b861a59174978382738073765387a184a1a05190315031a6218621984061a58193a27382739173a6536352537184a032a0917497835273a073807387a175a182a1a471a371a051) = box27686_29_gram2753_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x98b696759671957197318621762121a0984096b861a59174978382738073765387a184a1a05190315031a6218621984061a58193a27382739173a6536352537184a032a0917497835273a073807387a175a182a1a471a371a051 box27686_29_gram2753_run0_eq (box27686_29_gram2753_run32_eq)

def box27686_29_gram2753 : Tree 12 := .close 45 0x98b696759671957197318621762121a0984096b861a59174978382738073765387a184a1a05190315031a6218621984061a58193a27382739173a6536352537184a032a0917497835273a073807387a175a182a1a471a371a051
private theorem box27686_29_gram2753_checked : box27686_29_gram2753.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2752_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2753_run (by decide +kernel)

private def box27686_29_gram2754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2752_right.bind (run row27686Orientation.signs 32 0x98b6967597838621762121a0984086b996b861a596a38273807376539843635287a184a19571a0515031a6218621a940974061a584938193a27382735273a6539143904363525371403132a043a7a67597835273a07387a175a182a1a471a371a051))).map Grid.toRows)
private def box27686_29_gram2754_run0 : Option (Grid 12) := box27686_29_gram2754_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2754_run0_eq : (box27686_29_gram2752_right.bind (run row27686Orientation.signs 32 0x98b6967597838621762121a0984086b996b861a596a38273807376539843635287a184a19571a0515031a6218621a940974061a584938193a27382735273a6539143904363525371403132a043a7a67597835273a07387a175a182a1a471a371a051)) = box27686_29_gram2754_run0 := by decide +kernel

private def box27686_29_gram2754_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2754_run0.bind (run row27686Orientation.signs 17 0x98b6967597838621762121a0984086b996b861a596a38273807376539843635287a1))).map Grid.toRows)
private def box27686_29_gram2754_run32 : Option (Grid 12) := box27686_29_gram2754_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2754_run32_eq : (box27686_29_gram2754_run0.bind (run row27686Orientation.signs 17 0x98b6967597838621762121a0984086b996b861a596a38273807376539843635287a1)) = box27686_29_gram2754_run32 := by decide +kernel

private theorem box27686_29_gram2754_run : box27686_29_gram2752_right.bind (run row27686Orientation.signs 49 0x98b6967597838621762121a0984086b996b861a596a38273807376539843635287a184a19571a0515031a6218621a940974061a584938193a27382735273a6539143904363525371403132a043a7a67597835273a07387a175a182a1a471a371a051) = box27686_29_gram2754_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x98b6967597838621762121a0984086b996b861a596a38273807376539843635287a184a19571a0515031a6218621a940974061a584938193a27382735273a6539143904363525371403132a043a7a67597835273a07387a175a182a1a471a371a051 box27686_29_gram2754_run0_eq (box27686_29_gram2754_run32_eq)

def box27686_29_gram2754 : Tree 12 := .close 49 0x98b6967597838621762121a0984086b996b861a596a38273807376539843635287a184a19571a0515031a6218621a940974061a584938193a27382735273a6539143904363525371403132a043a7a67597835273a07387a175a182a1a471a371a051
private theorem box27686_29_gram2754_checked : box27686_29_gram2754.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2752_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2754_run (by decide +kernel)

def box27686_29_gram2752 : Tree 12 := .split 11 0x63728193217376539143637232706371537143717031 1 10 (124953344986881) box27686_29_gram2753 box27686_29_gram2754
private theorem box27686_29_gram2752_checked : box27686_29_gram2752.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2748_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2752_run box27686_29_gram2752_left_eq box27686_29_gram2752_right_eq box27686_29_gram2753_checked box27686_29_gram2754_checked

def box27686_29_gram2748 : Tree 12 := .split 23 0x9840847187a181939840849384a098408073a051403184a787a3a0739143504375a154a1a471a371637143717031 3 7 (74241901894555) box27686_29_gram2749 box27686_29_gram2752
private theorem box27686_29_gram2748_checked : box27686_29_gram2748.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2747_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2748_run box27686_29_gram2748_left_eq box27686_29_gram2748_right_eq box27686_29_gram2749_checked box27686_29_gram2752_checked

private def box27686_29_gram2755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2747_right.bind (run row27686Orientation.signs 6 0x403143a787a375a1a471a371))).map Grid.toRows)
private def box27686_29_gram2755_run0 : Option (Grid 12) := box27686_29_gram2755_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2755_run0_eq : (box27686_29_gram2747_right.bind (run row27686Orientation.signs 6 0x403143a787a375a1a471a371)) = box27686_29_gram2755_run0 := by decide +kernel

private theorem box27686_29_gram2755_run : box27686_29_gram2747_right.bind (run row27686Orientation.signs 6 0x403143a787a375a1a471a371) = box27686_29_gram2755_run0 :=
  box27686_29_gram2755_run0_eq

private def box27686_29_gram2755_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2755_run0 0 0 3 7 (74241901894555) false).map Grid.toRows)
private def box27686_29_gram2755_left : Option (Grid 12) := box27686_29_gram2755_leftRows.map Grid.ofRows
private theorem box27686_29_gram2755_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2755_run0 0 0 3 7 (74241901894555) false = box27686_29_gram2755_left := by decide +kernel

private def box27686_29_gram2755_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2755_run0 0 0 3 7 (74241901894555) true).map Grid.toRows)
private def box27686_29_gram2755_right : Option (Grid 12) := box27686_29_gram2755_rightRows.map Grid.ofRows
private theorem box27686_29_gram2755_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2755_run0 0 0 3 7 (74241901894555) true = box27686_29_gram2755_right := by decide +kernel

private def box27686_29_gram2756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2755_left.bind (run row27686Orientation.signs 26 0x98408471807387a181939843847184a0849381932173807391439043637240313270984084a787a3a0738073a371537143717031))).map Grid.toRows)
private def box27686_29_gram2756_run0 : Option (Grid 12) := box27686_29_gram2756_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2756_run0_eq : (box27686_29_gram2755_left.bind (run row27686Orientation.signs 26 0x98408471807387a181939843847184a0849381932173807391439043637240313270984084a787a3a0738073a371537143717031)) = box27686_29_gram2756_run0 := by decide +kernel

private theorem box27686_29_gram2756_run : box27686_29_gram2755_left.bind (run row27686Orientation.signs 26 0x98408471807387a181939843847184a0849381932173807391439043637240313270984084a787a3a0738073a371537143717031) = box27686_29_gram2756_run0 :=
  box27686_29_gram2756_run0_eq

private def box27686_29_gram2756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2756_run0 0 0 1 10 (124953344986881) false).map Grid.toRows)
private def box27686_29_gram2756_left : Option (Grid 12) := box27686_29_gram2756_leftRows.map Grid.ofRows
private theorem box27686_29_gram2756_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2756_run0 0 0 1 10 (124953344986881) false = box27686_29_gram2756_left := by decide +kernel

private def box27686_29_gram2756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2756_run0 0 0 1 10 (124953344986881) true).map Grid.toRows)
private def box27686_29_gram2756_right : Option (Grid 12) := box27686_29_gram2756_rightRows.map Grid.ofRows
private theorem box27686_29_gram2756_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2756_run0 0 0 1 10 (124953344986881) true = box27686_29_gram2756_right := by decide +kernel

private def box27686_29_gram2757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2756_left.bind (run row27686Orientation.signs 30 0x826186b996b8967561759783967195719541973186217621984061a5a6537653914390436352537143a782735273807387a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_29_gram2757_run0 : Option (Grid 12) := box27686_29_gram2757_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2757_run0_eq : (box27686_29_gram2756_left.bind (run row27686Orientation.signs 30 0x826186b996b8967561759783967195719541973186217621984061a5a6537653914390436352537143a782735273807387a175a184a154a1a471a371)) = box27686_29_gram2757_run0 := by decide +kernel

private theorem box27686_29_gram2757_run : box27686_29_gram2756_left.bind (run row27686Orientation.signs 30 0x826186b996b8967561759783967195719541973186217621984061a5a6537653914390436352537143a782735273807387a175a184a154a1a471a371) = box27686_29_gram2757_run0 :=
  box27686_29_gram2757_run0_eq

def box27686_29_gram2757 : Tree 12 := .close 30 0x826186b996b8967561759783967195719541973186217621984061a5a6537653914390436352537143a782735273807387a175a184a154a1a471a371
private theorem box27686_29_gram2757_checked : box27686_29_gram2757.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2756_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2757_run (by decide +kernel)

private def box27686_29_gram2758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2756_right.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b89675617598a3967195719541973186217621a94061a5a65376539143904363525371403143a782735273a07375a154a182a1a471a371))).map Grid.toRows)
private def box27686_29_gram2758_run0 : Option (Grid 12) := box27686_29_gram2758_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2758_run0_eq : (box27686_29_gram2756_right.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b89675617598a3967195719541973186217621a94061a5a65376539143904363525371403143a782735273a07375a154a182a1a471a371)) = box27686_29_gram2758_run0 := by decide +kernel

private def box27686_29_gram2758_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2758_run0.bind (run row27686Orientation.signs 4 0x6082807260727681))).map Grid.toRows)
private def box27686_29_gram2758_run32 : Option (Grid 12) := box27686_29_gram2758_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2758_run32_eq : (box27686_29_gram2758_run0.bind (run row27686Orientation.signs 4 0x6082807260727681)) = box27686_29_gram2758_run32 := by decide +kernel

private theorem box27686_29_gram2758_run : box27686_29_gram2756_right.bind (run row27686Orientation.signs 36 0x608280726072768160818261862186b996b89675617598a3967195719541973186217621a94061a5a65376539143904363525371403143a782735273a07375a154a182a1a471a371) = box27686_29_gram2758_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x608280726072768160818261862186b996b89675617598a3967195719541973186217621a94061a5a65376539143904363525371403143a782735273a07375a154a182a1a471a371 box27686_29_gram2758_run0_eq (box27686_29_gram2758_run32_eq)

def box27686_29_gram2758 : Tree 12 := .close 36 0x608280726072768160818261862186b996b89675617598a3967195719541973186217621a94061a5a65376539143904363525371403143a782735273a07375a154a182a1a471a371
private theorem box27686_29_gram2758_checked : box27686_29_gram2758.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2756_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2758_run (by decide +kernel)

def box27686_29_gram2756 : Tree 12 := .split 26 0x98408471807387a181939843847184a0849381932173807391439043637240313270984084a787a3a0738073a371537143717031 1 10 (124953344986881) box27686_29_gram2757 box27686_29_gram2758
private theorem box27686_29_gram2756_checked : box27686_29_gram2756.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2755_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2756_run box27686_29_gram2756_left_eq box27686_29_gram2756_right_eq box27686_29_gram2757_checked box27686_29_gram2758_checked

private def box27686_29_gram2759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2755_right.bind (run row27686Orientation.signs 23 0x6372765363729840847187a184938193217380739143904340313270984084a743a787a38073a371537143717031))).map Grid.toRows)
private def box27686_29_gram2759_run0 : Option (Grid 12) := box27686_29_gram2759_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2759_run0_eq : (box27686_29_gram2755_right.bind (run row27686Orientation.signs 23 0x6372765363729840847187a184938193217380739143904340313270984084a743a787a38073a371537143717031)) = box27686_29_gram2759_run0 := by decide +kernel

private theorem box27686_29_gram2759_run : box27686_29_gram2755_right.bind (run row27686Orientation.signs 23 0x6372765363729840847187a184938193217380739143904340313270984084a743a787a38073a371537143717031) = box27686_29_gram2759_run0 :=
  box27686_29_gram2759_run0_eq

private def box27686_29_gram2759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2759_run0 0 0 1 10 (124953344986881) false).map Grid.toRows)
private def box27686_29_gram2759_left : Option (Grid 12) := box27686_29_gram2759_leftRows.map Grid.ofRows
private theorem box27686_29_gram2759_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2759_run0 0 0 1 10 (124953344986881) false = box27686_29_gram2759_left := by decide +kernel

private def box27686_29_gram2759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2759_run0 0 0 1 10 (124953344986881) true).map Grid.toRows)
private def box27686_29_gram2759_right : Option (Grid 12) := box27686_29_gram2759_rightRows.map Grid.ofRows
private theorem box27686_29_gram2759_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2759_run0 0 0 1 10 (124953344986881) true = box27686_29_gram2759_right := by decide +kernel

private def box27686_29_gram2760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2759_left.bind (run row27686Orientation.signs 32 0x826186b996b8967561759783827387a1967195719541973186217621984061a581938273a65376539143904363525371403132a043a797835273a073807387a175a184a154a182a1a471a371))).map Grid.toRows)
private def box27686_29_gram2760_run0 : Option (Grid 12) := box27686_29_gram2760_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2760_run0_eq : (box27686_29_gram2759_left.bind (run row27686Orientation.signs 32 0x826186b996b8967561759783827387a1967195719541973186217621984061a581938273a65376539143904363525371403132a043a797835273a073807387a175a184a154a182a1a471a371)) = box27686_29_gram2760_run0 := by decide +kernel

private def box27686_29_gram2760_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2760_run0.bind (run row27686Orientation.signs 6 0x826186b996b8967561759783))).map Grid.toRows)
private def box27686_29_gram2760_run32 : Option (Grid 12) := box27686_29_gram2760_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2760_run32_eq : (box27686_29_gram2760_run0.bind (run row27686Orientation.signs 6 0x826186b996b8967561759783)) = box27686_29_gram2760_run32 := by decide +kernel

private theorem box27686_29_gram2760_run : box27686_29_gram2759_left.bind (run row27686Orientation.signs 38 0x826186b996b8967561759783827387a1967195719541973186217621984061a581938273a65376539143904363525371403132a043a797835273a073807387a175a184a154a182a1a471a371) = box27686_29_gram2760_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x826186b996b8967561759783827387a1967195719541973186217621984061a581938273a65376539143904363525371403132a043a797835273a073807387a175a184a154a182a1a471a371 box27686_29_gram2760_run0_eq (box27686_29_gram2760_run32_eq)

def box27686_29_gram2760 : Tree 12 := .close 38 0x826186b996b8967561759783827387a1967195719541973186217621984061a581938273a65376539143904363525371403132a043a797835273a073807387a175a184a154a182a1a471a371
private theorem box27686_29_gram2760_checked : box27686_29_gram2760.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2759_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2760_run (by decide +kernel)

private def box27686_29_gram2761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2759_right.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b89675617598a397838273807387a1967195719541973186217621a94061a581938273a6537653914390436352537143a75273a07387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_29_gram2761_run0 : Option (Grid 12) := box27686_29_gram2761_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2761_run0_eq : (box27686_29_gram2759_right.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b89675617598a397838273807387a1967195719541973186217621a94061a581938273a6537653914390436352537143a75273a07387a175a154a182a1a471a371)) = box27686_29_gram2761_run0 := by decide +kernel

private def box27686_29_gram2761_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2761_run0.bind (run row27686Orientation.signs 9 0x608280726072768160818261862186b996b8))).map Grid.toRows)
private def box27686_29_gram2761_run32 : Option (Grid 12) := box27686_29_gram2761_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2761_run32_eq : (box27686_29_gram2761_run0.bind (run row27686Orientation.signs 9 0x608280726072768160818261862186b996b8)) = box27686_29_gram2761_run32 := by decide +kernel

private theorem box27686_29_gram2761_run : box27686_29_gram2759_right.bind (run row27686Orientation.signs 41 0x608280726072768160818261862186b996b89675617598a397838273807387a1967195719541973186217621a94061a581938273a6537653914390436352537143a75273a07387a175a154a182a1a471a371) = box27686_29_gram2761_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x608280726072768160818261862186b996b89675617598a397838273807387a1967195719541973186217621a94061a581938273a6537653914390436352537143a75273a07387a175a154a182a1a471a371 box27686_29_gram2761_run0_eq (box27686_29_gram2761_run32_eq)

def box27686_29_gram2761 : Tree 12 := .close 41 0x608280726072768160818261862186b996b89675617598a397838273807387a1967195719541973186217621a94061a581938273a6537653914390436352537143a75273a07387a175a154a182a1a471a371
private theorem box27686_29_gram2761_checked : box27686_29_gram2761.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2759_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2761_run (by decide +kernel)

def box27686_29_gram2759 : Tree 12 := .split 23 0x6372765363729840847187a184938193217380739143904340313270984084a743a787a38073a371537143717031 1 10 (124953344986881) box27686_29_gram2760 box27686_29_gram2761
private theorem box27686_29_gram2759_checked : box27686_29_gram2759.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2755_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2759_run box27686_29_gram2759_left_eq box27686_29_gram2759_right_eq box27686_29_gram2760_checked box27686_29_gram2761_checked

def box27686_29_gram2755 : Tree 12 := .split 6 0x403143a787a375a1a471a371 3 7 (74241901894555) box27686_29_gram2756 box27686_29_gram2759
private theorem box27686_29_gram2755_checked : box27686_29_gram2755.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2747_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2755_run box27686_29_gram2755_left_eq box27686_29_gram2755_right_eq box27686_29_gram2756_checked box27686_29_gram2759_checked

def box27686_29_gram2747 : Tree 12 := .split 3 0x43a7a471a371 1 7 (-62419363790849) box27686_29_gram2748 box27686_29_gram2755
theorem box27686_29_gram2747_checked : box27686_29_gram2747.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2746_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2747_run box27686_29_gram2747_left_eq box27686_29_gram2747_right_eq box27686_29_gram2748_checked box27686_29_gram2755_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
