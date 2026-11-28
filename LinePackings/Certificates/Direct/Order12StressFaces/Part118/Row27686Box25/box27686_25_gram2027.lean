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
private def box27686_25_gram2027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2011_right.bind (run row27686Orientation.signs 17 0x527332a0213075a3a27363725371a03132a043a775a3a27376536372a072a3717031))).map Grid.toRows)
private def box27686_25_gram2027_run0 : Option (Grid 12) := box27686_25_gram2027_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2027_run0_eq : (box27686_25_gram2011_right.bind (run row27686Orientation.signs 17 0x527332a0213075a3a27363725371a03132a043a775a3a27376536372a072a3717031)) = box27686_25_gram2027_run0 := by decide +kernel

private theorem box27686_25_gram2027_run : box27686_25_gram2011_right.bind (run row27686Orientation.signs 17 0x527332a0213075a3a27363725371a03132a043a775a3a27376536372a072a3717031) = box27686_25_gram2027_run0 :=
  box27686_25_gram2027_run0_eq

private def box27686_25_gram2027_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2027_run0 0 0 1 7 (-38475957199676) false).map Grid.toRows)
private def box27686_25_gram2027_left : Option (Grid 12) := box27686_25_gram2027_leftRows.map Grid.ofRows
private theorem box27686_25_gram2027_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2027_run0 0 0 1 7 (-38475957199676) false = box27686_25_gram2027_left := by decide +kernel

private def box27686_25_gram2027_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2027_run0 0 0 1 7 (-38475957199676) true).map Grid.toRows)
private def box27686_25_gram2027_right : Option (Grid 12) := box27686_25_gram2027_rightRows.map Grid.ofRows
private theorem box27686_25_gram2027_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2027_run0 0 0 1 7 (-38475957199676) true = box27686_25_gram2027_right := by decide +kernel

private def box27686_25_gram2028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2027_left.bind (run row27686Orientation.signs 10 0x61a5a6537653635253715273a07275a1a3717031))).map Grid.toRows)
private def box27686_25_gram2028_run0 : Option (Grid 12) := box27686_25_gram2028_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2028_run0_eq : (box27686_25_gram2027_left.bind (run row27686Orientation.signs 10 0x61a5a6537653635253715273a07275a1a3717031)) = box27686_25_gram2028_run0 := by decide +kernel

private theorem box27686_25_gram2028_run : box27686_25_gram2027_left.bind (run row27686Orientation.signs 10 0x61a5a6537653635253715273a07275a1a3717031) = box27686_25_gram2028_run0 :=
  box27686_25_gram2028_run0_eq

private def box27686_25_gram2028_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2028_run0 0 0 1 10 (150816105435593) false).map Grid.toRows)
private def box27686_25_gram2028_left : Option (Grid 12) := box27686_25_gram2028_leftRows.map Grid.ofRows
private theorem box27686_25_gram2028_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2028_run0 0 0 1 10 (150816105435593) false = box27686_25_gram2028_left := by decide +kernel

private def box27686_25_gram2028_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2028_run0 0 0 1 10 (150816105435593) true).map Grid.toRows)
private def box27686_25_gram2028_right : Option (Grid 12) := box27686_25_gram2028_rightRows.map Grid.ofRows
private theorem box27686_25_gram2028_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2028_run0 0 0 1 10 (150816105435593) true = box27686_25_gram2028_right := by decide +kernel

private def box27686_25_gram2029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2028_left.bind (run row27686Orientation.signs 13 0x6175762132a021a7a273217332a0a273a0737051507387a175a1))).map Grid.toRows)
private def box27686_25_gram2029_run0 : Option (Grid 12) := box27686_25_gram2029_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2029_run0_eq : (box27686_25_gram2028_left.bind (run row27686Orientation.signs 13 0x6175762132a021a7a273217332a0a273a0737051507387a175a1)) = box27686_25_gram2029_run0 := by decide +kernel

private theorem box27686_25_gram2029_run : box27686_25_gram2028_left.bind (run row27686Orientation.signs 13 0x6175762132a021a7a273217332a0a273a0737051507387a175a1) = box27686_25_gram2029_run0 :=
  box27686_25_gram2029_run0_eq

private def box27686_25_gram2029_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2029_run0 0 0 3 7 (61007627871623) false).map Grid.toRows)
private def box27686_25_gram2029_left : Option (Grid 12) := box27686_25_gram2029_leftRows.map Grid.ofRows
private theorem box27686_25_gram2029_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2029_run0 0 0 3 7 (61007627871623) false = box27686_25_gram2029_left := by decide +kernel

private def box27686_25_gram2029_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2029_run0 0 0 3 7 (61007627871623) true).map Grid.toRows)
private def box27686_25_gram2029_right : Option (Grid 12) := box27686_25_gram2029_rightRows.map Grid.ofRows
private theorem box27686_25_gram2029_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2029_run0 0 0 3 7 (61007627871623) true = box27686_25_gram2029_right := by decide +kernel

private def box27686_25_gram2030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2029_left.bind (run row27686Orientation.signs 20 0x87a382732173a37282a132a021a787a3a273a073507370515031403132a0a072a371537143717031))).map Grid.toRows)
private def box27686_25_gram2030_run0 : Option (Grid 12) := box27686_25_gram2030_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2030_run0_eq : (box27686_25_gram2029_left.bind (run row27686Orientation.signs 20 0x87a382732173a37282a132a021a787a3a273a073507370515031403132a0a072a371537143717031)) = box27686_25_gram2030_run0 := by decide +kernel

private theorem box27686_25_gram2030_run : box27686_25_gram2029_left.bind (run row27686Orientation.signs 20 0x87a382732173a37282a132a021a787a3a273a073507370515031403132a0a072a371537143717031) = box27686_25_gram2030_run0 :=
  box27686_25_gram2030_run0_eq

private def box27686_25_gram2030_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2030_run0 0 0 1 7 (-44146443623975) false).map Grid.toRows)
private def box27686_25_gram2030_left : Option (Grid 12) := box27686_25_gram2030_leftRows.map Grid.ofRows
private theorem box27686_25_gram2030_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2030_run0 0 0 1 7 (-44146443623975) false = box27686_25_gram2030_left := by decide +kernel

private def box27686_25_gram2030_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2030_run0 0 0 1 7 (-44146443623975) true).map Grid.toRows)
private def box27686_25_gram2030_right : Option (Grid 12) := box27686_25_gram2030_rightRows.map Grid.ofRows
private theorem box27686_25_gram2030_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2030_run0 0 0 1 7 (-44146443623975) true = box27686_25_gram2030_right := by decide +kernel

private def box27686_25_gram2031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2030_left.bind (run row27686Orientation.signs 29 0x63b996b8b39898b663759671537197318621762198a0a94021a76175a27381732173a073807391439043a07275a1a471a3714371705170317621))).map Grid.toRows)
private def box27686_25_gram2031_run0 : Option (Grid 12) := box27686_25_gram2031_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2031_run0_eq : (box27686_25_gram2030_left.bind (run row27686Orientation.signs 29 0x63b996b8b39898b663759671537197318621762198a0a94021a76175a27381732173a073807391439043a07275a1a471a3714371705170317621)) = box27686_25_gram2031_run0 := by decide +kernel

private theorem box27686_25_gram2031_run : box27686_25_gram2030_left.bind (run row27686Orientation.signs 29 0x63b996b8b39898b663759671537197318621762198a0a94021a76175a27381732173a073807391439043a07275a1a471a3714371705170317621) = box27686_25_gram2031_run0 :=
  box27686_25_gram2031_run0_eq

def box27686_25_gram2031 : Tree 12 := .close 29 0x63b996b8b39898b663759671537197318621762198a0a94021a76175a27381732173a073807391439043a07275a1a471a3714371705170317621
private theorem box27686_25_gram2031_checked : box27686_25_gram2031.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2030_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2031_run (by decide +kernel)

private def box27686_25_gram2032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2030_right.bind (run row27686Orientation.signs 32 0x862186b981a721a798b6617587a375a382a3a2732173a37287a182a1967197318621762198a032a0a9406175a27381732173a073807391439043a072a3715371437170317621))).map Grid.toRows)
private def box27686_25_gram2032_run0 : Option (Grid 12) := box27686_25_gram2032_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2032_run0_eq : (box27686_25_gram2030_right.bind (run row27686Orientation.signs 32 0x862186b981a721a798b6617587a375a382a3a2732173a37287a182a1967197318621762198a032a0a9406175a27381732173a073807391439043a072a3715371437170317621)) = box27686_25_gram2032_run0 := by decide +kernel

private def box27686_25_gram2032_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2032_run0.bind (run row27686Orientation.signs 3 0x862186b981a7))).map Grid.toRows)
private def box27686_25_gram2032_run32 : Option (Grid 12) := box27686_25_gram2032_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2032_run32_eq : (box27686_25_gram2032_run0.bind (run row27686Orientation.signs 3 0x862186b981a7)) = box27686_25_gram2032_run32 := by decide +kernel

private theorem box27686_25_gram2032_run : box27686_25_gram2030_right.bind (run row27686Orientation.signs 35 0x862186b981a721a798b6617587a375a382a3a2732173a37287a182a1967197318621762198a032a0a9406175a27381732173a073807391439043a072a3715371437170317621) = box27686_25_gram2032_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x862186b981a721a798b6617587a375a382a3a2732173a37287a182a1967197318621762198a032a0a9406175a27381732173a073807391439043a072a3715371437170317621 box27686_25_gram2032_run0_eq (box27686_25_gram2032_run32_eq)

def box27686_25_gram2032 : Tree 12 := .close 35 0x862186b981a721a798b6617587a375a382a3a2732173a37287a182a1967197318621762198a032a0a9406175a27381732173a073807391439043a072a3715371437170317621
private theorem box27686_25_gram2032_checked : box27686_25_gram2032.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2030_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2032_run (by decide +kernel)

def box27686_25_gram2030 : Tree 12 := .split 20 0x87a382732173a37282a132a021a787a3a273a073507370515031403132a0a072a371537143717031 1 7 (-44146443623975) box27686_25_gram2031 box27686_25_gram2032
private theorem box27686_25_gram2030_checked : box27686_25_gram2030.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2029_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2030_run box27686_25_gram2030_left_eq box27686_25_gram2030_right_eq box27686_25_gram2031_checked box27686_25_gram2032_checked

private def box27686_25_gram2033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2029_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671862176216321984086b984a721a798b661a587a382a390a3a2738273817321738073a37282a196718671a621762132a0a940984084a721a7617587a380a3a27381732173a0738073a3727051973150314031762132a021a787a3a2732173a0739143a372a072a371537143717031))).map Grid.toRows)
private def box27686_25_gram2033_run0 : Option (Grid 12) := box27686_25_gram2033_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2033_run0_eq : (box27686_25_gram2029_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671862176216321984086b984a721a798b661a587a382a390a3a2738273817321738073a37282a196718671a621762132a0a940984084a721a7617587a380a3a27381732173a0738073a3727051973150314031762132a021a787a3a2732173a0739143a372a072a371537143717031)) = box27686_25_gram2033_run0 := by decide +kernel

private def box27686_25_gram2033_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2033_run0.bind (run row27686Orientation.signs 28 0x63b996b8b39898b69671862176216321984086b984a721a798b661a587a382a390a3a2738273817321738073a37282a196718671a6217621))).map Grid.toRows)
private def box27686_25_gram2033_run32 : Option (Grid 12) := box27686_25_gram2033_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2033_run32_eq : (box27686_25_gram2033_run0.bind (run row27686Orientation.signs 28 0x63b996b8b39898b69671862176216321984086b984a721a798b661a587a382a390a3a2738273817321738073a37282a196718671a6217621)) = box27686_25_gram2033_run32 := by decide +kernel

private theorem box27686_25_gram2033_run : box27686_25_gram2029_right.bind (run row27686Orientation.signs 60 0x63b996b8b39898b69671862176216321984086b984a721a798b661a587a382a390a3a2738273817321738073a37282a196718671a621762132a0a940984084a721a7617587a380a3a27381732173a0738073a3727051973150314031762132a021a787a3a2732173a0739143a372a072a371537143717031) = box27686_25_gram2033_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x63b996b8b39898b69671862176216321984086b984a721a798b661a587a382a390a3a2738273817321738073a37282a196718671a621762132a0a940984084a721a7617587a380a3a27381732173a0738073a3727051973150314031762132a021a787a3a2732173a0739143a372a072a371537143717031 box27686_25_gram2033_run0_eq (box27686_25_gram2033_run32_eq)

def box27686_25_gram2033 : Tree 12 := .close 60 0x63b996b8b39898b69671862176216321984086b984a721a798b661a587a382a390a3a2738273817321738073a37282a196718671a621762132a0a940984084a721a7617587a380a3a27381732173a0738073a3727051973150314031762132a021a787a3a2732173a0739143a372a072a371537143717031
private theorem box27686_25_gram2033_checked : box27686_25_gram2033.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2029_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2033_run (by decide +kernel)

def box27686_25_gram2029 : Tree 12 := .split 13 0x6175762132a021a7a273217332a0a273a0737051507387a175a1 3 7 (61007627871623) box27686_25_gram2030 box27686_25_gram2033
private theorem box27686_25_gram2029_checked : box27686_25_gram2029.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2028_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2029_run box27686_25_gram2029_left_eq box27686_25_gram2029_right_eq box27686_25_gram2030_checked box27686_25_gram2033_checked

private def box27686_25_gram2034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2028_right.bind (run row27686Orientation.signs 19 0x312032a721a7a273a372a3212130321021a7a273a37232a02130321032a721a7a273a371a031))).map Grid.toRows)
private def box27686_25_gram2034_run0 : Option (Grid 12) := box27686_25_gram2034_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2034_run0_eq : (box27686_25_gram2028_right.bind (run row27686Orientation.signs 19 0x312032a721a7a273a372a3212130321021a7a273a37232a02130321032a721a7a273a371a031)) = box27686_25_gram2034_run0 := by decide +kernel

private theorem box27686_25_gram2034_run : box27686_25_gram2028_right.bind (run row27686Orientation.signs 19 0x312032a721a7a273a372a3212130321021a7a273a37232a02130321032a721a7a273a371a031) = box27686_25_gram2034_run0 :=
  box27686_25_gram2034_run0_eq

def box27686_25_gram2034 : Tree 12 := .close 19 0x312032a721a7a273a372a3212130321021a7a273a37232a02130321032a721a7a273a371a031
private theorem box27686_25_gram2034_checked : box27686_25_gram2034.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2028_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2034_run (by decide +kernel)

def box27686_25_gram2028 : Tree 12 := .split 10 0x61a5a6537653635253715273a07275a1a3717031 1 10 (150816105435593) box27686_25_gram2029 box27686_25_gram2034
private theorem box27686_25_gram2028_checked : box27686_25_gram2028.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2027_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2028_run box27686_25_gram2028_left_eq box27686_25_gram2028_right_eq box27686_25_gram2029_checked box27686_25_gram2034_checked

private def box27686_25_gram2035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2027_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a6218621632132a0a9409840964086b996b884a721a798b66475617587a375a382a390a380a3a27381732173a37287a182a164715371a051503186217621602132a0a9409840964084a721a76475617587a375a390a380a3a273827381732173a37287a182a164715371a0515341503140317621602132a0a94043a721a7617587a375a3a2732173a37254a153716451a051534150314031762132a021a76175a174a27321735043a37254a180a1a4715341a031762132a02130321043a721a761a5a17475a3a273a073a6537653a0726352a4715471a3715371437175417031))).map Grid.toRows)
private def box27686_25_gram2035_run0 : Option (Grid 12) := box27686_25_gram2035_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2035_run0_eq : (box27686_25_gram2027_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a6218621632132a0a9409840964086b996b884a721a798b66475617587a375a382a390a380a3a27381732173a37287a182a164715371a051503186217621602132a0a9409840964084a721a76475617587a375a390a380a3a273827381732173a37287a182a164715371a0515341503140317621602132a0a94043a721a7617587a375a3a2732173a37254a153716451a051534150314031762132a021a76175a174a27321735043a37254a180a1a4715341a031762132a02130321043a721a761a5a17475a3a273a073a6537653a0726352a4715471a3715371437175417031)) = box27686_25_gram2035_run0 := by decide +kernel

private def box27686_25_gram2035_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2035_run0.bind (run row27686Orientation.signs 32 0x63a996b898b6a6218621632132a0a9409840964086b996b884a721a798b66475617587a375a382a390a380a3a27381732173a37287a182a164715371a051503186217621602132a0a9409840964084a721a76475617587a375a390a380a3a273827381732173a37287a182a164715371a0515341503140317621602132a0a94043a721a7617587a375a3a2732173a37254a153716451a051534150314031762132a021a76175))).map Grid.toRows)
private def box27686_25_gram2035_run32 : Option (Grid 12) := box27686_25_gram2035_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2035_run32_eq : (box27686_25_gram2035_run0.bind (run row27686Orientation.signs 32 0x63a996b898b6a6218621632132a0a9409840964086b996b884a721a798b66475617587a375a382a390a380a3a27381732173a37287a182a164715371a051503186217621602132a0a9409840964084a721a76475617587a375a390a380a3a273827381732173a37287a182a164715371a0515341503140317621602132a0a94043a721a7617587a375a3a2732173a37254a153716451a051534150314031762132a021a76175)) = box27686_25_gram2035_run32 := by decide +kernel

private def box27686_25_gram2035_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2035_run32.bind (run row27686Orientation.signs 32 0x63a996b898b6a6218621632132a0a9409840964086b996b884a721a798b66475617587a375a382a390a380a3a27381732173a37287a182a164715371a051503186217621602132a0a9409840964084a721a76475617587a375a390a380a3a273827381732173))).map Grid.toRows)
private def box27686_25_gram2035_run64 : Option (Grid 12) := box27686_25_gram2035_run64Rows.map Grid.ofRows
private theorem box27686_25_gram2035_run64_eq : (box27686_25_gram2035_run32.bind (run row27686Orientation.signs 32 0x63a996b898b6a6218621632132a0a9409840964086b996b884a721a798b66475617587a375a382a390a380a3a27381732173a37287a182a164715371a051503186217621602132a0a9409840964084a721a76475617587a375a390a380a3a273827381732173)) = box27686_25_gram2035_run64 := by decide +kernel

private def box27686_25_gram2035_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2035_run64.bind (run row27686Orientation.signs 19 0x63a996b898b6a6218621632132a0a9409840964086b996b884a721a798b66475617587a375a3))).map Grid.toRows)
private def box27686_25_gram2035_run96 : Option (Grid 12) := box27686_25_gram2035_run96Rows.map Grid.ofRows
private theorem box27686_25_gram2035_run96_eq : (box27686_25_gram2035_run64.bind (run row27686Orientation.signs 19 0x63a996b898b6a6218621632132a0a9409840964086b996b884a721a798b66475617587a375a3)) = box27686_25_gram2035_run96 := by decide +kernel

private theorem box27686_25_gram2035_run : box27686_25_gram2027_right.bind (run row27686Orientation.signs 115 0x63a996b898b6a6218621632132a0a9409840964086b996b884a721a798b66475617587a375a382a390a380a3a27381732173a37287a182a164715371a051503186217621602132a0a9409840964084a721a76475617587a375a390a380a3a273827381732173a37287a182a164715371a0515341503140317621602132a0a94043a721a7617587a375a3a2732173a37254a153716451a051534150314031762132a021a76175a174a27321735043a37254a180a1a4715341a031762132a02130321043a721a761a5a17475a3a273a073a6537653a0726352a4715471a3715371437175417031) = box27686_25_gram2035_run96 :=
  run_from_eq row27686Orientation.signs 32 83 0x63a996b898b6a6218621632132a0a9409840964086b996b884a721a798b66475617587a375a382a390a380a3a27381732173a37287a182a164715371a051503186217621602132a0a9409840964084a721a76475617587a375a390a380a3a273827381732173a37287a182a164715371a0515341503140317621602132a0a94043a721a7617587a375a3a2732173a37254a153716451a051534150314031762132a021a76175a174a27321735043a37254a180a1a4715341a031762132a02130321043a721a761a5a17475a3a273a073a6537653a0726352a4715471a3715371437175417031 box27686_25_gram2035_run0_eq (run_from_eq row27686Orientation.signs 32 51 0x63a996b898b6a6218621632132a0a9409840964086b996b884a721a798b66475617587a375a382a390a380a3a27381732173a37287a182a164715371a051503186217621602132a0a9409840964084a721a76475617587a375a390a380a3a273827381732173a37287a182a164715371a0515341503140317621602132a0a94043a721a7617587a375a3a2732173a37254a153716451a051534150314031762132a021a76175 box27686_25_gram2035_run32_eq (run_from_eq row27686Orientation.signs 32 19 0x63a996b898b6a6218621632132a0a9409840964086b996b884a721a798b66475617587a375a382a390a380a3a27381732173a37287a182a164715371a051503186217621602132a0a9409840964084a721a76475617587a375a390a380a3a273827381732173 box27686_25_gram2035_run64_eq (box27686_25_gram2035_run96_eq)))

def box27686_25_gram2035 : Tree 12 := .close 115 0x63a996b898b6a6218621632132a0a9409840964086b996b884a721a798b66475617587a375a382a390a380a3a27381732173a37287a182a164715371a051503186217621602132a0a9409840964084a721a76475617587a375a390a380a3a273827381732173a37287a182a164715371a0515341503140317621602132a0a94043a721a7617587a375a3a2732173a37254a153716451a051534150314031762132a021a76175a174a27321735043a37254a180a1a4715341a031762132a02130321043a721a761a5a17475a3a273a073a6537653a0726352a4715471a3715371437175417031
private theorem box27686_25_gram2035_checked : box27686_25_gram2035.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2027_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2035_run (by decide +kernel)

def box27686_25_gram2027 : Tree 12 := .split 17 0x527332a0213075a3a27363725371a03132a043a775a3a27376536372a072a3717031 1 7 (-38475957199676) box27686_25_gram2028 box27686_25_gram2035
theorem box27686_25_gram2027_checked : box27686_25_gram2027.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2011_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2027_run box27686_25_gram2027_left_eq box27686_25_gram2027_right_eq box27686_25_gram2028_checked box27686_25_gram2035_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
