module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_7_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram880_right.bind (run row27686Orientation.signs 3 0x923061a5a471))).map Grid.toRows)
private def box27686_7_gram892_run0 : Option (Grid 12) := box27686_7_gram892_run0Rows.map Grid.ofRows
private theorem box27686_7_gram892_run0_eq : (box27686_7_gram880_right.bind (run row27686Orientation.signs 3 0x923061a5a471)) = box27686_7_gram892_run0 := by decide +kernel

private theorem box27686_7_gram892_run : box27686_7_gram880_right.bind (run row27686Orientation.signs 3 0x923061a5a471) = box27686_7_gram892_run0 :=
  box27686_7_gram892_run0_eq

private def box27686_7_gram892_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram892_run0 0 0 3 7 (72573870776630) false).map Grid.toRows)
private def box27686_7_gram892_left : Option (Grid 12) := box27686_7_gram892_leftRows.map Grid.ofRows
private theorem box27686_7_gram892_left_eq : splitChild? row27686Orientation.signs box27686_7_gram892_run0 0 0 3 7 (72573870776630) false = box27686_7_gram892_left := by decide +kernel

private def box27686_7_gram892_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram892_run0 0 0 3 7 (72573870776630) true).map Grid.toRows)
private def box27686_7_gram892_right : Option (Grid 12) := box27686_7_gram892_rightRows.map Grid.ofRows
private theorem box27686_7_gram892_right_eq : splitChild? row27686Orientation.signs box27686_7_gram892_run0 0 0 3 7 (72573870776630) true = box27686_7_gram892_right := by decide +kernel

private def box27686_7_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram892_left.bind (run row27686Orientation.signs 4 0x327043a7a3717031))).map Grid.toRows)
private def box27686_7_gram893_run0 : Option (Grid 12) := box27686_7_gram893_run0Rows.map Grid.ofRows
private theorem box27686_7_gram893_run0_eq : (box27686_7_gram892_left.bind (run row27686Orientation.signs 4 0x327043a7a3717031)) = box27686_7_gram893_run0 := by decide +kernel

private theorem box27686_7_gram893_run : box27686_7_gram892_left.bind (run row27686Orientation.signs 4 0x327043a7a3717031) = box27686_7_gram893_run0 :=
  box27686_7_gram893_run0_eq

private def box27686_7_gram893_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram893_run0 0 0 1 7 (-52597472599889) false).map Grid.toRows)
private def box27686_7_gram893_left : Option (Grid 12) := box27686_7_gram893_leftRows.map Grid.ofRows
private theorem box27686_7_gram893_left_eq : splitChild? row27686Orientation.signs box27686_7_gram893_run0 0 0 1 7 (-52597472599889) false = box27686_7_gram893_left := by decide +kernel

private def box27686_7_gram893_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram893_run0 0 0 1 7 (-52597472599889) true).map Grid.toRows)
private def box27686_7_gram893_right : Option (Grid 12) := box27686_7_gram893_rightRows.map Grid.ofRows
private theorem box27686_7_gram893_right_eq : splitChild? row27686Orientation.signs box27686_7_gram893_run0 0 0 1 7 (-52597472599889) true = box27686_7_gram893_right := by decide +kernel

private def box27686_7_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram893_left.bind (run row27686Orientation.signs 22 0x6372849350319840807376536372537197414031327084a743a787a350739143a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_7_gram894_run0 : Option (Grid 12) := box27686_7_gram894_run0Rows.map Grid.ofRows
private theorem box27686_7_gram894_run0_eq : (box27686_7_gram893_left.bind (run row27686Orientation.signs 22 0x6372849350319840807376536372537197414031327084a743a787a350739143a07275a1a471a37143717031)) = box27686_7_gram894_run0 := by decide +kernel

private theorem box27686_7_gram894_run : box27686_7_gram893_left.bind (run row27686Orientation.signs 22 0x6372849350319840807376536372537197414031327084a743a787a350739143a07275a1a471a37143717031) = box27686_7_gram894_run0 :=
  box27686_7_gram894_run0_eq

private def box27686_7_gram894_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram894_run0 0 0 1 10 (146547105933030) false).map Grid.toRows)
private def box27686_7_gram894_left : Option (Grid 12) := box27686_7_gram894_leftRows.map Grid.ofRows
private theorem box27686_7_gram894_left_eq : splitChild? row27686Orientation.signs box27686_7_gram894_run0 0 0 1 10 (146547105933030) false = box27686_7_gram894_left := by decide +kernel

private def box27686_7_gram894_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram894_run0 0 0 1 10 (146547105933030) true).map Grid.toRows)
private def box27686_7_gram894_right : Option (Grid 12) := box27686_7_gram894_rightRows.map Grid.ofRows
private theorem box27686_7_gram894_right_eq : splitChild? row27686Orientation.signs box27686_7_gram894_run0 0 0 1 10 (146547105933030) true = box27686_7_gram894_right := by decide +kernel

private def box27686_7_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram894_left.bind (run row27686Orientation.signs 32 0x98b6967186217621984096b882a761a582a3819384718741a621862198409740914061a5849381939783a273827321738073a6537653984391439043635284715371403132a08490984084a743a787a380a3a273527387a175a1a471a371a051))).map Grid.toRows)
private def box27686_7_gram895_run0 : Option (Grid 12) := box27686_7_gram895_run0Rows.map Grid.ofRows
private theorem box27686_7_gram895_run0_eq : (box27686_7_gram894_left.bind (run row27686Orientation.signs 32 0x98b6967186217621984096b882a761a582a3819384718741a621862198409740914061a5849381939783a273827321738073a6537653984391439043635284715371403132a08490984084a743a787a380a3a273527387a175a1a471a371a051)) = box27686_7_gram895_run0 := by decide +kernel

private def box27686_7_gram895_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram895_run0.bind (run row27686Orientation.signs 16 0x98b6967186217621984096b882a761a582a3819384718741a621862198409740))).map Grid.toRows)
private def box27686_7_gram895_run32 : Option (Grid 12) := box27686_7_gram895_run32Rows.map Grid.ofRows
private theorem box27686_7_gram895_run32_eq : (box27686_7_gram895_run0.bind (run row27686Orientation.signs 16 0x98b6967186217621984096b882a761a582a3819384718741a621862198409740)) = box27686_7_gram895_run32 := by decide +kernel

private theorem box27686_7_gram895_run : box27686_7_gram894_left.bind (run row27686Orientation.signs 48 0x98b6967186217621984096b882a761a582a3819384718741a621862198409740914061a5849381939783a273827321738073a6537653984391439043635284715371403132a08490984084a743a787a380a3a273527387a175a1a471a371a051) = box27686_7_gram895_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x98b6967186217621984096b882a761a582a3819384718741a621862198409740914061a5849381939783a273827321738073a6537653984391439043635284715371403132a08490984084a743a787a380a3a273527387a175a1a471a371a051 box27686_7_gram895_run0_eq (box27686_7_gram895_run32_eq)

def box27686_7_gram895 : Tree 12 := .close 48 0x98b6967186217621984096b882a761a582a3819384718741a621862198409740914061a5849381939783a273827321738073a6537653984391439043635284715371403132a08490984084a743a787a380a3a273527387a175a1a471a371a051
private theorem box27686_7_gram895_checked : box27686_7_gram895.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram894_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram895_run (by decide +kernel)

private def box27686_7_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram894_right.bind (run row27686Orientation.signs 32 0x409884a798b687a380a3a382a37287329671826140318621762198a032a0a940974086b943a721a79675617590a380a3a27382732173914370a2a37282a196719571a0515031762132a0a94098409740914084a743a721a761a587a390a3a27321738073a65376539143a37263525371403132a0a94043a780a3a273527387a175a1a471a371a051))).map Grid.toRows)
private def box27686_7_gram896_run0 : Option (Grid 12) := box27686_7_gram896_run0Rows.map Grid.ofRows
private theorem box27686_7_gram896_run0_eq : (box27686_7_gram894_right.bind (run row27686Orientation.signs 32 0x409884a798b687a380a3a382a37287329671826140318621762198a032a0a940974086b943a721a79675617590a380a3a27382732173914370a2a37282a196719571a0515031762132a0a94098409740914084a743a721a761a587a390a3a27321738073a65376539143a37263525371403132a0a94043a780a3a273527387a175a1a471a371a051)) = box27686_7_gram896_run0 := by decide +kernel

private def box27686_7_gram896_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram896_run0.bind (run row27686Orientation.signs 32 0x409884a798b687a380a3a382a37287329671826140318621762198a032a0a940974086b943a721a79675617590a380a3a27382732173914370a2a37282a196719571a05150317621))).map Grid.toRows)
private def box27686_7_gram896_run32 : Option (Grid 12) := box27686_7_gram896_run32Rows.map Grid.ofRows
private theorem box27686_7_gram896_run32_eq : (box27686_7_gram896_run0.bind (run row27686Orientation.signs 32 0x409884a798b687a380a3a382a37287329671826140318621762198a032a0a940974086b943a721a79675617590a380a3a27382732173914370a2a37282a196719571a05150317621)) = box27686_7_gram896_run32 := by decide +kernel

private def box27686_7_gram896_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram896_run32.bind (run row27686Orientation.signs 4 0x409884a798b687a3))).map Grid.toRows)
private def box27686_7_gram896_run64 : Option (Grid 12) := box27686_7_gram896_run64Rows.map Grid.ofRows
private theorem box27686_7_gram896_run64_eq : (box27686_7_gram896_run32.bind (run row27686Orientation.signs 4 0x409884a798b687a3)) = box27686_7_gram896_run64 := by decide +kernel

private theorem box27686_7_gram896_run : box27686_7_gram894_right.bind (run row27686Orientation.signs 68 0x409884a798b687a380a3a382a37287329671826140318621762198a032a0a940974086b943a721a79675617590a380a3a27382732173914370a2a37282a196719571a0515031762132a0a94098409740914084a743a721a761a587a390a3a27321738073a65376539143a37263525371403132a0a94043a780a3a273527387a175a1a471a371a051) = box27686_7_gram896_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x409884a798b687a380a3a382a37287329671826140318621762198a032a0a940974086b943a721a79675617590a380a3a27382732173914370a2a37282a196719571a0515031762132a0a94098409740914084a743a721a761a587a390a3a27321738073a65376539143a37263525371403132a0a94043a780a3a273527387a175a1a471a371a051 box27686_7_gram896_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x409884a798b687a380a3a382a37287329671826140318621762198a032a0a940974086b943a721a79675617590a380a3a27382732173914370a2a37282a196719571a05150317621 box27686_7_gram896_run32_eq (box27686_7_gram896_run64_eq))

def box27686_7_gram896 : Tree 12 := .close 68 0x409884a798b687a380a3a382a37287329671826140318621762198a032a0a940974086b943a721a79675617590a380a3a27382732173914370a2a37282a196719571a0515031762132a0a94098409740914084a743a721a761a587a390a3a27321738073a65376539143a37263525371403132a0a94043a780a3a273527387a175a1a471a371a051
private theorem box27686_7_gram896_checked : box27686_7_gram896.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram894_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram896_run (by decide +kernel)

def box27686_7_gram894 : Tree 12 := .split 22 0x6372849350319840807376536372537197414031327084a743a787a350739143a07275a1a471a37143717031 1 10 (146547105933030) box27686_7_gram895 box27686_7_gram896
private theorem box27686_7_gram894_checked : box27686_7_gram894.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram893_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram894_run box27686_7_gram894_left_eq box27686_7_gram894_right_eq box27686_7_gram895_checked box27686_7_gram896_checked

private def box27686_7_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram893_right.bind (run row27686Orientation.signs 32 0x862186b996b898b6617582739671867182618621762198a0617587a3827321738073a372762132a0a94021a761a587a3a2732173a073a6537653a372635270519731503132a09140a2735273a0735073a37263725371403132a0a273a0739143a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_7_gram897_run0 : Option (Grid 12) := box27686_7_gram897_run0Rows.map Grid.ofRows
private theorem box27686_7_gram897_run0_eq : (box27686_7_gram893_right.bind (run row27686Orientation.signs 32 0x862186b996b898b6617582739671867182618621762198a0617587a3827321738073a372762132a0a94021a761a587a3a2732173a073a6537653a372635270519731503132a09140a2735273a0735073a37263725371403132a0a273a0739143a07275a1a471a37143717031)) = box27686_7_gram897_run0 := by decide +kernel

private def box27686_7_gram897_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram897_run0.bind (run row27686Orientation.signs 22 0x862186b996b898b6617582739671867182618621762198a0617587a3827321738073a372762132a0a94021a7))).map Grid.toRows)
private def box27686_7_gram897_run32 : Option (Grid 12) := box27686_7_gram897_run32Rows.map Grid.ofRows
private theorem box27686_7_gram897_run32_eq : (box27686_7_gram897_run0.bind (run row27686Orientation.signs 22 0x862186b996b898b6617582739671867182618621762198a0617587a3827321738073a372762132a0a94021a7)) = box27686_7_gram897_run32 := by decide +kernel

private theorem box27686_7_gram897_run : box27686_7_gram893_right.bind (run row27686Orientation.signs 54 0x862186b996b898b6617582739671867182618621762198a0617587a3827321738073a372762132a0a94021a761a587a3a2732173a073a6537653a372635270519731503132a09140a2735273a0735073a37263725371403132a0a273a0739143a07275a1a471a37143717031) = box27686_7_gram897_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x862186b996b898b6617582739671867182618621762198a0617587a3827321738073a372762132a0a94021a761a587a3a2732173a073a6537653a372635270519731503132a09140a2735273a0735073a37263725371403132a0a273a0739143a07275a1a471a37143717031 box27686_7_gram897_run0_eq (box27686_7_gram897_run32_eq)

def box27686_7_gram897 : Tree 12 := .close 54 0x862186b996b898b6617582739671867182618621762198a0617587a3827321738073a372762132a0a94021a761a587a3a2732173a073a6537653a372635270519731503132a09140a2735273a0735073a37263725371403132a0a273a0739143a07275a1a471a37143717031
private theorem box27686_7_gram897_checked : box27686_7_gram897.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram893_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram897_run (by decide +kernel)

def box27686_7_gram893 : Tree 12 := .split 4 0x327043a7a3717031 1 7 (-52597472599889) box27686_7_gram894 box27686_7_gram897
private theorem box27686_7_gram893_checked : box27686_7_gram893.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram892_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram893_run box27686_7_gram893_left_eq box27686_7_gram893_right_eq box27686_7_gram894_checked box27686_7_gram897_checked

private def box27686_7_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram892_right.bind (run row27686Orientation.signs 4 0x327043a7a3717031))).map Grid.toRows)
private def box27686_7_gram898_run0 : Option (Grid 12) := box27686_7_gram898_run0Rows.map Grid.ofRows
private theorem box27686_7_gram898_run0_eq : (box27686_7_gram892_right.bind (run row27686Orientation.signs 4 0x327043a7a3717031)) = box27686_7_gram898_run0 := by decide +kernel

private theorem box27686_7_gram898_run : box27686_7_gram892_right.bind (run row27686Orientation.signs 4 0x327043a7a3717031) = box27686_7_gram898_run0 :=
  box27686_7_gram898_run0_eq

private def box27686_7_gram898_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram898_run0 0 0 1 7 (-52597472599889) false).map Grid.toRows)
private def box27686_7_gram898_left : Option (Grid 12) := box27686_7_gram898_leftRows.map Grid.ofRows
private theorem box27686_7_gram898_left_eq : splitChild? row27686Orientation.signs box27686_7_gram898_run0 0 0 1 7 (-52597472599889) false = box27686_7_gram898_left := by decide +kernel

private def box27686_7_gram898_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram898_run0 0 0 1 7 (-52597472599889) true).map Grid.toRows)
private def box27686_7_gram898_right : Option (Grid 12) := box27686_7_gram898_rightRows.map Grid.ofRows
private theorem box27686_7_gram898_right_eq : splitChild? row27686Orientation.signs box27686_7_gram898_run0 0 0 1 7 (-52597472599889) true = box27686_7_gram898_right := by decide +kernel

private def box27686_7_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram898_left.bind (run row27686Orientation.signs 11 0x97314031327032a750739143a07275a1a37143717031))).map Grid.toRows)
private def box27686_7_gram899_run0 : Option (Grid 12) := box27686_7_gram899_run0Rows.map Grid.ofRows
private theorem box27686_7_gram899_run0_eq : (box27686_7_gram898_left.bind (run row27686Orientation.signs 11 0x97314031327032a750739143a07275a1a37143717031)) = box27686_7_gram899_run0 := by decide +kernel

private theorem box27686_7_gram899_run : box27686_7_gram898_left.bind (run row27686Orientation.signs 11 0x97314031327032a750739143a07275a1a37143717031) = box27686_7_gram899_run0 :=
  box27686_7_gram899_run0_eq

private def box27686_7_gram899_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram899_run0 0 0 1 10 (146547105933030) false).map Grid.toRows)
private def box27686_7_gram899_left : Option (Grid 12) := box27686_7_gram899_leftRows.map Grid.ofRows
private theorem box27686_7_gram899_left_eq : splitChild? row27686Orientation.signs box27686_7_gram899_run0 0 0 1 10 (146547105933030) false = box27686_7_gram899_left := by decide +kernel

private def box27686_7_gram899_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram899_run0 0 0 1 10 (146547105933030) true).map Grid.toRows)
private def box27686_7_gram899_right : Option (Grid 12) := box27686_7_gram899_rightRows.map Grid.ofRows
private theorem box27686_7_gram899_right_eq : splitChild? row27686Orientation.signs box27686_7_gram899_run0 0 0 1 10 (146547105933030) true = box27686_7_gram899_right := by decide +kernel

private def box27686_7_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram899_left.bind (run row27686Orientation.signs 32 0x98b69675967186217621984096b882a761a5a6537692635295718741862184a0984082a7978382738073637287a1874184a02174819380737692967287a192a042a021a0a94098408193a051503184a0984097408493a983527380739143904376a253714031984084a743a742a787a380a3a27387a175a1a471a371a051))).map Grid.toRows)
private def box27686_7_gram900_run0 : Option (Grid 12) := box27686_7_gram900_run0Rows.map Grid.ofRows
private theorem box27686_7_gram900_run0_eq : (box27686_7_gram899_left.bind (run row27686Orientation.signs 32 0x98b69675967186217621984096b882a761a5a6537692635295718741862184a0984082a7978382738073637287a1874184a02174819380737692967287a192a042a021a0a94098408193a051503184a0984097408493a983527380739143904376a253714031984084a743a742a787a380a3a27387a175a1a471a371a051)) = box27686_7_gram900_run0 := by decide +kernel

private def box27686_7_gram900_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram900_run0.bind (run row27686Orientation.signs 31 0x98b69675967186217621984096b882a761a5a6537692635295718741862184a0984082a7978382738073637287a1874184a02174819380737692967287a1))).map Grid.toRows)
private def box27686_7_gram900_run32 : Option (Grid 12) := box27686_7_gram900_run32Rows.map Grid.ofRows
private theorem box27686_7_gram900_run32_eq : (box27686_7_gram900_run0.bind (run row27686Orientation.signs 31 0x98b69675967186217621984096b882a761a5a6537692635295718741862184a0984082a7978382738073637287a1874184a02174819380737692967287a1)) = box27686_7_gram900_run32 := by decide +kernel

private theorem box27686_7_gram900_run : box27686_7_gram899_left.bind (run row27686Orientation.signs 63 0x98b69675967186217621984096b882a761a5a6537692635295718741862184a0984082a7978382738073637287a1874184a02174819380737692967287a192a042a021a0a94098408193a051503184a0984097408493a983527380739143904376a253714031984084a743a742a787a380a3a27387a175a1a471a371a051) = box27686_7_gram900_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x98b69675967186217621984096b882a761a5a6537692635295718741862184a0984082a7978382738073637287a1874184a02174819380737692967287a192a042a021a0a94098408193a051503184a0984097408493a983527380739143904376a253714031984084a743a742a787a380a3a27387a175a1a471a371a051 box27686_7_gram900_run0_eq (box27686_7_gram900_run32_eq)

def box27686_7_gram900 : Tree 12 := .close 63 0x98b69675967186217621984096b882a761a5a6537692635295718741862184a0984082a7978382738073637287a1874184a02174819380737692967287a192a042a021a0a94098408193a051503184a0984097408493a983527380739143904376a253714031984084a743a742a787a380a3a27387a175a1a471a371a051
private theorem box27686_7_gram900_checked : box27686_7_gram900.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram899_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram900_run (by decide +kernel)

private def box27686_7_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram899_right.bind (run row27686Orientation.signs 32 0x409884a798b69675867597a387a395a390a380a3a983857380739543a37295718571a0515031403186217621a321984097402130321084a743a721a761a587a380a3a2738273a372547153714031a62132a0a940213043a732a721a761a5a675a27387a175a1a471a371a051))).map Grid.toRows)
private def box27686_7_gram901_run0 : Option (Grid 12) := box27686_7_gram901_run0Rows.map Grid.ofRows
private theorem box27686_7_gram901_run0_eq : (box27686_7_gram899_right.bind (run row27686Orientation.signs 32 0x409884a798b69675867597a387a395a390a380a3a983857380739543a37295718571a0515031403186217621a321984097402130321084a743a721a761a587a380a3a2738273a372547153714031a62132a0a940213043a732a721a761a5a675a27387a175a1a471a371a051)) = box27686_7_gram901_run0 := by decide +kernel

private def box27686_7_gram901_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram901_run0.bind (run row27686Orientation.signs 22 0x409884a798b69675867597a387a395a390a380a3a983857380739543a37295718571a0515031403186217621))).map Grid.toRows)
private def box27686_7_gram901_run32 : Option (Grid 12) := box27686_7_gram901_run32Rows.map Grid.ofRows
private theorem box27686_7_gram901_run32_eq : (box27686_7_gram901_run0.bind (run row27686Orientation.signs 22 0x409884a798b69675867597a387a395a390a380a3a983857380739543a37295718571a0515031403186217621)) = box27686_7_gram901_run32 := by decide +kernel

private theorem box27686_7_gram901_run : box27686_7_gram899_right.bind (run row27686Orientation.signs 54 0x409884a798b69675867597a387a395a390a380a3a983857380739543a37295718571a0515031403186217621a321984097402130321084a743a721a761a587a380a3a2738273a372547153714031a62132a0a940213043a732a721a761a5a675a27387a175a1a471a371a051) = box27686_7_gram901_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x409884a798b69675867597a387a395a390a380a3a983857380739543a37295718571a0515031403186217621a321984097402130321084a743a721a761a587a380a3a2738273a372547153714031a62132a0a940213043a732a721a761a5a675a27387a175a1a471a371a051 box27686_7_gram901_run0_eq (box27686_7_gram901_run32_eq)

def box27686_7_gram901 : Tree 12 := .close 54 0x409884a798b69675867597a387a395a390a380a3a983857380739543a37295718571a0515031403186217621a321984097402130321084a743a721a761a587a380a3a2738273a372547153714031a62132a0a940213043a732a721a761a5a675a27387a175a1a471a371a051
private theorem box27686_7_gram901_checked : box27686_7_gram901.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram899_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram901_run (by decide +kernel)

def box27686_7_gram899 : Tree 12 := .split 11 0x97314031327032a750739143a07275a1a37143717031 1 10 (146547105933030) box27686_7_gram900 box27686_7_gram901
private theorem box27686_7_gram899_checked : box27686_7_gram899.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram898_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram899_run box27686_7_gram899_left_eq box27686_7_gram899_right_eq box27686_7_gram900_checked box27686_7_gram901_checked

private def box27686_7_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram898_right.bind (run row27686Orientation.signs 32 0x862186b996b898b69675617582a3a37296718621762198a0a9402130321021a761a582a380a3a273827376a2a372a62132a0213021a787a3a273a0739543a3729571547153719731403132a082a732a7a273a0739143a07287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_7_gram902_run0 : Option (Grid 12) := box27686_7_gram902_run0Rows.map Grid.ofRows
private theorem box27686_7_gram902_run0_eq : (box27686_7_gram898_right.bind (run row27686Orientation.signs 32 0x862186b996b898b69675617582a3a37296718621762198a0a9402130321021a761a582a380a3a273827376a2a372a62132a0213021a787a3a273a0739543a3729571547153719731403132a082a732a7a273a0739143a07287a175a1a471a37143717031)) = box27686_7_gram902_run0 := by decide +kernel

private def box27686_7_gram902_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram902_run0.bind (run row27686Orientation.signs 18 0x862186b996b898b69675617582a3a37296718621762198a0a9402130321021a761a582a3))).map Grid.toRows)
private def box27686_7_gram902_run32 : Option (Grid 12) := box27686_7_gram902_run32Rows.map Grid.ofRows
private theorem box27686_7_gram902_run32_eq : (box27686_7_gram902_run0.bind (run row27686Orientation.signs 18 0x862186b996b898b69675617582a3a37296718621762198a0a9402130321021a761a582a3)) = box27686_7_gram902_run32 := by decide +kernel

private theorem box27686_7_gram902_run : box27686_7_gram898_right.bind (run row27686Orientation.signs 50 0x862186b996b898b69675617582a3a37296718621762198a0a9402130321021a761a582a380a3a273827376a2a372a62132a0213021a787a3a273a0739543a3729571547153719731403132a082a732a7a273a0739143a07287a175a1a471a37143717031) = box27686_7_gram902_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x862186b996b898b69675617582a3a37296718621762198a0a9402130321021a761a582a380a3a273827376a2a372a62132a0213021a787a3a273a0739543a3729571547153719731403132a082a732a7a273a0739143a07287a175a1a471a37143717031 box27686_7_gram902_run0_eq (box27686_7_gram902_run32_eq)

def box27686_7_gram902 : Tree 12 := .close 50 0x862186b996b898b69675617582a3a37296718621762198a0a9402130321021a761a582a380a3a273827376a2a372a62132a0213021a787a3a273a0739543a3729571547153719731403132a082a732a7a273a0739143a07287a175a1a471a37143717031
private theorem box27686_7_gram902_checked : box27686_7_gram902.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram898_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram902_run (by decide +kernel)

def box27686_7_gram898 : Tree 12 := .split 4 0x327043a7a3717031 1 7 (-52597472599889) box27686_7_gram899 box27686_7_gram902
private theorem box27686_7_gram898_checked : box27686_7_gram898.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram892_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram898_run box27686_7_gram898_left_eq box27686_7_gram898_right_eq box27686_7_gram899_checked box27686_7_gram902_checked

def box27686_7_gram892 : Tree 12 := .split 3 0x923061a5a471 3 7 (72573870776630) box27686_7_gram893 box27686_7_gram898
theorem box27686_7_gram892_checked : box27686_7_gram892.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram880_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram892_run box27686_7_gram892_left_eq box27686_7_gram892_right_eq box27686_7_gram893_checked box27686_7_gram898_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
