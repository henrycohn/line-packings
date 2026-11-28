module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram2047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2046_left.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_24_gram2047_run0 : Option (Grid 12) := box27686_24_gram2047_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2047_run0_eq : (box27686_24_gram2046_left.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_24_gram2047_run0 := by decide +kernel

private theorem box27686_24_gram2047_run : box27686_24_gram2046_left.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_24_gram2047_run0 :=
  box27686_24_gram2047_run0_eq

private def box27686_24_gram2047_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2047_run0 0 0 1 7 (-37951765890128) false).map Grid.toRows)
private def box27686_24_gram2047_left : Option (Grid 12) := box27686_24_gram2047_leftRows.map Grid.ofRows
private theorem box27686_24_gram2047_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2047_run0 0 0 1 7 (-37951765890128) false = box27686_24_gram2047_left := by decide +kernel

private def box27686_24_gram2047_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2047_run0 0 0 1 7 (-37951765890128) true).map Grid.toRows)
private def box27686_24_gram2047_right : Option (Grid 12) := box27686_24_gram2047_rightRows.map Grid.ofRows
private theorem box27686_24_gram2047_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2047_run0 0 0 1 7 (-37951765890128) true = box27686_24_gram2047_right := by decide +kernel

private def box27686_24_gram2048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2047_left.bind (run row27686Orientation.signs 4 0x63723270a0727031))).map Grid.toRows)
private def box27686_24_gram2048_run0 : Option (Grid 12) := box27686_24_gram2048_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2048_run0_eq : (box27686_24_gram2047_left.bind (run row27686Orientation.signs 4 0x63723270a0727031)) = box27686_24_gram2048_run0 := by decide +kernel

private theorem box27686_24_gram2048_run : box27686_24_gram2047_left.bind (run row27686Orientation.signs 4 0x63723270a0727031) = box27686_24_gram2048_run0 :=
  box27686_24_gram2048_run0_eq

private def box27686_24_gram2048_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2048_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram2048_left : Option (Grid 12) := box27686_24_gram2048_leftRows.map Grid.ofRows
private theorem box27686_24_gram2048_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2048_run0 0 0 1 10 (128860601135484) false = box27686_24_gram2048_left := by decide +kernel

private def box27686_24_gram2048_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2048_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram2048_right : Option (Grid 12) := box27686_24_gram2048_rightRows.map Grid.ofRows
private theorem box27686_24_gram2048_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2048_run0 0 0 1 10 (128860601135484) true = box27686_24_gram2048_right := by decide +kernel

private def box27686_24_gram2049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2048_left.bind (run row27686Orientation.signs 6 0x403143a787a375a1a471a371))).map Grid.toRows)
private def box27686_24_gram2049_run0 : Option (Grid 12) := box27686_24_gram2049_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2049_run0_eq : (box27686_24_gram2048_left.bind (run row27686Orientation.signs 6 0x403143a787a375a1a471a371)) = box27686_24_gram2049_run0 := by decide +kernel

private theorem box27686_24_gram2049_run : box27686_24_gram2048_left.bind (run row27686Orientation.signs 6 0x403143a787a375a1a471a371) = box27686_24_gram2049_run0 :=
  box27686_24_gram2049_run0_eq

private def box27686_24_gram2049_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2049_run0 0 0 3 7 (72459287386114) false).map Grid.toRows)
private def box27686_24_gram2049_left : Option (Grid 12) := box27686_24_gram2049_leftRows.map Grid.ofRows
private theorem box27686_24_gram2049_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2049_run0 0 0 3 7 (72459287386114) false = box27686_24_gram2049_left := by decide +kernel

private def box27686_24_gram2049_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2049_run0 0 0 3 7 (72459287386114) true).map Grid.toRows)
private def box27686_24_gram2049_right : Option (Grid 12) := box27686_24_gram2049_rightRows.map Grid.ofRows
private theorem box27686_24_gram2049_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2049_run0 0 0 3 7 (72459287386114) true = box27686_24_gram2049_right := by decide +kernel

private def box27686_24_gram2050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2049_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984096b861758193807387a197318621762184a0984061a58273817321738073a653765391439043635287a182a1403184a0327084a743a787a3527381732173a0738073a072a3715371437170313270))).map Grid.toRows)
private def box27686_24_gram2050_run0 : Option (Grid 12) := box27686_24_gram2050_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2050_run0_eq : (box27686_24_gram2049_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984096b861758193807387a197318621762184a0984061a58273817321738073a653765391439043635287a182a1403184a0327084a743a787a3527381732173a0738073a072a3715371437170313270)) = box27686_24_gram2050_run0 := by decide +kernel

private def box27686_24_gram2050_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2050_run0.bind (run row27686Orientation.signs 14 0x86b996b898b6967186217621984096b861758193807387a197318621))).map Grid.toRows)
private def box27686_24_gram2050_run32 : Option (Grid 12) := box27686_24_gram2050_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2050_run32_eq : (box27686_24_gram2050_run0.bind (run row27686Orientation.signs 14 0x86b996b898b6967186217621984096b861758193807387a197318621)) = box27686_24_gram2050_run32 := by decide +kernel

private theorem box27686_24_gram2050_run : box27686_24_gram2049_left.bind (run row27686Orientation.signs 46 0x86b996b898b6967186217621984096b861758193807387a197318621762184a0984061a58273817321738073a653765391439043635287a182a1403184a0327084a743a787a3527381732173a0738073a072a3715371437170313270) = box27686_24_gram2050_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x86b996b898b6967186217621984096b861758193807387a197318621762184a0984061a58273817321738073a653765391439043635287a182a1403184a0327084a743a787a3527381732173a0738073a072a3715371437170313270 box27686_24_gram2050_run0_eq (box27686_24_gram2050_run32_eq)

def box27686_24_gram2050 : Tree 12 := .close 46 0x86b996b898b6967186217621984096b861758193807387a197318621762184a0984061a58273817321738073a653765391439043635287a182a1403184a0327084a743a787a3527381732173a0738073a072a3715371437170313270
private theorem box27686_24_gram2050_checked : box27686_24_gram2050.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2049_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2050_run (by decide +kernel)

private def box27686_24_gram2051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2049_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6617596718671762198406175819382739731762184a0984061a521738073a6537653914363524031327084a743a787a35273a073a371537143717031))).map Grid.toRows)
private def box27686_24_gram2051_run0 : Option (Grid 12) := box27686_24_gram2051_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2051_run0_eq : (box27686_24_gram2049_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6617596718671762198406175819382739731762184a0984061a521738073a6537653914363524031327084a743a787a35273a073a371537143717031)) = box27686_24_gram2051_run0 := by decide +kernel

private def box27686_24_gram2051_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2051_run0.bind (run row27686Orientation.signs 2 0x826186b9))).map Grid.toRows)
private def box27686_24_gram2051_run32 : Option (Grid 12) := box27686_24_gram2051_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2051_run32_eq : (box27686_24_gram2051_run0.bind (run row27686Orientation.signs 2 0x826186b9)) = box27686_24_gram2051_run32 := by decide +kernel

private theorem box27686_24_gram2051_run : box27686_24_gram2049_right.bind (run row27686Orientation.signs 34 0x826186b996b898b6617596718671762198406175819382739731762184a0984061a521738073a6537653914363524031327084a743a787a35273a073a371537143717031) = box27686_24_gram2051_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x826186b996b898b6617596718671762198406175819382739731762184a0984061a521738073a6537653914363524031327084a743a787a35273a073a371537143717031 box27686_24_gram2051_run0_eq (box27686_24_gram2051_run32_eq)

def box27686_24_gram2051 : Tree 12 := .close 34 0x826186b996b898b6617596718671762198406175819382739731762184a0984061a521738073a6537653914363524031327084a743a787a35273a073a371537143717031
private theorem box27686_24_gram2051_checked : box27686_24_gram2051.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2049_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2051_run (by decide +kernel)

def box27686_24_gram2049 : Tree 12 := .split 6 0x403143a787a375a1a471a371 3 7 (72459287386114) box27686_24_gram2050 box27686_24_gram2051
private theorem box27686_24_gram2049_checked : box27686_24_gram2049.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2048_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2049_run box27686_24_gram2049_left_eq box27686_24_gram2049_right_eq box27686_24_gram2050_checked box27686_24_gram2051_checked

private def box27686_24_gram2052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2048_right.bind (run row27686Orientation.signs 32 0x6175762121a761a5a273217376536352a62132a021a761a5a273a6536352a051503132a0a27352732173a07354715371705132a0a273a073507387a175a1a471a371))).map Grid.toRows)
private def box27686_24_gram2052_run0 : Option (Grid 12) := box27686_24_gram2052_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2052_run0_eq : (box27686_24_gram2048_right.bind (run row27686Orientation.signs 32 0x6175762121a761a5a273217376536352a62132a021a761a5a273a6536352a051503132a0a27352732173a07354715371705132a0a273a073507387a175a1a471a371)) = box27686_24_gram2052_run0 := by decide +kernel

private def box27686_24_gram2052_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2052_run0.bind (run row27686Orientation.signs 1 0x6175))).map Grid.toRows)
private def box27686_24_gram2052_run32 : Option (Grid 12) := box27686_24_gram2052_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2052_run32_eq : (box27686_24_gram2052_run0.bind (run row27686Orientation.signs 1 0x6175)) = box27686_24_gram2052_run32 := by decide +kernel

private theorem box27686_24_gram2052_run : box27686_24_gram2048_right.bind (run row27686Orientation.signs 33 0x6175762121a761a5a273217376536352a62132a021a761a5a273a6536352a051503132a0a27352732173a07354715371705132a0a273a073507387a175a1a471a371) = box27686_24_gram2052_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x6175762121a761a5a273217376536352a62132a021a761a5a273a6536352a051503132a0a27352732173a07354715371705132a0a273a073507387a175a1a471a371 box27686_24_gram2052_run0_eq (box27686_24_gram2052_run32_eq)

private def box27686_24_gram2052_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2052_run32 0 0 3 7 (72459287386114) false).map Grid.toRows)
private def box27686_24_gram2052_left : Option (Grid 12) := box27686_24_gram2052_leftRows.map Grid.ofRows
private theorem box27686_24_gram2052_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2052_run32 0 0 3 7 (72459287386114) false = box27686_24_gram2052_left := by decide +kernel

private def box27686_24_gram2052_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2052_run32 0 0 3 7 (72459287386114) true).map Grid.toRows)
private def box27686_24_gram2052_right : Option (Grid 12) := box27686_24_gram2052_rightRows.map Grid.ofRows
private theorem box27686_24_gram2052_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2052_run32 0 0 3 7 (72459287386114) true = box27686_24_gram2052_right := by decide +kernel

private def box27686_24_gram2053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2052_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967163718621762186b996b898b6617582a32173975396718621762198a032a0a9406175a273827381732173a073807370519541973150314031762132a087a3a2732173a0739143a072a371537143717031))).map Grid.toRows)
private def box27686_24_gram2053_run0 : Option (Grid 12) := box27686_24_gram2053_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2053_run0_eq : (box27686_24_gram2052_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967163718621762186b996b898b6617582a32173975396718621762198a032a0a9406175a273827381732173a073807370519541973150314031762132a087a3a2732173a0739143a072a371537143717031)) = box27686_24_gram2053_run0 := by decide +kernel

private def box27686_24_gram2053_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2053_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b6967163718621762186b996b898b6617582a3))).map Grid.toRows)
private def box27686_24_gram2053_run32 : Option (Grid 12) := box27686_24_gram2053_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2053_run32_eq : (box27686_24_gram2053_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b6967163718621762186b996b898b6617582a3)) = box27686_24_gram2053_run32 := by decide +kernel

private theorem box27686_24_gram2053_run : box27686_24_gram2052_left.bind (run row27686Orientation.signs 45 0x63b996b8b39898b6967163718621762186b996b898b6617582a32173975396718621762198a032a0a9406175a273827381732173a073807370519541973150314031762132a087a3a2732173a0739143a072a371537143717031) = box27686_24_gram2053_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x63b996b8b39898b6967163718621762186b996b898b6617582a32173975396718621762198a032a0a9406175a273827381732173a073807370519541973150314031762132a087a3a2732173a0739143a072a371537143717031 box27686_24_gram2053_run0_eq (box27686_24_gram2053_run32_eq)

def box27686_24_gram2053 : Tree 12 := .close 45 0x63b996b8b39898b6967163718621762186b996b898b6617582a32173975396718621762198a032a0a9406175a273827381732173a073807370519541973150314031762132a087a3a2732173a0739143a072a371537143717031
private theorem box27686_24_gram2053_checked : box27686_24_gram2053.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2052_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2053_run (by decide +kernel)

private def box27686_24_gram2054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2052_right.bind (run row27686Orientation.signs 32 0x71a3a382826132a086b996b898b6617596718621762198a0a94021a76175a273827381732173a0738073975382a170519541973150314031762132a021a787a3a2732173a0739143a072a371537143717031))).map Grid.toRows)
private def box27686_24_gram2054_run0 : Option (Grid 12) := box27686_24_gram2054_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2054_run0_eq : (box27686_24_gram2052_right.bind (run row27686Orientation.signs 32 0x71a3a382826132a086b996b898b6617596718621762198a0a94021a76175a273827381732173a0738073975382a170519541973150314031762132a021a787a3a2732173a0739143a072a371537143717031)) = box27686_24_gram2054_run0 := by decide +kernel

private def box27686_24_gram2054_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2054_run0.bind (run row27686Orientation.signs 9 0x71a3a382826132a086b996b898b661759671))).map Grid.toRows)
private def box27686_24_gram2054_run32 : Option (Grid 12) := box27686_24_gram2054_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2054_run32_eq : (box27686_24_gram2054_run0.bind (run row27686Orientation.signs 9 0x71a3a382826132a086b996b898b661759671)) = box27686_24_gram2054_run32 := by decide +kernel

private theorem box27686_24_gram2054_run : box27686_24_gram2052_right.bind (run row27686Orientation.signs 41 0x71a3a382826132a086b996b898b6617596718621762198a0a94021a76175a273827381732173a0738073975382a170519541973150314031762132a021a787a3a2732173a0739143a072a371537143717031) = box27686_24_gram2054_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x71a3a382826132a086b996b898b6617596718621762198a0a94021a76175a273827381732173a0738073975382a170519541973150314031762132a021a787a3a2732173a0739143a072a371537143717031 box27686_24_gram2054_run0_eq (box27686_24_gram2054_run32_eq)

def box27686_24_gram2054 : Tree 12 := .close 41 0x71a3a382826132a086b996b898b6617596718621762198a0a94021a76175a273827381732173a0738073975382a170519541973150314031762132a021a787a3a2732173a0739143a072a371537143717031
private theorem box27686_24_gram2054_checked : box27686_24_gram2054.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2052_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2054_run (by decide +kernel)

def box27686_24_gram2052 : Tree 12 := .split 33 0x6175762121a761a5a273217376536352a62132a021a761a5a273a6536352a051503132a0a27352732173a07354715371705132a0a273a073507387a175a1a471a371 3 7 (72459287386114) box27686_24_gram2053 box27686_24_gram2054
private theorem box27686_24_gram2052_checked : box27686_24_gram2052.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2048_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2052_run box27686_24_gram2052_left_eq box27686_24_gram2052_right_eq box27686_24_gram2053_checked box27686_24_gram2054_checked

def box27686_24_gram2048 : Tree 12 := .split 4 0x63723270a0727031 1 10 (128860601135484) box27686_24_gram2049 box27686_24_gram2052
private theorem box27686_24_gram2048_checked : box27686_24_gram2048.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2047_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2048_run box27686_24_gram2048_left_eq box27686_24_gram2048_right_eq box27686_24_gram2049_checked box27686_24_gram2052_checked

private def box27686_24_gram2055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2047_right.bind (run row27686Orientation.signs 11 0x53713270632032102173a072607275a1547143717031))).map Grid.toRows)
private def box27686_24_gram2055_run0 : Option (Grid 12) := box27686_24_gram2055_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2055_run0_eq : (box27686_24_gram2047_right.bind (run row27686Orientation.signs 11 0x53713270632032102173a072607275a1547143717031)) = box27686_24_gram2055_run0 := by decide +kernel

private theorem box27686_24_gram2055_run : box27686_24_gram2047_right.bind (run row27686Orientation.signs 11 0x53713270632032102173a072607275a1547143717031) = box27686_24_gram2055_run0 :=
  box27686_24_gram2055_run0_eq

private def box27686_24_gram2055_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2055_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram2055_left : Option (Grid 12) := box27686_24_gram2055_leftRows.map Grid.ofRows
private theorem box27686_24_gram2055_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2055_run0 0 0 1 10 (128860601135484) false = box27686_24_gram2055_left := by decide +kernel

private def box27686_24_gram2055_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2055_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram2055_right : Option (Grid 12) := box27686_24_gram2055_rightRows.map Grid.ofRows
private theorem box27686_24_gram2055_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2055_run0 0 0 1 10 (128860601135484) true = box27686_24_gram2055_right := by decide +kernel

private def box27686_24_gram2056_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2055_left.bind (run row27686Orientation.signs 17 0x6175762161a52173a6537653635232a087a3a2735273a07387a175a154a1a471a371))).map Grid.toRows)
private def box27686_24_gram2056_run0 : Option (Grid 12) := box27686_24_gram2056_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2056_run0_eq : (box27686_24_gram2055_left.bind (run row27686Orientation.signs 17 0x6175762161a52173a6537653635232a087a3a2735273a07387a175a154a1a471a371)) = box27686_24_gram2056_run0 := by decide +kernel

private theorem box27686_24_gram2056_run : box27686_24_gram2055_left.bind (run row27686Orientation.signs 17 0x6175762161a52173a6537653635232a087a3a2735273a07387a175a154a1a471a371) = box27686_24_gram2056_run0 :=
  box27686_24_gram2056_run0_eq

private def box27686_24_gram2056_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2056_run0 0 0 3 7 (72459287386114) false).map Grid.toRows)
private def box27686_24_gram2056_left : Option (Grid 12) := box27686_24_gram2056_leftRows.map Grid.ofRows
private theorem box27686_24_gram2056_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2056_run0 0 0 3 7 (72459287386114) false = box27686_24_gram2056_left := by decide +kernel

private def box27686_24_gram2056_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2056_run0 0 0 3 7 (72459287386114) true).map Grid.toRows)
private def box27686_24_gram2056_right : Option (Grid 12) := box27686_24_gram2056_rightRows.map Grid.ofRows
private theorem box27686_24_gram2056_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2056_run0 0 0 3 7 (72459287386114) true = box27686_24_gram2056_right := by decide +kernel

private def box27686_24_gram2057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2056_left.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6ba86637596a3a673a653a38276326371826186b963b996b8b39898b686b996b898b6967586717621984096b884a798b6967561758173217387a18671762132a0984096b884a798b696756175a2738273817321738073975387a19671867195419731762132a0a940984084a76175a273817321738073914387a14031762132a043a787a3a27381732173a073a072a37153717031))).map Grid.toRows)
private def box27686_24_gram2057_run0 : Option (Grid 12) := box27686_24_gram2057_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2057_run0_eq : (box27686_24_gram2056_left.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6ba86637596a3a673a653a38276326371826186b963b996b8b39898b686b996b898b6967586717621984096b884a798b6967561758173217387a18671762132a0984096b884a798b696756175a2738273817321738073975387a19671867195419731762132a0a940984084a76175a273817321738073914387a14031762132a043a787a3a27381732173a073a072a37153717031)) = box27686_24_gram2057_run0 := by decide +kernel

private def box27686_24_gram2057_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2057_run0.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6ba86637596a3a673a653a38276326371826186b963b996b8b39898b686b996b898b6967586717621984096b884a798b6967561758173217387a18671762132a0984096b884a798b696756175a273827381732173))).map Grid.toRows)
private def box27686_24_gram2057_run32 : Option (Grid 12) := box27686_24_gram2057_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2057_run32_eq : (box27686_24_gram2057_run0.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6ba86637596a3a673a653a38276326371826186b963b996b8b39898b686b996b898b6967586717621984096b884a798b6967561758173217387a18671762132a0984096b884a798b696756175a273827381732173)) = box27686_24_gram2057_run32 := by decide +kernel

private def box27686_24_gram2057_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2057_run32.bind (run row27686Orientation.signs 14 0x63b996b898b6b3a6ba86637596a3a673a653a38276326371826186b9))).map Grid.toRows)
private def box27686_24_gram2057_run64 : Option (Grid 12) := box27686_24_gram2057_run64Rows.map Grid.ofRows
private theorem box27686_24_gram2057_run64_eq : (box27686_24_gram2057_run32.bind (run row27686Orientation.signs 14 0x63b996b898b6b3a6ba86637596a3a673a653a38276326371826186b9)) = box27686_24_gram2057_run64 := by decide +kernel

private theorem box27686_24_gram2057_run : box27686_24_gram2056_left.bind (run row27686Orientation.signs 78 0x63b996b898b6b3a6ba86637596a3a673a653a38276326371826186b963b996b8b39898b686b996b898b6967586717621984096b884a798b6967561758173217387a18671762132a0984096b884a798b696756175a2738273817321738073975387a19671867195419731762132a0a940984084a76175a273817321738073914387a14031762132a043a787a3a27381732173a073a072a37153717031) = box27686_24_gram2057_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x63b996b898b6b3a6ba86637596a3a673a653a38276326371826186b963b996b8b39898b686b996b898b6967586717621984096b884a798b6967561758173217387a18671762132a0984096b884a798b696756175a2738273817321738073975387a19671867195419731762132a0a940984084a76175a273817321738073914387a14031762132a043a787a3a27381732173a073a072a37153717031 box27686_24_gram2057_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x63b996b898b6b3a6ba86637596a3a673a653a38276326371826186b963b996b8b39898b686b996b898b6967586717621984096b884a798b6967561758173217387a18671762132a0984096b884a798b696756175a273827381732173 box27686_24_gram2057_run32_eq (box27686_24_gram2057_run64_eq))

def box27686_24_gram2057 : Tree 12 := .close 78 0x63b996b898b6b3a6ba86637596a3a673a653a38276326371826186b963b996b8b39898b686b996b898b6967586717621984096b884a798b6967561758173217387a18671762132a0984096b884a798b696756175a2738273817321738073975387a19671867195419731762132a0a940984084a76175a273817321738073914387a14031762132a043a787a3a27381732173a073a072a37153717031
private theorem box27686_24_gram2057_checked : box27686_24_gram2057.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2056_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2057_run (by decide +kernel)

private def box27686_24_gram2058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2056_right.bind (run row27686Orientation.signs 32 0x409884a798b6967587a395a375a3975380a2a3828732826186b996b898b69576967561758671762132a0984096b898b696756175a2738273817321738073975387a186719541762198a084a032a0a94097406175a273817321738073914387a14031762132a084a743a787a3a27381732173a073a072a371537143717031))).map Grid.toRows)
private def box27686_24_gram2058_run0 : Option (Grid 12) := box27686_24_gram2058_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2058_run0_eq : (box27686_24_gram2056_right.bind (run row27686Orientation.signs 32 0x409884a798b6967587a395a375a3975380a2a3828732826186b996b898b69576967561758671762132a0984096b898b696756175a2738273817321738073975387a186719541762198a084a032a0a94097406175a273817321738073914387a14031762132a084a743a787a3a27381732173a073a072a371537143717031)) = box27686_24_gram2058_run0 := by decide +kernel

private def box27686_24_gram2058_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2058_run0.bind (run row27686Orientation.signs 31 0x409884a798b6967587a395a375a3975380a2a3828732826186b996b898b69576967561758671762132a0984096b898b696756175a2738273817321738073))).map Grid.toRows)
private def box27686_24_gram2058_run32 : Option (Grid 12) := box27686_24_gram2058_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2058_run32_eq : (box27686_24_gram2058_run0.bind (run row27686Orientation.signs 31 0x409884a798b6967587a395a375a3975380a2a3828732826186b996b898b69576967561758671762132a0984096b898b696756175a2738273817321738073)) = box27686_24_gram2058_run32 := by decide +kernel

private theorem box27686_24_gram2058_run : box27686_24_gram2056_right.bind (run row27686Orientation.signs 63 0x409884a798b6967587a395a375a3975380a2a3828732826186b996b898b69576967561758671762132a0984096b898b696756175a2738273817321738073975387a186719541762198a084a032a0a94097406175a273817321738073914387a14031762132a084a743a787a3a27381732173a073a072a371537143717031) = box27686_24_gram2058_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x409884a798b6967587a395a375a3975380a2a3828732826186b996b898b69576967561758671762132a0984096b898b696756175a2738273817321738073975387a186719541762198a084a032a0a94097406175a273817321738073914387a14031762132a084a743a787a3a27381732173a073a072a371537143717031 box27686_24_gram2058_run0_eq (box27686_24_gram2058_run32_eq)

def box27686_24_gram2058 : Tree 12 := .close 63 0x409884a798b6967587a395a375a3975380a2a3828732826186b996b898b69576967561758671762132a0984096b898b696756175a2738273817321738073975387a186719541762198a084a032a0a94097406175a273817321738073914387a14031762132a084a743a787a3a27381732173a073a072a371537143717031
private theorem box27686_24_gram2058_checked : box27686_24_gram2058.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2056_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2058_run (by decide +kernel)

def box27686_24_gram2056 : Tree 12 := .split 17 0x6175762161a52173a6537653635232a087a3a2735273a07387a175a154a1a471a371 3 7 (72459287386114) box27686_24_gram2057 box27686_24_gram2058
private theorem box27686_24_gram2056_checked : box27686_24_gram2056.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2055_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2056_run box27686_24_gram2056_left_eq box27686_24_gram2056_right_eq box27686_24_gram2057_checked box27686_24_gram2058_checked

private def box27686_24_gram2059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2055_right.bind (run row27686Orientation.signs 27 0x87a32173a37232a0a273a37232a0a273a37232a0a051503161a5a273a653765363525341403132a0a2735273a073504375a154a1a371))).map Grid.toRows)
private def box27686_24_gram2059_run0 : Option (Grid 12) := box27686_24_gram2059_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2059_run0_eq : (box27686_24_gram2055_right.bind (run row27686Orientation.signs 27 0x87a32173a37232a0a273a37232a0a273a37232a0a051503161a5a273a653765363525341403132a0a2735273a073504375a154a1a371)) = box27686_24_gram2059_run0 := by decide +kernel

private theorem box27686_24_gram2059_run : box27686_24_gram2055_right.bind (run row27686Orientation.signs 27 0x87a32173a37232a0a273a37232a0a273a37232a0a051503161a5a273a653765363525341403132a0a2735273a073504375a154a1a371) = box27686_24_gram2059_run0 :=
  box27686_24_gram2059_run0_eq

private def box27686_24_gram2059_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2059_run0 0 0 3 7 (72459287386114) false).map Grid.toRows)
private def box27686_24_gram2059_left : Option (Grid 12) := box27686_24_gram2059_leftRows.map Grid.ofRows
private theorem box27686_24_gram2059_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2059_run0 0 0 3 7 (72459287386114) false = box27686_24_gram2059_left := by decide +kernel

private def box27686_24_gram2059_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2059_run0 0 0 3 7 (72459287386114) true).map Grid.toRows)
private def box27686_24_gram2059_right : Option (Grid 12) := box27686_24_gram2059_rightRows.map Grid.ofRows
private theorem box27686_24_gram2059_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2059_run0 0 0 3 7 (72459287386114) true = box27686_24_gram2059_right := by decide +kernel

private def box27686_24_gram2060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2059_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675975363719541973186217621984084a782a721a7617587a382a380a3a273827381732173a07380739143a37287a14031762132a043a721a7617587a3a27381732173a073a07287a1a371537170317621))).map Grid.toRows)
private def box27686_24_gram2060_run0 : Option (Grid 12) := box27686_24_gram2060_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2060_run0_eq : (box27686_24_gram2059_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675975363719541973186217621984084a782a721a7617587a382a380a3a273827381732173a07380739143a37287a14031762132a043a721a7617587a3a27381732173a073a07287a1a371537170317621)) = box27686_24_gram2060_run0 := by decide +kernel

private def box27686_24_gram2060_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2060_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b69675975363719541973186217621984084a7))).map Grid.toRows)
private def box27686_24_gram2060_run32 : Option (Grid 12) := box27686_24_gram2060_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2060_run32_eq : (box27686_24_gram2060_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b69675975363719541973186217621984084a7)) = box27686_24_gram2060_run32 := by decide +kernel

private theorem box27686_24_gram2060_run : box27686_24_gram2059_left.bind (run row27686Orientation.signs 45 0x63b996b8b39898b69675975363719541973186217621984084a782a721a7617587a382a380a3a273827381732173a07380739143a37287a14031762132a043a721a7617587a3a27381732173a073a07287a1a371537170317621) = box27686_24_gram2060_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x63b996b8b39898b69675975363719541973186217621984084a782a721a7617587a382a380a3a273827381732173a07380739143a37287a14031762132a043a721a7617587a3a27381732173a073a07287a1a371537170317621 box27686_24_gram2060_run0_eq (box27686_24_gram2060_run32_eq)

def box27686_24_gram2060 : Tree 12 := .close 45 0x63b996b8b39898b69675975363719541973186217621984084a782a721a7617587a382a380a3a273827381732173a07380739143a37287a14031762132a043a721a7617587a3a27381732173a073a07287a1a371537170317621
private theorem box27686_24_gram2060_checked : box27686_24_gram2060.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2059_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2060_run (by decide +kernel)

private def box27686_24_gram2061_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2059_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375975395438671954153417621984097402130321084a743a732a721a7617587a380a3a27381732173a073a37287a1a3715371437170317621))).map Grid.toRows)
private def box27686_24_gram2061_run0 : Option (Grid 12) := box27686_24_gram2061_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2061_run0_eq : (box27686_24_gram2059_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375975395438671954153417621984097402130321084a743a732a721a7617587a380a3a27381732173a073a37287a1a3715371437170317621)) = box27686_24_gram2061_run0 := by decide +kernel

private def box27686_24_gram2061_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2061_run0.bind (run row27686Orientation.signs 2 0x63b996b8))).map Grid.toRows)
private def box27686_24_gram2061_run32 : Option (Grid 12) := box27686_24_gram2061_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2061_run32_eq : (box27686_24_gram2061_run0.bind (run row27686Orientation.signs 2 0x63b996b8)) = box27686_24_gram2061_run32 := by decide +kernel

private theorem box27686_24_gram2061_run : box27686_24_gram2059_right.bind (run row27686Orientation.signs 34 0x63b996b8b39898b696756375975395438671954153417621984097402130321084a743a732a721a7617587a380a3a27381732173a073a37287a1a3715371437170317621) = box27686_24_gram2061_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x63b996b8b39898b696756375975395438671954153417621984097402130321084a743a732a721a7617587a380a3a27381732173a073a37287a1a3715371437170317621 box27686_24_gram2061_run0_eq (box27686_24_gram2061_run32_eq)

def box27686_24_gram2061 : Tree 12 := .close 34 0x63b996b8b39898b696756375975395438671954153417621984097402130321084a743a732a721a7617587a380a3a27381732173a073a37287a1a3715371437170317621
private theorem box27686_24_gram2061_checked : box27686_24_gram2061.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2059_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2061_run (by decide +kernel)

def box27686_24_gram2059 : Tree 12 := .split 27 0x87a32173a37232a0a273a37232a0a273a37232a0a051503161a5a273a653765363525341403132a0a2735273a073504375a154a1a371 3 7 (72459287386114) box27686_24_gram2060 box27686_24_gram2061
private theorem box27686_24_gram2059_checked : box27686_24_gram2059.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2055_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2059_run box27686_24_gram2059_left_eq box27686_24_gram2059_right_eq box27686_24_gram2060_checked box27686_24_gram2061_checked

def box27686_24_gram2055 : Tree 12 := .split 11 0x53713270632032102173a072607275a1547143717031 1 10 (128860601135484) box27686_24_gram2056 box27686_24_gram2059
private theorem box27686_24_gram2055_checked : box27686_24_gram2055.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2047_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2055_run box27686_24_gram2055_left_eq box27686_24_gram2055_right_eq box27686_24_gram2056_checked box27686_24_gram2059_checked

def box27686_24_gram2047 : Tree 12 := .split 2 0x43a7a371 1 7 (-37951765890128) box27686_24_gram2048 box27686_24_gram2055
theorem box27686_24_gram2047_checked : box27686_24_gram2047.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2046_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2047_run box27686_24_gram2047_left_eq box27686_24_gram2047_right_eq box27686_24_gram2048_checked box27686_24_gram2055_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
