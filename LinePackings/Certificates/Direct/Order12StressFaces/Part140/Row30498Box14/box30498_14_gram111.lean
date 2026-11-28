module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box14.Bounds

/-! # Gram checks for row 30498 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_14_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram99_right.bind (run row30498Orientation.signs 9 0x5471712070a2a082215050a865a775a250a2))).map Grid.toRows)
private def box30498_14_gram111_run0 : Option (Grid 12) := box30498_14_gram111_run0Rows.map Grid.ofRows
private theorem box30498_14_gram111_run0_eq : (box30498_14_gram99_right.bind (run row30498Orientation.signs 9 0x5471712070a2a082215050a865a775a250a2)) = box30498_14_gram111_run0 := by decide +kernel

private theorem box30498_14_gram111_run : box30498_14_gram99_right.bind (run row30498Orientation.signs 9 0x5471712070a2a082215050a865a775a250a2) = box30498_14_gram111_run0 :=
  box30498_14_gram111_run0_eq

private def box30498_14_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram111_run0 0 0 2 10 (-88248378702521) false).map Grid.toRows)
private def box30498_14_gram111_left : Option (Grid 12) := box30498_14_gram111_leftRows.map Grid.ofRows
private theorem box30498_14_gram111_left_eq : splitChild? row30498Orientation.signs box30498_14_gram111_run0 0 0 2 10 (-88248378702521) false = box30498_14_gram111_left := by decide +kernel

private def box30498_14_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram111_run0 0 0 2 10 (-88248378702521) true).map Grid.toRows)
private def box30498_14_gram111_right : Option (Grid 12) := box30498_14_gram111_rightRows.map Grid.ofRows
private theorem box30498_14_gram111_right_eq : splitChild? row30498Orientation.signs box30498_14_gram111_run0 0 0 2 10 (-88248378702521) true = box30498_14_gram111_right := by decide +kernel

private def box30498_14_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram111_left.bind (run row30498Orientation.signs 8 0x54a2607242a6b2a5647576a265a2a072))).map Grid.toRows)
private def box30498_14_gram112_run0 : Option (Grid 12) := box30498_14_gram112_run0Rows.map Grid.ofRows
private theorem box30498_14_gram112_run0_eq : (box30498_14_gram111_left.bind (run row30498Orientation.signs 8 0x54a2607242a6b2a5647576a265a2a072)) = box30498_14_gram112_run0 := by decide +kernel

private theorem box30498_14_gram112_run : box30498_14_gram111_left.bind (run row30498Orientation.signs 8 0x54a2607242a6b2a5647576a265a2a072) = box30498_14_gram112_run0 :=
  box30498_14_gram112_run0_eq

private def box30498_14_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram112_run0 0 0 5 10 (92208301528021) false).map Grid.toRows)
private def box30498_14_gram112_left : Option (Grid 12) := box30498_14_gram112_leftRows.map Grid.ofRows
private theorem box30498_14_gram112_left_eq : splitChild? row30498Orientation.signs box30498_14_gram112_run0 0 0 5 10 (92208301528021) false = box30498_14_gram112_left := by decide +kernel

private def box30498_14_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram112_run0 0 0 5 10 (92208301528021) true).map Grid.toRows)
private def box30498_14_gram112_right : Option (Grid 12) := box30498_14_gram112_rightRows.map Grid.ofRows
private theorem box30498_14_gram112_right_eq : splitChild? row30498Orientation.signs box30498_14_gram112_run0 0 0 5 10 (92208301528021) true = box30498_14_gram112_right := by decide +kernel

private def box30498_14_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram112_left.bind (run row30498Orientation.signs 32 0x92ba92a784a542a521a5a175a9545471712021a5a175712021a5a175712092ba21a5a175a1b0712021a5a175b052a1b02150712095b770a250a2a082ba62b762b0522150b7a582a5a975b26575a265a250a2))).map Grid.toRows)
private def box30498_14_gram113_run0 : Option (Grid 12) := box30498_14_gram113_run0Rows.map Grid.ofRows
private theorem box30498_14_gram113_run0_eq : (box30498_14_gram112_left.bind (run row30498Orientation.signs 32 0x92ba92a784a542a521a5a175a9545471712021a5a175712021a5a175712092ba21a5a175a1b0712021a5a175b052a1b02150712095b770a250a2a082ba62b762b0522150b7a582a5a975b26575a265a250a2)) = box30498_14_gram113_run0 := by decide +kernel

private def box30498_14_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram113_run0.bind (run row30498Orientation.signs 9 0x92ba92a784a542a521a5a175a95454717120))).map Grid.toRows)
private def box30498_14_gram113_run32 : Option (Grid 12) := box30498_14_gram113_run32Rows.map Grid.ofRows
private theorem box30498_14_gram113_run32_eq : (box30498_14_gram113_run0.bind (run row30498Orientation.signs 9 0x92ba92a784a542a521a5a175a95454717120)) = box30498_14_gram113_run32 := by decide +kernel

private theorem box30498_14_gram113_run : box30498_14_gram112_left.bind (run row30498Orientation.signs 41 0x92ba92a784a542a521a5a175a9545471712021a5a175712021a5a175712092ba21a5a175a1b0712021a5a175b052a1b02150712095b770a250a2a082ba62b762b0522150b7a582a5a975b26575a265a250a2) = box30498_14_gram113_run32 :=
  run_from_eq row30498Orientation.signs 32 9 0x92ba92a784a542a521a5a175a9545471712021a5a175712021a5a175712092ba21a5a175a1b0712021a5a175b052a1b02150712095b770a250a2a082ba62b762b0522150b7a582a5a975b26575a265a250a2 box30498_14_gram113_run0_eq (box30498_14_gram113_run32_eq)

private def box30498_14_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram113_run32 0 0 2 10 (-90951561268149) false).map Grid.toRows)
private def box30498_14_gram113_left : Option (Grid 12) := box30498_14_gram113_leftRows.map Grid.ofRows
private theorem box30498_14_gram113_left_eq : splitChild? row30498Orientation.signs box30498_14_gram113_run32 0 0 2 10 (-90951561268149) false = box30498_14_gram113_left := by decide +kernel

private def box30498_14_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram113_run32 0 0 2 10 (-90951561268149) true).map Grid.toRows)
private def box30498_14_gram113_right : Option (Grid 12) := box30498_14_gram113_rightRows.map Grid.ofRows
private theorem box30498_14_gram113_right_eq : splitChild? row30498Orientation.signs box30498_14_gram113_run32 0 0 2 10 (-90951561268149) true = box30498_14_gram113_right := by decide +kernel

private def box30498_14_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram113_left.bind (run row30498Orientation.signs 32 0x504154a995b740a697a5b795a9759574a954978387a260826072b762984254714051712092ba95b792a742a684a574a582a542a521a5ba75a175b765b265a95476a275a265a254a270a250a2a082a072))).map Grid.toRows)
private def box30498_14_gram114_run0 : Option (Grid 12) := box30498_14_gram114_run0Rows.map Grid.ofRows
private theorem box30498_14_gram114_run0_eq : (box30498_14_gram113_left.bind (run row30498Orientation.signs 32 0x504154a995b740a697a5b795a9759574a954978387a260826072b762984254714051712092ba95b792a742a684a574a582a542a521a5ba75a175b765b265a95476a275a265a254a270a250a2a082a072)) = box30498_14_gram114_run0 := by decide +kernel

private def box30498_14_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram114_run0.bind (run row30498Orientation.signs 8 0x504154a995b740a697a5b795a9759574))).map Grid.toRows)
private def box30498_14_gram114_run32 : Option (Grid 12) := box30498_14_gram114_run32Rows.map Grid.ofRows
private theorem box30498_14_gram114_run32_eq : (box30498_14_gram114_run0.bind (run row30498Orientation.signs 8 0x504154a995b740a697a5b795a9759574)) = box30498_14_gram114_run32 := by decide +kernel

private theorem box30498_14_gram114_run : box30498_14_gram113_left.bind (run row30498Orientation.signs 40 0x504154a995b740a697a5b795a9759574a954978387a260826072b762984254714051712092ba95b792a742a684a574a582a542a521a5ba75a175b765b265a95476a275a265a254a270a250a2a082a072) = box30498_14_gram114_run32 :=
  run_from_eq row30498Orientation.signs 32 8 0x504154a995b740a697a5b795a9759574a954978387a260826072b762984254714051712092ba95b792a742a684a574a582a542a521a5ba75a175b765b265a95476a275a265a254a270a250a2a082a072 box30498_14_gram114_run0_eq (box30498_14_gram114_run32_eq)

def box30498_14_gram114 : Tree 12 := .close 40 0x504154a995b740a697a5b795a9759574a954978387a260826072b762984254714051712092ba95b792a742a684a574a582a542a521a5ba75a175b765b265a95476a275a265a254a270a250a2a082a072
private theorem box30498_14_gram114_checked : box30498_14_gram114.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram113_left = true :=
  Tree.checkToFrom_close_eq box30498_14_gram114_run (by decide +kernel)

private def box30498_14_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram113_right.bind (run row30498Orientation.signs 32 0xa054547140515041712074ba40bab7a954a995b7b49740a697a574a571a521a5a975a175a1b49574a954978387a264a2b0a2ba62b76298425471712092ba95b754b792a7b49742a674a582a521a5b475b175a175b765b265a954978387a276a275a265a284a254a270a250a2a072984254717120))).map Grid.toRows)
private def box30498_14_gram115_run0 : Option (Grid 12) := box30498_14_gram115_run0Rows.map Grid.ofRows
private theorem box30498_14_gram115_run0_eq : (box30498_14_gram113_right.bind (run row30498Orientation.signs 32 0xa054547140515041712074ba40bab7a954a995b7b49740a697a574a571a521a5a975a175a1b49574a954978387a264a2b0a2ba62b76298425471712092ba95b754b792a7b49742a674a582a521a5b475b175a175b765b265a954978387a276a275a265a284a254a270a250a2a072984254717120)) = box30498_14_gram115_run0 := by decide +kernel

private def box30498_14_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram115_run0.bind (run row30498Orientation.signs 26 0xa054547140515041712074ba40bab7a954a995b7b49740a697a574a571a521a5a975a175a1b49574a954978387a264a2b0a2ba62))).map Grid.toRows)
private def box30498_14_gram115_run32 : Option (Grid 12) := box30498_14_gram115_run32Rows.map Grid.ofRows
private theorem box30498_14_gram115_run32_eq : (box30498_14_gram115_run0.bind (run row30498Orientation.signs 26 0xa054547140515041712074ba40bab7a954a995b7b49740a697a574a571a521a5a975a175a1b49574a954978387a264a2b0a2ba62)) = box30498_14_gram115_run32 := by decide +kernel

private theorem box30498_14_gram115_run : box30498_14_gram113_right.bind (run row30498Orientation.signs 58 0xa054547140515041712074ba40bab7a954a995b7b49740a697a574a571a521a5a975a175a1b49574a954978387a264a2b0a2ba62b76298425471712092ba95b754b792a7b49742a674a582a521a5b475b175a175b765b265a954978387a276a275a265a284a254a270a250a2a072984254717120) = box30498_14_gram115_run32 :=
  run_from_eq row30498Orientation.signs 32 26 0xa054547140515041712074ba40bab7a954a995b7b49740a697a574a571a521a5a975a175a1b49574a954978387a264a2b0a2ba62b76298425471712092ba95b754b792a7b49742a674a582a521a5b475b175a175b765b265a954978387a276a275a265a284a254a270a250a2a072984254717120 box30498_14_gram115_run0_eq (box30498_14_gram115_run32_eq)

def box30498_14_gram115 : Tree 12 := .close 58 0xa054547140515041712074ba40bab7a954a995b7b49740a697a574a571a521a5a975a175a1b49574a954978387a264a2b0a2ba62b76298425471712092ba95b754b792a7b49742a674a582a521a5b475b175a175b765b265a954978387a276a275a265a284a254a270a250a2a072984254717120
private theorem box30498_14_gram115_checked : box30498_14_gram115.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram113_right = true :=
  Tree.checkToFrom_close_eq box30498_14_gram115_run (by decide +kernel)

def box30498_14_gram113 : Tree 12 := .split 41 0x92ba92a784a542a521a5a175a9545471712021a5a175712021a5a175712092ba21a5a175a1b0712021a5a175b052a1b02150712095b770a250a2a082ba62b762b0522150b7a582a5a975b26575a265a250a2 2 10 (-90951561268149) box30498_14_gram114 box30498_14_gram115
private theorem box30498_14_gram113_checked : box30498_14_gram113.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram112_left = true :=
  Tree.checkToFrom_split_eq box30498_14_gram113_run box30498_14_gram113_left_eq box30498_14_gram113_right_eq box30498_14_gram114_checked box30498_14_gram115_checked

private def box30498_14_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram112_right.bind (run row30498Orientation.signs 32 0x92ba84a521a59274a9545471a1b0712042a521a5b1755471a1b071b0712021a5b175a1b0712021a5b175a175712021a5a1b0b175ba60712092ba95b770a2a0826082ba62b762b052215050a8b7a5b2a582a5a975b26575a265a254a250a2))).map Grid.toRows)
private def box30498_14_gram116_run0 : Option (Grid 12) := box30498_14_gram116_run0Rows.map Grid.ofRows
private theorem box30498_14_gram116_run0_eq : (box30498_14_gram112_right.bind (run row30498Orientation.signs 32 0x92ba84a521a59274a9545471a1b0712042a521a5b1755471a1b071b0712021a5b175a1b0712021a5b175a175712021a5a1b0b175ba60712092ba95b770a2a0826082ba62b762b052215050a8b7a5b2a582a5a975b26575a265a254a250a2)) = box30498_14_gram116_run0 := by decide +kernel

private def box30498_14_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram116_run0.bind (run row30498Orientation.signs 15 0x92ba84a521a59274a9545471a1b0712042a521a5b1755471a1b071b07120))).map Grid.toRows)
private def box30498_14_gram116_run32 : Option (Grid 12) := box30498_14_gram116_run32Rows.map Grid.ofRows
private theorem box30498_14_gram116_run32_eq : (box30498_14_gram116_run0.bind (run row30498Orientation.signs 15 0x92ba84a521a59274a9545471a1b0712042a521a5b1755471a1b071b07120)) = box30498_14_gram116_run32 := by decide +kernel

private theorem box30498_14_gram116_run : box30498_14_gram112_right.bind (run row30498Orientation.signs 47 0x92ba84a521a59274a9545471a1b0712042a521a5b1755471a1b071b0712021a5b175a1b0712021a5b175a175712021a5a1b0b175ba60712092ba95b770a2a0826082ba62b762b052215050a8b7a5b2a582a5a975b26575a265a254a250a2) = box30498_14_gram116_run32 :=
  run_from_eq row30498Orientation.signs 32 15 0x92ba84a521a59274a9545471a1b0712042a521a5b1755471a1b071b0712021a5b175a1b0712021a5b175a175712021a5a1b0b175ba60712092ba95b770a2a0826082ba62b762b052215050a8b7a5b2a582a5a975b26575a265a254a250a2 box30498_14_gram116_run0_eq (box30498_14_gram116_run32_eq)

private def box30498_14_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram116_run32 0 0 2 10 (-90951561268149) false).map Grid.toRows)
private def box30498_14_gram116_left : Option (Grid 12) := box30498_14_gram116_leftRows.map Grid.ofRows
private theorem box30498_14_gram116_left_eq : splitChild? row30498Orientation.signs box30498_14_gram116_run32 0 0 2 10 (-90951561268149) false = box30498_14_gram116_left := by decide +kernel

private def box30498_14_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram116_run32 0 0 2 10 (-90951561268149) true).map Grid.toRows)
private def box30498_14_gram116_right : Option (Grid 12) := box30498_14_gram116_rightRows.map Grid.ofRows
private theorem box30498_14_gram116_right_eq : splitChild? row30498Orientation.signs box30498_14_gram116_run32 0 0 2 10 (-90951561268149) true = box30498_14_gram116_right := by decide +kernel

private def box30498_14_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram116_left.bind (run row30498Orientation.signs 32 0x9754978374a2984284a042a0541092ba95b792a740a69783807387a26072b7626052a94298424051504192ba42a640a684a582a542a5b26576a275a265a264a254a250a2a082a072))).map Grid.toRows)
private def box30498_14_gram117_run0 : Option (Grid 12) := box30498_14_gram117_run0Rows.map Grid.ofRows
private theorem box30498_14_gram117_run0_eq : (box30498_14_gram116_left.bind (run row30498Orientation.signs 32 0x9754978374a2984284a042a0541092ba95b792a740a69783807387a26072b7626052a94298424051504192ba42a640a684a582a542a5b26576a275a265a264a254a250a2a082a072)) = box30498_14_gram117_run0 := by decide +kernel

private def box30498_14_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram117_run0.bind (run row30498Orientation.signs 4 0x9754978374a29842))).map Grid.toRows)
private def box30498_14_gram117_run32 : Option (Grid 12) := box30498_14_gram117_run32Rows.map Grid.ofRows
private theorem box30498_14_gram117_run32_eq : (box30498_14_gram117_run0.bind (run row30498Orientation.signs 4 0x9754978374a29842)) = box30498_14_gram117_run32 := by decide +kernel

private theorem box30498_14_gram117_run : box30498_14_gram116_left.bind (run row30498Orientation.signs 36 0x9754978374a2984284a042a0541092ba95b792a740a69783807387a26072b7626052a94298424051504192ba42a640a684a582a542a5b26576a275a265a264a254a250a2a082a072) = box30498_14_gram117_run32 :=
  run_from_eq row30498Orientation.signs 32 4 0x9754978374a2984284a042a0541092ba95b792a740a69783807387a26072b7626052a94298424051504192ba42a640a684a582a542a5b26576a275a265a264a254a250a2a082a072 box30498_14_gram117_run0_eq (box30498_14_gram117_run32_eq)

def box30498_14_gram117 : Tree 12 := .close 36 0x9754978374a2984284a042a0541092ba95b792a740a69783807387a26072b7626052a94298424051504192ba42a640a684a582a542a5b26576a275a265a264a254a250a2a082a072
private theorem box30498_14_gram117_checked : box30498_14_gram117.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram116_left = true :=
  Tree.checkToFrom_close_eq box30498_14_gram117_run (by decide +kernel)

private def box30498_14_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram116_right.bind (run row30498Orientation.signs 32 0x54b754a7b49774a5b7957495b475b794957497839842547171b0712092ba95b754b792a7b49784a574a542a521a5a975b475a954978387a254a2b0a270a2a082ba6298425471a1b071b0712092ba95b742a684a582a542a521a5ba75b175a175b765b265b0659274a954978387a276a275a265a254a2b0a270a250a2a072984254717120))).map Grid.toRows)
private def box30498_14_gram118_run0 : Option (Grid 12) := box30498_14_gram118_run0Rows.map Grid.ofRows
private theorem box30498_14_gram118_run0_eq : (box30498_14_gram116_right.bind (run row30498Orientation.signs 32 0x54b754a7b49774a5b7957495b475b794957497839842547171b0712092ba95b754b792a7b49784a574a542a521a5a975b475a954978387a254a2b0a270a2a082ba6298425471a1b071b0712092ba95b742a684a582a542a521a5ba75b175a175b765b265b0659274a954978387a276a275a265a254a2b0a270a250a2a072984254717120)) = box30498_14_gram118_run0 := by decide +kernel

private def box30498_14_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram118_run0.bind (run row30498Orientation.signs 32 0x54b754a7b49774a5b7957495b475b794957497839842547171b0712092ba95b754b792a7b49784a574a542a521a5a975b475a954978387a254a2b0a270a2a082ba629842))).map Grid.toRows)
private def box30498_14_gram118_run32 : Option (Grid 12) := box30498_14_gram118_run32Rows.map Grid.ofRows
private theorem box30498_14_gram118_run32_eq : (box30498_14_gram118_run0.bind (run row30498Orientation.signs 32 0x54b754a7b49774a5b7957495b475b794957497839842547171b0712092ba95b754b792a7b49784a574a542a521a5a975b475a954978387a254a2b0a270a2a082ba629842)) = box30498_14_gram118_run32 := by decide +kernel

private def box30498_14_gram118_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram118_run32.bind (run row30498Orientation.signs 2 0x54b754a7))).map Grid.toRows)
private def box30498_14_gram118_run64 : Option (Grid 12) := box30498_14_gram118_run64Rows.map Grid.ofRows
private theorem box30498_14_gram118_run64_eq : (box30498_14_gram118_run32.bind (run row30498Orientation.signs 2 0x54b754a7)) = box30498_14_gram118_run64 := by decide +kernel

private theorem box30498_14_gram118_run : box30498_14_gram116_right.bind (run row30498Orientation.signs 66 0x54b754a7b49774a5b7957495b475b794957497839842547171b0712092ba95b754b792a7b49784a574a542a521a5a975b475a954978387a254a2b0a270a2a082ba6298425471a1b071b0712092ba95b742a684a582a542a521a5ba75b175a175b765b265b0659274a954978387a276a275a265a254a2b0a270a250a2a072984254717120) = box30498_14_gram118_run64 :=
  run_from_eq row30498Orientation.signs 32 34 0x54b754a7b49774a5b7957495b475b794957497839842547171b0712092ba95b754b792a7b49784a574a542a521a5a975b475a954978387a254a2b0a270a2a082ba6298425471a1b071b0712092ba95b742a684a582a542a521a5ba75b175a175b765b265b0659274a954978387a276a275a265a254a2b0a270a250a2a072984254717120 box30498_14_gram118_run0_eq (run_from_eq row30498Orientation.signs 32 2 0x54b754a7b49774a5b7957495b475b794957497839842547171b0712092ba95b754b792a7b49784a574a542a521a5a975b475a954978387a254a2b0a270a2a082ba629842 box30498_14_gram118_run32_eq (box30498_14_gram118_run64_eq))

def box30498_14_gram118 : Tree 12 := .close 66 0x54b754a7b49774a5b7957495b475b794957497839842547171b0712092ba95b754b792a7b49784a574a542a521a5a975b475a954978387a254a2b0a270a2a082ba6298425471a1b071b0712092ba95b742a684a582a542a521a5ba75b175a175b765b265b0659274a954978387a276a275a265a254a2b0a270a250a2a072984254717120
private theorem box30498_14_gram118_checked : box30498_14_gram118.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram116_right = true :=
  Tree.checkToFrom_close_eq box30498_14_gram118_run (by decide +kernel)

def box30498_14_gram116 : Tree 12 := .split 47 0x92ba84a521a59274a9545471a1b0712042a521a5b1755471a1b071b0712021a5b175a1b0712021a5b175a175712021a5a1b0b175ba60712092ba95b770a2a0826082ba62b762b052215050a8b7a5b2a582a5a975b26575a265a254a250a2 2 10 (-90951561268149) box30498_14_gram117 box30498_14_gram118
private theorem box30498_14_gram116_checked : box30498_14_gram116.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram112_right = true :=
  Tree.checkToFrom_split_eq box30498_14_gram116_run box30498_14_gram116_left_eq box30498_14_gram116_right_eq box30498_14_gram117_checked box30498_14_gram118_checked

def box30498_14_gram112 : Tree 12 := .split 8 0x54a2607242a6b2a5647576a265a2a072 5 10 (92208301528021) box30498_14_gram113 box30498_14_gram116
private theorem box30498_14_gram112_checked : box30498_14_gram112.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram111_left = true :=
  Tree.checkToFrom_split_eq box30498_14_gram112_run box30498_14_gram112_left_eq box30498_14_gram112_right_eq box30498_14_gram113_checked box30498_14_gram116_checked

private def box30498_14_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram111_right.bind (run row30498Orientation.signs 7 0xa08242a682a5647576a265a2a072))).map Grid.toRows)
private def box30498_14_gram119_run0 : Option (Grid 12) := box30498_14_gram119_run0Rows.map Grid.ofRows
private theorem box30498_14_gram119_run0_eq : (box30498_14_gram111_right.bind (run row30498Orientation.signs 7 0xa08242a682a5647576a265a2a072)) = box30498_14_gram119_run0 := by decide +kernel

private theorem box30498_14_gram119_run : box30498_14_gram111_right.bind (run row30498Orientation.signs 7 0xa08242a682a5647576a265a2a072) = box30498_14_gram119_run0 :=
  box30498_14_gram119_run0_eq

private def box30498_14_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram119_run0 0 0 5 10 (92208301528021) false).map Grid.toRows)
private def box30498_14_gram119_left : Option (Grid 12) := box30498_14_gram119_leftRows.map Grid.ofRows
private theorem box30498_14_gram119_left_eq : splitChild? row30498Orientation.signs box30498_14_gram119_run0 0 0 5 10 (92208301528021) false = box30498_14_gram119_left := by decide +kernel

private def box30498_14_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram119_run0 0 0 5 10 (92208301528021) true).map Grid.toRows)
private def box30498_14_gram119_right : Option (Grid 12) := box30498_14_gram119_rightRows.map Grid.ofRows
private theorem box30498_14_gram119_right_eq : splitChild? row30498Orientation.signs box30498_14_gram119_run0 0 0 5 10 (92208301528021) true = box30498_14_gram119_right := by decide +kernel

private def box30498_14_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram119_left.bind (run row30498Orientation.signs 32 0x21a5a175712021a5a175712021a5a175712021a5a175712021a5a175712021a5a175712021a5a175a1b0712021a5a175b0a27120ba7570a2a082b762215082a5b26575a265a250a2))).map Grid.toRows)
private def box30498_14_gram120_run0 : Option (Grid 12) := box30498_14_gram120_run0Rows.map Grid.ofRows
private theorem box30498_14_gram120_run0_eq : (box30498_14_gram119_left.bind (run row30498Orientation.signs 32 0x21a5a175712021a5a175712021a5a175712021a5a175712021a5a175712021a5a175712021a5a175a1b0712021a5a175b0a27120ba7570a2a082b762215082a5b26575a265a250a2)) = box30498_14_gram120_run0 := by decide +kernel

private def box30498_14_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram120_run0.bind (run row30498Orientation.signs 4 0x21a5a175712021a5))).map Grid.toRows)
private def box30498_14_gram120_run32 : Option (Grid 12) := box30498_14_gram120_run32Rows.map Grid.ofRows
private theorem box30498_14_gram120_run32_eq : (box30498_14_gram120_run0.bind (run row30498Orientation.signs 4 0x21a5a175712021a5)) = box30498_14_gram120_run32 := by decide +kernel

private theorem box30498_14_gram120_run : box30498_14_gram119_left.bind (run row30498Orientation.signs 36 0x21a5a175712021a5a175712021a5a175712021a5a175712021a5a175712021a5a175712021a5a175a1b0712021a5a175b0a27120ba7570a2a082b762215082a5b26575a265a250a2) = box30498_14_gram120_run32 :=
  run_from_eq row30498Orientation.signs 32 4 0x21a5a175712021a5a175712021a5a175712021a5a175712021a5a175712021a5a175712021a5a175a1b0712021a5a175b0a27120ba7570a2a082b762215082a5b26575a265a250a2 box30498_14_gram120_run0_eq (box30498_14_gram120_run32_eq)

private def box30498_14_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram120_run32 0 0 2 10 (-85545196136893) false).map Grid.toRows)
private def box30498_14_gram120_left : Option (Grid 12) := box30498_14_gram120_leftRows.map Grid.ofRows
private theorem box30498_14_gram120_left_eq : splitChild? row30498Orientation.signs box30498_14_gram120_run32 0 0 2 10 (-85545196136893) false = box30498_14_gram120_left := by decide +kernel

private def box30498_14_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram120_run32 0 0 2 10 (-85545196136893) true).map Grid.toRows)
private def box30498_14_gram120_right : Option (Grid 12) := box30498_14_gram120_rightRows.map Grid.ofRows
private theorem box30498_14_gram120_right_eq : splitChild? row30498Orientation.signs box30498_14_gram120_run32 0 0 2 10 (-85545196136893) true = box30498_14_gram120_right := by decide +kernel

private def box30498_14_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram120_left.bind (run row30498Orientation.signs 32 0xa054547140515041712040ba54b7b49774a571a521a57495b475a175a19495749783b0a270a250a2a082984254714051712092ba95b792a7549797a584a574a592a542a521a5a975a1759175a954807387a270a2a082ba62b7625471a1b0712095b754b7b49742a674a582a521a5a975b475a175b765b265807387a276a275a265a2b0a270a2a082a072ba6254717120))).map Grid.toRows)
private def box30498_14_gram121_run0 : Option (Grid 12) := box30498_14_gram121_run0Rows.map Grid.ofRows
private theorem box30498_14_gram121_run0_eq : (box30498_14_gram120_left.bind (run row30498Orientation.signs 32 0xa054547140515041712040ba54b7b49774a571a521a57495b475a175a19495749783b0a270a250a2a082984254714051712092ba95b792a7549797a584a574a592a542a521a5a975a1759175a954807387a270a2a082ba62b7625471a1b0712095b754b7b49742a674a582a521a5a975b475a175b765b265807387a276a275a265a2b0a270a2a082a072ba6254717120)) = box30498_14_gram121_run0 := by decide +kernel

private def box30498_14_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram121_run0.bind (run row30498Orientation.signs 32 0xa054547140515041712040ba54b7b49774a571a521a57495b475a175a19495749783b0a270a250a2a082984254714051712092ba95b792a7549797a584a574a592a542a521a5a975a1759175a9548073))).map Grid.toRows)
private def box30498_14_gram121_run32 : Option (Grid 12) := box30498_14_gram121_run32Rows.map Grid.ofRows
private theorem box30498_14_gram121_run32_eq : (box30498_14_gram121_run0.bind (run row30498Orientation.signs 32 0xa054547140515041712040ba54b7b49774a571a521a57495b475a175a19495749783b0a270a250a2a082984254714051712092ba95b792a7549797a584a574a592a542a521a5a975a1759175a9548073)) = box30498_14_gram121_run32 := by decide +kernel

private def box30498_14_gram121_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram121_run32.bind (run row30498Orientation.signs 8 0xa054547140515041712040ba54b7b497))).map Grid.toRows)
private def box30498_14_gram121_run64 : Option (Grid 12) := box30498_14_gram121_run64Rows.map Grid.ofRows
private theorem box30498_14_gram121_run64_eq : (box30498_14_gram121_run32.bind (run row30498Orientation.signs 8 0xa054547140515041712040ba54b7b497)) = box30498_14_gram121_run64 := by decide +kernel

private theorem box30498_14_gram121_run : box30498_14_gram120_left.bind (run row30498Orientation.signs 72 0xa054547140515041712040ba54b7b49774a571a521a57495b475a175a19495749783b0a270a250a2a082984254714051712092ba95b792a7549797a584a574a592a542a521a5a975a1759175a954807387a270a2a082ba62b7625471a1b0712095b754b7b49742a674a582a521a5a975b475a175b765b265807387a276a275a265a2b0a270a2a082a072ba6254717120) = box30498_14_gram121_run64 :=
  run_from_eq row30498Orientation.signs 32 40 0xa054547140515041712040ba54b7b49774a571a521a57495b475a175a19495749783b0a270a250a2a082984254714051712092ba95b792a7549797a584a574a592a542a521a5a975a1759175a954807387a270a2a082ba62b7625471a1b0712095b754b7b49742a674a582a521a5a975b475a175b765b265807387a276a275a265a2b0a270a2a082a072ba6254717120 box30498_14_gram121_run0_eq (run_from_eq row30498Orientation.signs 32 8 0xa054547140515041712040ba54b7b49774a571a521a57495b475a175a19495749783b0a270a250a2a082984254714051712092ba95b792a7549797a584a574a592a542a521a5a975a1759175a9548073 box30498_14_gram121_run32_eq (box30498_14_gram121_run64_eq))

def box30498_14_gram121 : Tree 12 := .close 72 0xa054547140515041712040ba54b7b49774a571a521a57495b475a175a19495749783b0a270a250a2a082984254714051712092ba95b792a7549797a584a574a592a542a521a5a975a1759175a954807387a270a2a082ba62b7625471a1b0712095b754b7b49742a674a582a521a5a975b475a175b765b265807387a276a275a265a2b0a270a2a082a072ba6254717120
private theorem box30498_14_gram121_checked : box30498_14_gram121.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram120_left = true :=
  Tree.checkToFrom_close_eq box30498_14_gram121_run (by decide +kernel)

private def box30498_14_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram120_right.bind (run row30498Orientation.signs 32 0x504140ba54b7ba97b49774a540a5b7957495b4759574a9549783b0a250a2a08298425471712095b792a7549797a584a574a542a571a521a5a175a194a9549783807370a2a08298425471712092ba95b7549792b684a574a542a521a5a9759675a1759175a954807387a270a2a082ba62b7625471a1b0712095b754b7b49742a674a582a521a5a975b475a175b765b265807387a276a275a265a2b0a270a2a072ba6254717120))).map Grid.toRows)
private def box30498_14_gram122_run0 : Option (Grid 12) := box30498_14_gram122_run0Rows.map Grid.ofRows
private theorem box30498_14_gram122_run0_eq : (box30498_14_gram120_right.bind (run row30498Orientation.signs 32 0x504140ba54b7ba97b49774a540a5b7957495b4759574a9549783b0a250a2a08298425471712095b792a7549797a584a574a542a571a521a5a175a194a9549783807370a2a08298425471712092ba95b7549792b684a574a542a521a5a9759675a1759175a954807387a270a2a082ba62b7625471a1b0712095b754b7b49742a674a582a521a5a975b475a175b765b265807387a276a275a265a2b0a270a2a072ba6254717120)) = box30498_14_gram122_run0 := by decide +kernel

private def box30498_14_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram122_run0.bind (run row30498Orientation.signs 32 0x504140ba54b7ba97b49774a540a5b7957495b4759574a9549783b0a250a2a08298425471712095b792a7549797a584a574a542a571a521a5a175a194a9549783807370a2a08298425471712092ba95b7549792b684a574a542a521a5a9759675a1759175a954))).map Grid.toRows)
private def box30498_14_gram122_run32 : Option (Grid 12) := box30498_14_gram122_run32Rows.map Grid.ofRows
private theorem box30498_14_gram122_run32_eq : (box30498_14_gram122_run0.bind (run row30498Orientation.signs 32 0x504140ba54b7ba97b49774a540a5b7957495b4759574a9549783b0a250a2a08298425471712095b792a7549797a584a574a542a571a521a5a175a194a9549783807370a2a08298425471712092ba95b7549792b684a574a542a521a5a9759675a1759175a954)) = box30498_14_gram122_run32 := by decide +kernel

private def box30498_14_gram122_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram122_run32.bind (run row30498Orientation.signs 19 0x504140ba54b7ba97b49774a540a5b7957495b4759574a9549783b0a250a2a082984254717120))).map Grid.toRows)
private def box30498_14_gram122_run64 : Option (Grid 12) := box30498_14_gram122_run64Rows.map Grid.ofRows
private theorem box30498_14_gram122_run64_eq : (box30498_14_gram122_run32.bind (run row30498Orientation.signs 19 0x504140ba54b7ba97b49774a540a5b7957495b4759574a9549783b0a250a2a082984254717120)) = box30498_14_gram122_run64 := by decide +kernel

private theorem box30498_14_gram122_run : box30498_14_gram120_right.bind (run row30498Orientation.signs 83 0x504140ba54b7ba97b49774a540a5b7957495b4759574a9549783b0a250a2a08298425471712095b792a7549797a584a574a542a571a521a5a175a194a9549783807370a2a08298425471712092ba95b7549792b684a574a542a521a5a9759675a1759175a954807387a270a2a082ba62b7625471a1b0712095b754b7b49742a674a582a521a5a975b475a175b765b265807387a276a275a265a2b0a270a2a072ba6254717120) = box30498_14_gram122_run64 :=
  run_from_eq row30498Orientation.signs 32 51 0x504140ba54b7ba97b49774a540a5b7957495b4759574a9549783b0a250a2a08298425471712095b792a7549797a584a574a542a571a521a5a175a194a9549783807370a2a08298425471712092ba95b7549792b684a574a542a521a5a9759675a1759175a954807387a270a2a082ba62b7625471a1b0712095b754b7b49742a674a582a521a5a975b475a175b765b265807387a276a275a265a2b0a270a2a072ba6254717120 box30498_14_gram122_run0_eq (run_from_eq row30498Orientation.signs 32 19 0x504140ba54b7ba97b49774a540a5b7957495b4759574a9549783b0a250a2a08298425471712095b792a7549797a584a574a542a571a521a5a175a194a9549783807370a2a08298425471712092ba95b7549792b684a574a542a521a5a9759675a1759175a954 box30498_14_gram122_run32_eq (box30498_14_gram122_run64_eq))

def box30498_14_gram122 : Tree 12 := .close 83 0x504140ba54b7ba97b49774a540a5b7957495b4759574a9549783b0a250a2a08298425471712095b792a7549797a584a574a542a571a521a5a175a194a9549783807370a2a08298425471712092ba95b7549792b684a574a542a521a5a9759675a1759175a954807387a270a2a082ba62b7625471a1b0712095b754b7b49742a674a582a521a5a975b475a175b765b265807387a276a275a265a2b0a270a2a072ba6254717120
private theorem box30498_14_gram122_checked : box30498_14_gram122.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram120_right = true :=
  Tree.checkToFrom_close_eq box30498_14_gram122_run (by decide +kernel)

def box30498_14_gram120 : Tree 12 := .split 36 0x21a5a175712021a5a175712021a5a175712021a5a175712021a5a175712021a5a175712021a5a175a1b0712021a5a175b0a27120ba7570a2a082b762215082a5b26575a265a250a2 2 10 (-85545196136893) box30498_14_gram121 box30498_14_gram122
private theorem box30498_14_gram120_checked : box30498_14_gram120.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram119_left = true :=
  Tree.checkToFrom_split_eq box30498_14_gram120_run box30498_14_gram120_left_eq box30498_14_gram120_right_eq box30498_14_gram121_checked box30498_14_gram122_checked

private def box30498_14_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram119_right.bind (run row30498Orientation.signs 32 0x42a521a5a1755471712021a5a175712021a5a175712021a5a175712021a5a175712021a5a175712021a5a175712021a5a175712021a5a175712021a5a175a1b021507120b0a270a250a2a082ba62215095b7b7a5b2a582a5a975b765b26575a265a250a2))).map Grid.toRows)
private def box30498_14_gram123_run0 : Option (Grid 12) := box30498_14_gram123_run0Rows.map Grid.ofRows
private theorem box30498_14_gram123_run0_eq : (box30498_14_gram119_right.bind (run row30498Orientation.signs 32 0x42a521a5a1755471712021a5a175712021a5a175712021a5a175712021a5a175712021a5a175712021a5a175712021a5a175712021a5a175712021a5a175a1b021507120b0a270a250a2a082ba62215095b7b7a5b2a582a5a975b765b26575a265a250a2)) = box30498_14_gram123_run0 := by decide +kernel

private def box30498_14_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram123_run0.bind (run row30498Orientation.signs 18 0x42a521a5a1755471712021a5a175712021a5a175712021a5a175712021a5a175712021a5))).map Grid.toRows)
private def box30498_14_gram123_run32 : Option (Grid 12) := box30498_14_gram123_run32Rows.map Grid.ofRows
private theorem box30498_14_gram123_run32_eq : (box30498_14_gram123_run0.bind (run row30498Orientation.signs 18 0x42a521a5a1755471712021a5a175712021a5a175712021a5a175712021a5a175712021a5)) = box30498_14_gram123_run32 := by decide +kernel

private theorem box30498_14_gram123_run : box30498_14_gram119_right.bind (run row30498Orientation.signs 50 0x42a521a5a1755471712021a5a175712021a5a175712021a5a175712021a5a175712021a5a175712021a5a175712021a5a175712021a5a175712021a5a175a1b021507120b0a270a250a2a082ba62215095b7b7a5b2a582a5a975b765b26575a265a250a2) = box30498_14_gram123_run32 :=
  run_from_eq row30498Orientation.signs 32 18 0x42a521a5a1755471712021a5a175712021a5a175712021a5a175712021a5a175712021a5a175712021a5a175712021a5a175712021a5a175712021a5a175a1b021507120b0a270a250a2a082ba62215095b7b7a5b2a582a5a975b765b26575a265a250a2 box30498_14_gram123_run0_eq (box30498_14_gram123_run32_eq)

private def box30498_14_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram123_run32 0 0 2 10 (-85545196136893) false).map Grid.toRows)
private def box30498_14_gram123_left : Option (Grid 12) := box30498_14_gram123_leftRows.map Grid.ofRows
private theorem box30498_14_gram123_left_eq : splitChild? row30498Orientation.signs box30498_14_gram123_run32 0 0 2 10 (-85545196136893) false = box30498_14_gram123_left := by decide +kernel

private def box30498_14_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram123_run32 0 0 2 10 (-85545196136893) true).map Grid.toRows)
private def box30498_14_gram123_right : Option (Grid 12) := box30498_14_gram123_rightRows.map Grid.ofRows
private theorem box30498_14_gram123_right_eq : splitChild? row30498Orientation.signs box30498_14_gram123_run32 0 0 2 10 (-85545196136893) true = box30498_14_gram123_right := by decide +kernel

private def box30498_14_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram123_left.bind (run row30498Orientation.signs 32 0x54b754a7b49774a5b7957495b475b7949574978398425471712092ba95b754b792a7b49784a574a542a521a5a975b4757194978370a2a082a94298425471a1b071b0712092ba95b792a784a542a521a5a975b175a1759175a9549783807387a254a2b0a270a2a082ba6298425471a1b071b0712092ba95b792b642a684a582a542a521a5ba759675b175a175b765b265a954807387a276a275a265a254a2b0a270a2a082a072ba6254717120))).map Grid.toRows)
private def box30498_14_gram124_run0 : Option (Grid 12) := box30498_14_gram124_run0Rows.map Grid.ofRows
private theorem box30498_14_gram124_run0_eq : (box30498_14_gram123_left.bind (run row30498Orientation.signs 32 0x54b754a7b49774a5b7957495b475b7949574978398425471712092ba95b754b792a7b49784a574a542a521a5a975b4757194978370a2a082a94298425471a1b071b0712092ba95b792a784a542a521a5a975b175a1759175a9549783807387a254a2b0a270a2a082ba6298425471a1b071b0712092ba95b792b642a684a582a542a521a5ba759675b175a175b765b265a954807387a276a275a265a254a2b0a270a2a082a072ba6254717120)) = box30498_14_gram124_run0 := by decide +kernel

private def box30498_14_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram124_run0.bind (run row30498Orientation.signs 32 0x54b754a7b49774a5b7957495b475b7949574978398425471712092ba95b754b792a7b49784a574a542a521a5a975b4757194978370a2a082a94298425471a1b071b0712092ba95b792a784a542a521a5a975b175a1759175a9549783807387a254a2b0a270a2a082ba629842))).map Grid.toRows)
private def box30498_14_gram124_run32 : Option (Grid 12) := box30498_14_gram124_run32Rows.map Grid.ofRows
private theorem box30498_14_gram124_run32_eq : (box30498_14_gram124_run0.bind (run row30498Orientation.signs 32 0x54b754a7b49774a5b7957495b475b7949574978398425471712092ba95b754b792a7b49784a574a542a521a5a975b4757194978370a2a082a94298425471a1b071b0712092ba95b792a784a542a521a5a975b175a1759175a9549783807387a254a2b0a270a2a082ba629842)) = box30498_14_gram124_run32 := by decide +kernel

private def box30498_14_gram124_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram124_run32.bind (run row30498Orientation.signs 22 0x54b754a7b49774a5b7957495b475b7949574978398425471712092ba95b754b792a7b49784a574a542a521a5))).map Grid.toRows)
private def box30498_14_gram124_run64 : Option (Grid 12) := box30498_14_gram124_run64Rows.map Grid.ofRows
private theorem box30498_14_gram124_run64_eq : (box30498_14_gram124_run32.bind (run row30498Orientation.signs 22 0x54b754a7b49774a5b7957495b475b7949574978398425471712092ba95b754b792a7b49784a574a542a521a5)) = box30498_14_gram124_run64 := by decide +kernel

private theorem box30498_14_gram124_run : box30498_14_gram123_left.bind (run row30498Orientation.signs 86 0x54b754a7b49774a5b7957495b475b7949574978398425471712092ba95b754b792a7b49784a574a542a521a5a975b4757194978370a2a082a94298425471a1b071b0712092ba95b792a784a542a521a5a975b175a1759175a9549783807387a254a2b0a270a2a082ba6298425471a1b071b0712092ba95b792b642a684a582a542a521a5ba759675b175a175b765b265a954807387a276a275a265a254a2b0a270a2a082a072ba6254717120) = box30498_14_gram124_run64 :=
  run_from_eq row30498Orientation.signs 32 54 0x54b754a7b49774a5b7957495b475b7949574978398425471712092ba95b754b792a7b49784a574a542a521a5a975b4757194978370a2a082a94298425471a1b071b0712092ba95b792a784a542a521a5a975b175a1759175a9549783807387a254a2b0a270a2a082ba6298425471a1b071b0712092ba95b792b642a684a582a542a521a5ba759675b175a175b765b265a954807387a276a275a265a254a2b0a270a2a082a072ba6254717120 box30498_14_gram124_run0_eq (run_from_eq row30498Orientation.signs 32 22 0x54b754a7b49774a5b7957495b475b7949574978398425471712092ba95b754b792a7b49784a574a542a521a5a975b4757194978370a2a082a94298425471a1b071b0712092ba95b792a784a542a521a5a975b175a1759175a9549783807387a254a2b0a270a2a082ba629842 box30498_14_gram124_run32_eq (box30498_14_gram124_run64_eq))

def box30498_14_gram124 : Tree 12 := .close 86 0x54b754a7b49774a5b7957495b475b7949574978398425471712092ba95b754b792a7b49784a574a542a521a5a975b4757194978370a2a082a94298425471a1b071b0712092ba95b792a784a542a521a5a975b175a1759175a9549783807387a254a2b0a270a2a082ba6298425471a1b071b0712092ba95b792b642a684a582a542a521a5ba759675b175a175b765b265a954807387a276a275a265a254a2b0a270a2a082a072ba6254717120
private theorem box30498_14_gram124_checked : box30498_14_gram124.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram123_left = true :=
  Tree.checkToFrom_close_eq box30498_14_gram124_run (by decide +kernel)

private def box30498_14_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram123_right.bind (run row30498Orientation.signs 32 0x5241423121803120321043b942a9b3a792a75497318697a574a592a581a521a5a975b475a1b461a4a194a954978398425471712092ba95b763a792a732a7b497549721a5a975b475a375b175a1759175617561a4a19471949574978384a270a2a082a9429842712092ba53a895b7a38792b674a542a521a5a9759675a1759175a9549783807387a286a284a298425471712092ba95b792b642a682a542a521a5ba759675a175b765b265a95476a275a265a284a270a254717120))).map Grid.toRows)
private def box30498_14_gram125_run0 : Option (Grid 12) := box30498_14_gram125_run0Rows.map Grid.ofRows
private theorem box30498_14_gram125_run0_eq : (box30498_14_gram123_right.bind (run row30498Orientation.signs 32 0x5241423121803120321043b942a9b3a792a75497318697a574a592a581a521a5a975b475a1b461a4a194a954978398425471712092ba95b763a792a732a7b497549721a5a975b475a375b175a1759175617561a4a19471949574978384a270a2a082a9429842712092ba53a895b7a38792b674a542a521a5a9759675a1759175a9549783807387a286a284a298425471712092ba95b792b642a682a542a521a5ba759675a175b765b265a95476a275a265a284a270a254717120)) = box30498_14_gram125_run0 := by decide +kernel

private def box30498_14_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram125_run0.bind (run row30498Orientation.signs 32 0x5241423121803120321043b942a9b3a792a75497318697a574a592a581a521a5a975b475a1b461a4a194a954978398425471712092ba95b763a792a732a7b497549721a5a975b475a375b175a1759175617561a4a19471949574978384a270a2a082a9429842712092ba53a895b7a38792b674a542a521a5a975))).map Grid.toRows)
private def box30498_14_gram125_run32 : Option (Grid 12) := box30498_14_gram125_run32Rows.map Grid.ofRows
private theorem box30498_14_gram125_run32_eq : (box30498_14_gram125_run0.bind (run row30498Orientation.signs 32 0x5241423121803120321043b942a9b3a792a75497318697a574a592a581a521a5a975b475a1b461a4a194a954978398425471712092ba95b763a792a732a7b497549721a5a975b475a375b175a1759175617561a4a19471949574978384a270a2a082a9429842712092ba53a895b7a38792b674a542a521a5a975)) = box30498_14_gram125_run32 := by decide +kernel

private def box30498_14_gram125_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram125_run32.bind (run row30498Orientation.signs 29 0x5241423121803120321043b942a9b3a792a75497318697a574a592a581a521a5a975b475a1b461a4a194a954978398425471712092ba95b763a7))).map Grid.toRows)
private def box30498_14_gram125_run64 : Option (Grid 12) := box30498_14_gram125_run64Rows.map Grid.ofRows
private theorem box30498_14_gram125_run64_eq : (box30498_14_gram125_run32.bind (run row30498Orientation.signs 29 0x5241423121803120321043b942a9b3a792a75497318697a574a592a581a521a5a975b475a1b461a4a194a954978398425471712092ba95b763a7)) = box30498_14_gram125_run64 := by decide +kernel

private theorem box30498_14_gram125_run : box30498_14_gram123_right.bind (run row30498Orientation.signs 93 0x5241423121803120321043b942a9b3a792a75497318697a574a592a581a521a5a975b475a1b461a4a194a954978398425471712092ba95b763a792a732a7b497549721a5a975b475a375b175a1759175617561a4a19471949574978384a270a2a082a9429842712092ba53a895b7a38792b674a542a521a5a9759675a1759175a9549783807387a286a284a298425471712092ba95b792b642a682a542a521a5ba759675a175b765b265a95476a275a265a284a270a254717120) = box30498_14_gram125_run64 :=
  run_from_eq row30498Orientation.signs 32 61 0x5241423121803120321043b942a9b3a792a75497318697a574a592a581a521a5a975b475a1b461a4a194a954978398425471712092ba95b763a792a732a7b497549721a5a975b475a375b175a1759175617561a4a19471949574978384a270a2a082a9429842712092ba53a895b7a38792b674a542a521a5a9759675a1759175a9549783807387a286a284a298425471712092ba95b792b642a682a542a521a5ba759675a175b765b265a95476a275a265a284a270a254717120 box30498_14_gram125_run0_eq (run_from_eq row30498Orientation.signs 32 29 0x5241423121803120321043b942a9b3a792a75497318697a574a592a581a521a5a975b475a1b461a4a194a954978398425471712092ba95b763a792a732a7b497549721a5a975b475a375b175a1759175617561a4a19471949574978384a270a2a082a9429842712092ba53a895b7a38792b674a542a521a5a975 box30498_14_gram125_run32_eq (box30498_14_gram125_run64_eq))

def box30498_14_gram125 : Tree 12 := .close 93 0x5241423121803120321043b942a9b3a792a75497318697a574a592a581a521a5a975b475a1b461a4a194a954978398425471712092ba95b763a792a732a7b497549721a5a975b475a375b175a1759175617561a4a19471949574978384a270a2a082a9429842712092ba53a895b7a38792b674a542a521a5a9759675a1759175a9549783807387a286a284a298425471712092ba95b792b642a682a542a521a5ba759675a175b765b265a95476a275a265a284a270a254717120
private theorem box30498_14_gram125_checked : box30498_14_gram125.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram123_right = true :=
  Tree.checkToFrom_close_eq box30498_14_gram125_run (by decide +kernel)

def box30498_14_gram123 : Tree 12 := .split 50 0x42a521a5a1755471712021a5a175712021a5a175712021a5a175712021a5a175712021a5a175712021a5a175712021a5a175712021a5a175712021a5a175a1b021507120b0a270a250a2a082ba62215095b7b7a5b2a582a5a975b765b26575a265a250a2 2 10 (-85545196136893) box30498_14_gram124 box30498_14_gram125
private theorem box30498_14_gram123_checked : box30498_14_gram123.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram119_right = true :=
  Tree.checkToFrom_split_eq box30498_14_gram123_run box30498_14_gram123_left_eq box30498_14_gram123_right_eq box30498_14_gram124_checked box30498_14_gram125_checked

def box30498_14_gram119 : Tree 12 := .split 7 0xa08242a682a5647576a265a2a072 5 10 (92208301528021) box30498_14_gram120 box30498_14_gram123
private theorem box30498_14_gram119_checked : box30498_14_gram119.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram111_right = true :=
  Tree.checkToFrom_split_eq box30498_14_gram119_run box30498_14_gram119_left_eq box30498_14_gram119_right_eq box30498_14_gram120_checked box30498_14_gram123_checked

def box30498_14_gram111 : Tree 12 := .split 9 0x5471712070a2a082215050a865a775a250a2 2 10 (-88248378702521) box30498_14_gram112 box30498_14_gram119
theorem box30498_14_gram111_checked : box30498_14_gram111.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram99_right = true :=
  Tree.checkToFrom_split_eq box30498_14_gram111_run box30498_14_gram111_left_eq box30498_14_gram111_right_eq box30498_14_gram112_checked box30498_14_gram119_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
