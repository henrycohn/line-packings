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
private def box27686_24_gram2062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2046_right.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_24_gram2062_run0 : Option (Grid 12) := box27686_24_gram2062_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2062_run0_eq : (box27686_24_gram2046_right.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_24_gram2062_run0 := by decide +kernel

private theorem box27686_24_gram2062_run : box27686_24_gram2046_right.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_24_gram2062_run0 :=
  box27686_24_gram2062_run0_eq

private def box27686_24_gram2062_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2062_run0 0 0 1 7 (-37951765890128) false).map Grid.toRows)
private def box27686_24_gram2062_left : Option (Grid 12) := box27686_24_gram2062_leftRows.map Grid.ofRows
private theorem box27686_24_gram2062_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2062_run0 0 0 1 7 (-37951765890128) false = box27686_24_gram2062_left := by decide +kernel

private def box27686_24_gram2062_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2062_run0 0 0 1 7 (-37951765890128) true).map Grid.toRows)
private def box27686_24_gram2062_right : Option (Grid 12) := box27686_24_gram2062_rightRows.map Grid.ofRows
private theorem box27686_24_gram2062_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2062_run0 0 0 1 7 (-37951765890128) true = box27686_24_gram2062_right := by decide +kernel

private def box27686_24_gram2063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2062_left.bind (run row27686Orientation.signs 2 0xa0727031))).map Grid.toRows)
private def box27686_24_gram2063_run0 : Option (Grid 12) := box27686_24_gram2063_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2063_run0_eq : (box27686_24_gram2062_left.bind (run row27686Orientation.signs 2 0xa0727031)) = box27686_24_gram2063_run0 := by decide +kernel

private theorem box27686_24_gram2063_run : box27686_24_gram2062_left.bind (run row27686Orientation.signs 2 0xa0727031) = box27686_24_gram2063_run0 :=
  box27686_24_gram2063_run0_eq

private def box27686_24_gram2063_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2063_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram2063_left : Option (Grid 12) := box27686_24_gram2063_leftRows.map Grid.ofRows
private theorem box27686_24_gram2063_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2063_run0 0 0 1 10 (128860601135484) false = box27686_24_gram2063_left := by decide +kernel

private def box27686_24_gram2063_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2063_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram2063_right : Option (Grid 12) := box27686_24_gram2063_rightRows.map Grid.ofRows
private theorem box27686_24_gram2063_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2063_run0 0 0 1 10 (128860601135484) true = box27686_24_gram2063_right := by decide +kernel

private def box27686_24_gram2064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2063_left.bind (run row27686Orientation.signs 16 0x765363727653637232707051503154715371403143a787a3507375a1a471a371))).map Grid.toRows)
private def box27686_24_gram2064_run0 : Option (Grid 12) := box27686_24_gram2064_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2064_run0_eq : (box27686_24_gram2063_left.bind (run row27686Orientation.signs 16 0x765363727653637232707051503154715371403143a787a3507375a1a471a371)) = box27686_24_gram2064_run0 := by decide +kernel

private theorem box27686_24_gram2064_run : box27686_24_gram2063_left.bind (run row27686Orientation.signs 16 0x765363727653637232707051503154715371403143a787a3507375a1a471a371) = box27686_24_gram2064_run0 :=
  box27686_24_gram2064_run0_eq

private def box27686_24_gram2064_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2064_run0 0 0 3 7 (84280726046032) false).map Grid.toRows)
private def box27686_24_gram2064_left : Option (Grid 12) := box27686_24_gram2064_leftRows.map Grid.ofRows
private theorem box27686_24_gram2064_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2064_run0 0 0 3 7 (84280726046032) false = box27686_24_gram2064_left := by decide +kernel

private def box27686_24_gram2064_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2064_run0 0 0 3 7 (84280726046032) true).map Grid.toRows)
private def box27686_24_gram2064_right : Option (Grid 12) := box27686_24_gram2064_rightRows.map Grid.ofRows
private theorem box27686_24_gram2064_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2064_run0 0 0 3 7 (84280726046032) true = box27686_24_gram2064_right := by decide +kernel

private def box27686_24_gram2065_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2064_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762186b996b8967561759671957186217621984061a582732173975395419731a62184a0327061a584938193a2732173a0738073a65376539143635270515031403198a03270a94043a787a35273a07380736372a072a3715371437170313270))).map Grid.toRows)
private def box27686_24_gram2065_run0 : Option (Grid 12) := box27686_24_gram2065_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2065_run0_eq : (box27686_24_gram2064_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762186b996b8967561759671957186217621984061a582732173975395419731a62184a0327061a584938193a2732173a0738073a65376539143635270515031403198a03270a94043a787a35273a07380736372a072a3715371437170313270)) = box27686_24_gram2065_run0 := by decide +kernel

private def box27686_24_gram2065_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2065_run0.bind (run row27686Orientation.signs 21 0x86b996b898b696718671762186b996b8967561759671957186217621984061a582732173975395419731))).map Grid.toRows)
private def box27686_24_gram2065_run32 : Option (Grid 12) := box27686_24_gram2065_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2065_run32_eq : (box27686_24_gram2065_run0.bind (run row27686Orientation.signs 21 0x86b996b898b696718671762186b996b8967561759671957186217621984061a582732173975395419731)) = box27686_24_gram2065_run32 := by decide +kernel

private theorem box27686_24_gram2065_run : box27686_24_gram2064_left.bind (run row27686Orientation.signs 53 0x86b996b898b696718671762186b996b8967561759671957186217621984061a582732173975395419731a62184a0327061a584938193a2732173a0738073a65376539143635270515031403198a03270a94043a787a35273a07380736372a072a3715371437170313270) = box27686_24_gram2065_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x86b996b898b696718671762186b996b8967561759671957186217621984061a582732173975395419731a62184a0327061a584938193a2732173a0738073a65376539143635270515031403198a03270a94043a787a35273a07380736372a072a3715371437170313270 box27686_24_gram2065_run0_eq (box27686_24_gram2065_run32_eq)

def box27686_24_gram2065 : Tree 12 := .close 53 0x86b996b898b696718671762186b996b8967561759671957186217621984061a582732173975395419731a62184a0327061a584938193a2732173a0738073a65376539143635270515031403198a03270a94043a787a35273a07380736372a072a3715371437170313270
private theorem box27686_24_gram2065_checked : box27686_24_gram2065.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2064_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2065_run (by decide +kernel)

private def box27686_24_gram2066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2064_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b661759671867176216175762161a5a621984061a5a62184a061a580739753a653765363529541974084938193a27382735273217391436372403198a03270a94043a732a787a3a07380737653a072a371537143717031))).map Grid.toRows)
private def box27686_24_gram2066_run0 : Option (Grid 12) := box27686_24_gram2066_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2066_run0_eq : (box27686_24_gram2064_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b661759671867176216175762161a5a621984061a5a62184a061a580739753a653765363529541974084938193a27382735273217391436372403198a03270a94043a732a787a3a07380737653a072a371537143717031)) = box27686_24_gram2066_run0 := by decide +kernel

private def box27686_24_gram2066_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2066_run0.bind (run row27686Orientation.signs 17 0x81628132826186b996b898b661759671867176216175762161a5a621984061a5a621))).map Grid.toRows)
private def box27686_24_gram2066_run32 : Option (Grid 12) := box27686_24_gram2066_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2066_run32_eq : (box27686_24_gram2066_run0.bind (run row27686Orientation.signs 17 0x81628132826186b996b898b661759671867176216175762161a5a621984061a5a621)) = box27686_24_gram2066_run32 := by decide +kernel

private theorem box27686_24_gram2066_run : box27686_24_gram2064_right.bind (run row27686Orientation.signs 49 0x81628132826186b996b898b661759671867176216175762161a5a621984061a5a62184a061a580739753a653765363529541974084938193a27382735273217391436372403198a03270a94043a732a787a3a07380737653a072a371537143717031) = box27686_24_gram2066_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x81628132826186b996b898b661759671867176216175762161a5a621984061a5a62184a061a580739753a653765363529541974084938193a27382735273217391436372403198a03270a94043a732a787a3a07380737653a072a371537143717031 box27686_24_gram2066_run0_eq (box27686_24_gram2066_run32_eq)

def box27686_24_gram2066 : Tree 12 := .close 49 0x81628132826186b996b898b661759671867176216175762161a5a621984061a5a62184a061a580739753a653765363529541974084938193a27382735273217391436372403198a03270a94043a732a787a3a07380737653a072a371537143717031
private theorem box27686_24_gram2066_checked : box27686_24_gram2066.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2064_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2066_run (by decide +kernel)

def box27686_24_gram2064 : Tree 12 := .split 16 0x765363727653637232707051503154715371403143a787a3507375a1a471a371 3 7 (84280726046032) box27686_24_gram2065 box27686_24_gram2066
private theorem box27686_24_gram2064_checked : box27686_24_gram2064.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2063_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2064_run box27686_24_gram2064_left_eq box27686_24_gram2064_right_eq box27686_24_gram2065_checked box27686_24_gram2066_checked

private def box27686_24_gram2067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2063_right.bind (run row27686Orientation.signs 18 0x637232a0a27332a0a273a05150315471537132a032a7a273a073507387a175a1a471a371))).map Grid.toRows)
private def box27686_24_gram2067_run0 : Option (Grid 12) := box27686_24_gram2067_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2067_run0_eq : (box27686_24_gram2063_right.bind (run row27686Orientation.signs 18 0x637232a0a27332a0a273a05150315471537132a032a7a273a073507387a175a1a471a371)) = box27686_24_gram2067_run0 := by decide +kernel

private theorem box27686_24_gram2067_run : box27686_24_gram2063_right.bind (run row27686Orientation.signs 18 0x637232a0a27332a0a273a05150315471537132a032a7a273a073507387a175a1a471a371) = box27686_24_gram2067_run0 :=
  box27686_24_gram2067_run0_eq

private def box27686_24_gram2067_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2067_run0 0 0 3 7 (84280726046032) false).map Grid.toRows)
private def box27686_24_gram2067_left : Option (Grid 12) := box27686_24_gram2067_leftRows.map Grid.ofRows
private theorem box27686_24_gram2067_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2067_run0 0 0 3 7 (84280726046032) false = box27686_24_gram2067_left := by decide +kernel

private def box27686_24_gram2067_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2067_run0 0 0 3 7 (84280726046032) true).map Grid.toRows)
private def box27686_24_gram2067_right : Option (Grid 12) := box27686_24_gram2067_rightRows.map Grid.ofRows
private theorem box27686_24_gram2067_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2067_run0 0 0 3 7 (84280726046032) true = box27686_24_gram2067_right := by decide +kernel

private def box27686_24_gram2068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2067_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621213021a7617582a38193a2738273a37282a1762198a032a0a9409740213021a761a5a27380739753a65376536352705195415031403132a032a787a3a27352739143a072a371537143717031))).map Grid.toRows)
private def box27686_24_gram2068_run0 : Option (Grid 12) := box27686_24_gram2068_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2068_run0_eq : (box27686_24_gram2067_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621213021a7617582a38193a2738273a37282a1762198a032a0a9409740213021a761a5a27380739753a65376536352705195415031403132a032a787a3a27352739143a072a371537143717031)) = box27686_24_gram2068_run0 := by decide +kernel

private def box27686_24_gram2068_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2068_run0.bind (run row27686Orientation.signs 12 0x86b996b898b6967186217621213021a7617582a38193a273))).map Grid.toRows)
private def box27686_24_gram2068_run32 : Option (Grid 12) := box27686_24_gram2068_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2068_run32_eq : (box27686_24_gram2068_run0.bind (run row27686Orientation.signs 12 0x86b996b898b6967186217621213021a7617582a38193a273)) = box27686_24_gram2068_run32 := by decide +kernel

private theorem box27686_24_gram2068_run : box27686_24_gram2067_left.bind (run row27686Orientation.signs 44 0x86b996b898b6967186217621213021a7617582a38193a2738273a37282a1762198a032a0a9409740213021a761a5a27380739753a65376536352705195415031403132a032a787a3a27352739143a072a371537143717031) = box27686_24_gram2068_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x86b996b898b6967186217621213021a7617582a38193a2738273a37282a1762198a032a0a9409740213021a761a5a27380739753a65376536352705195415031403132a032a787a3a27352739143a072a371537143717031 box27686_24_gram2068_run0_eq (box27686_24_gram2068_run32_eq)

def box27686_24_gram2068 : Tree 12 := .close 44 0x86b996b898b6967186217621213021a7617582a38193a2738273a37282a1762198a032a0a9409740213021a761a5a27380739753a65376536352705195415031403132a032a787a3a27352739143a072a371537143717031
private theorem box27686_24_gram2068_checked : box27686_24_gram2068.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2067_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2068_run (by decide +kernel)

private def box27686_24_gram2069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2067_right.bind (run row27686Orientation.signs 32 0xa283a273a382a37282612130321086b996b821a798b696758675617587a385a382a381938573a273a372957185718621762198a0a94097402130321021a761a587a3a27380739753a6537653a37263528271a05195415031403132a0213032a787a3a27382735273a0739143a072a371537143717031))).map Grid.toRows)
private def box27686_24_gram2069_run0 : Option (Grid 12) := box27686_24_gram2069_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2069_run0_eq : (box27686_24_gram2067_right.bind (run row27686Orientation.signs 32 0xa283a273a382a37282612130321086b996b821a798b696758675617587a385a382a381938573a273a372957185718621762198a0a94097402130321021a761a587a3a27380739753a6537653a37263528271a05195415031403132a0213032a787a3a27382735273a0739143a072a371537143717031)) = box27686_24_gram2069_run0 := by decide +kernel

private def box27686_24_gram2069_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2069_run0.bind (run row27686Orientation.signs 27 0xa283a273a382a37282612130321086b996b821a798b696758675617587a385a382a381938573a273a372957185718621762198a0a940))).map Grid.toRows)
private def box27686_24_gram2069_run32 : Option (Grid 12) := box27686_24_gram2069_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2069_run32_eq : (box27686_24_gram2069_run0.bind (run row27686Orientation.signs 27 0xa283a273a382a37282612130321086b996b821a798b696758675617587a385a382a381938573a273a372957185718621762198a0a940)) = box27686_24_gram2069_run32 := by decide +kernel

private theorem box27686_24_gram2069_run : box27686_24_gram2067_right.bind (run row27686Orientation.signs 59 0xa283a273a382a37282612130321086b996b821a798b696758675617587a385a382a381938573a273a372957185718621762198a0a94097402130321021a761a587a3a27380739753a6537653a37263528271a05195415031403132a0213032a787a3a27382735273a0739143a072a371537143717031) = box27686_24_gram2069_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0xa283a273a382a37282612130321086b996b821a798b696758675617587a385a382a381938573a273a372957185718621762198a0a94097402130321021a761a587a3a27380739753a6537653a37263528271a05195415031403132a0213032a787a3a27382735273a0739143a072a371537143717031 box27686_24_gram2069_run0_eq (box27686_24_gram2069_run32_eq)

def box27686_24_gram2069 : Tree 12 := .close 59 0xa283a273a382a37282612130321086b996b821a798b696758675617587a385a382a381938573a273a372957185718621762198a0a94097402130321021a761a587a3a27380739753a6537653a37263528271a05195415031403132a0213032a787a3a27382735273a0739143a072a371537143717031
private theorem box27686_24_gram2069_checked : box27686_24_gram2069.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2067_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2069_run (by decide +kernel)

def box27686_24_gram2067 : Tree 12 := .split 18 0x637232a0a27332a0a273a05150315471537132a032a7a273a073507387a175a1a471a371 3 7 (84280726046032) box27686_24_gram2068 box27686_24_gram2069
private theorem box27686_24_gram2067_checked : box27686_24_gram2067.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2063_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2067_run box27686_24_gram2067_left_eq box27686_24_gram2067_right_eq box27686_24_gram2068_checked box27686_24_gram2069_checked

def box27686_24_gram2063 : Tree 12 := .split 2 0xa0727031 1 10 (128860601135484) box27686_24_gram2064 box27686_24_gram2067
private theorem box27686_24_gram2063_checked : box27686_24_gram2063.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2062_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2063_run box27686_24_gram2063_left_eq box27686_24_gram2063_right_eq box27686_24_gram2064_checked box27686_24_gram2067_checked

private def box27686_24_gram2070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2062_right.bind (run row27686Orientation.signs 6 0x63203270a072607254717031))).map Grid.toRows)
private def box27686_24_gram2070_run0 : Option (Grid 12) := box27686_24_gram2070_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2070_run0_eq : (box27686_24_gram2062_right.bind (run row27686Orientation.signs 6 0x63203270a072607254717031)) = box27686_24_gram2070_run0 := by decide +kernel

private theorem box27686_24_gram2070_run : box27686_24_gram2062_right.bind (run row27686Orientation.signs 6 0x63203270a072607254717031) = box27686_24_gram2070_run0 :=
  box27686_24_gram2070_run0_eq

private def box27686_24_gram2070_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2070_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram2070_left : Option (Grid 12) := box27686_24_gram2070_leftRows.map Grid.ofRows
private theorem box27686_24_gram2070_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2070_run0 0 0 1 10 (128860601135484) false = box27686_24_gram2070_left := by decide +kernel

private def box27686_24_gram2070_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2070_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram2070_right : Option (Grid 12) := box27686_24_gram2070_rightRows.map Grid.ofRows
private theorem box27686_24_gram2070_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2070_run0 0 0 1 10 (128860601135484) true = box27686_24_gram2070_right := by decide +kernel

private def box27686_24_gram2071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2070_left.bind (run row27686Orientation.signs 12 0x635232a0a2735273537132a0a273a07375a154a1a471a371))).map Grid.toRows)
private def box27686_24_gram2071_run0 : Option (Grid 12) := box27686_24_gram2071_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2071_run0_eq : (box27686_24_gram2070_left.bind (run row27686Orientation.signs 12 0x635232a0a2735273537132a0a273a07375a154a1a471a371)) = box27686_24_gram2071_run0 := by decide +kernel

private theorem box27686_24_gram2071_run : box27686_24_gram2070_left.bind (run row27686Orientation.signs 12 0x635232a0a2735273537132a0a273a07375a154a1a471a371) = box27686_24_gram2071_run0 :=
  box27686_24_gram2071_run0_eq

private def box27686_24_gram2071_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2071_run0 0 0 3 7 (84280726046032) false).map Grid.toRows)
private def box27686_24_gram2071_left : Option (Grid 12) := box27686_24_gram2071_leftRows.map Grid.ofRows
private theorem box27686_24_gram2071_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2071_run0 0 0 3 7 (84280726046032) false = box27686_24_gram2071_left := by decide +kernel

private def box27686_24_gram2071_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2071_run0 0 0 3 7 (84280726046032) true).map Grid.toRows)
private def box27686_24_gram2071_right : Option (Grid 12) := box27686_24_gram2071_rightRows.map Grid.ofRows
private theorem box27686_24_gram2071_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2071_run0 0 0 3 7 (84280726046032) true = box27686_24_gram2071_right := by decide +kernel

private def box27686_24_gram2072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2071_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b696756175827386717621984096b821a798b6967561752173975386719541762198a084a032a0a94097406175a273817321738073914387a184714031762132a043a761a587a3a2732173a073a6537653a0726352a37153717031))).map Grid.toRows)
private def box27686_24_gram2072_run0 : Option (Grid 12) := box27686_24_gram2072_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2072_run0_eq : (box27686_24_gram2071_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b696756175827386717621984096b821a798b6967561752173975386719541762198a084a032a0a94097406175a273817321738073914387a184714031762132a043a761a587a3a2732173a073a6537653a0726352a37153717031)) = box27686_24_gram2072_run0 := by decide +kernel

private def box27686_24_gram2072_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2072_run0.bind (run row27686Orientation.signs 19 0x81628132826186b996b898b696756175827386717621984096b821a798b69675617521739753))).map Grid.toRows)
private def box27686_24_gram2072_run32 : Option (Grid 12) := box27686_24_gram2072_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2072_run32_eq : (box27686_24_gram2072_run0.bind (run row27686Orientation.signs 19 0x81628132826186b996b898b696756175827386717621984096b821a798b69675617521739753)) = box27686_24_gram2072_run32 := by decide +kernel

private theorem box27686_24_gram2072_run : box27686_24_gram2071_left.bind (run row27686Orientation.signs 51 0x81628132826186b996b898b696756175827386717621984096b821a798b6967561752173975386719541762198a084a032a0a94097406175a273817321738073914387a184714031762132a043a761a587a3a2732173a073a6537653a0726352a37153717031) = box27686_24_gram2072_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x81628132826186b996b898b696756175827386717621984096b821a798b6967561752173975386719541762198a084a032a0a94097406175a273817321738073914387a184714031762132a043a761a587a3a2732173a073a6537653a0726352a37153717031 box27686_24_gram2072_run0_eq (box27686_24_gram2072_run32_eq)

def box27686_24_gram2072 : Tree 12 := .close 51 0x81628132826186b996b898b696756175827386717621984096b821a798b6967561752173975386719541762198a084a032a0a94097406175a273817321738073914387a184714031762132a043a761a587a3a2732173a073a6537653a0726352a37153717031
private theorem box27686_24_gram2072_checked : box27686_24_gram2072.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2071_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2072_run (by decide +kernel)

private def box27686_24_gram2073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2071_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675975386719541762198a0a9409740213021a76175a27381738073914387a14031762132a0213043a732a721a761a587a3a073a6537653a072a371537143717031))).map Grid.toRows)
private def box27686_24_gram2073_run0 : Option (Grid 12) := box27686_24_gram2073_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2073_run0_eq : (box27686_24_gram2071_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675975386719541762198a0a9409740213021a76175a27381738073914387a14031762132a0213043a732a721a761a587a3a073a6537653a072a371537143717031)) = box27686_24_gram2073_run0 := by decide +kernel

private def box27686_24_gram2073_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2073_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69675))).map Grid.toRows)
private def box27686_24_gram2073_run32 : Option (Grid 12) := box27686_24_gram2073_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2073_run32_eq : (box27686_24_gram2073_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69675)) = box27686_24_gram2073_run32 := by decide +kernel

private theorem box27686_24_gram2073_run : box27686_24_gram2071_right.bind (run row27686Orientation.signs 36 0x86b996b898b69675975386719541762198a0a9409740213021a76175a27381738073914387a14031762132a0213043a732a721a761a587a3a073a6537653a072a371537143717031) = box27686_24_gram2073_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x86b996b898b69675975386719541762198a0a9409740213021a76175a27381738073914387a14031762132a0213043a732a721a761a587a3a073a6537653a072a371537143717031 box27686_24_gram2073_run0_eq (box27686_24_gram2073_run32_eq)

def box27686_24_gram2073 : Tree 12 := .close 36 0x86b996b898b69675975386719541762198a0a9409740213021a76175a27381738073914387a14031762132a0213043a732a721a761a587a3a073a6537653a072a371537143717031
private theorem box27686_24_gram2073_checked : box27686_24_gram2073.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2071_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2073_run (by decide +kernel)

def box27686_24_gram2071 : Tree 12 := .split 12 0x635232a0a2735273537132a0a273a07375a154a1a471a371 3 7 (84280726046032) box27686_24_gram2072 box27686_24_gram2073
private theorem box27686_24_gram2071_checked : box27686_24_gram2071.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2070_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2071_run box27686_24_gram2071_left_eq box27686_24_gram2071_right_eq box27686_24_gram2072_checked box27686_24_gram2073_checked

private def box27686_24_gram2074_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2070_right.bind (run row27686Orientation.signs 17 0x312032a721a7a273a372a3212130321021a7a273a37232a0213032a7a273a073a371))).map Grid.toRows)
private def box27686_24_gram2074_run0 : Option (Grid 12) := box27686_24_gram2074_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2074_run0_eq : (box27686_24_gram2070_right.bind (run row27686Orientation.signs 17 0x312032a721a7a273a372a3212130321021a7a273a37232a0213032a7a273a073a371)) = box27686_24_gram2074_run0 := by decide +kernel

private theorem box27686_24_gram2074_run : box27686_24_gram2070_right.bind (run row27686Orientation.signs 17 0x312032a721a7a273a372a3212130321021a7a273a37232a0213032a7a273a073a371) = box27686_24_gram2074_run0 :=
  box27686_24_gram2074_run0_eq

def box27686_24_gram2074 : Tree 12 := .close 17 0x312032a721a7a273a372a3212130321021a7a273a37232a0213032a7a273a073a371
private theorem box27686_24_gram2074_checked : box27686_24_gram2074.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2070_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2074_run (by decide +kernel)

def box27686_24_gram2070 : Tree 12 := .split 6 0x63203270a072607254717031 1 10 (128860601135484) box27686_24_gram2071 box27686_24_gram2074
private theorem box27686_24_gram2070_checked : box27686_24_gram2070.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2062_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2070_run box27686_24_gram2070_left_eq box27686_24_gram2070_right_eq box27686_24_gram2071_checked box27686_24_gram2074_checked

def box27686_24_gram2062 : Tree 12 := .split 2 0x43a7a371 1 7 (-37951765890128) box27686_24_gram2063 box27686_24_gram2070
theorem box27686_24_gram2062_checked : box27686_24_gram2062.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2046_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2062_run box27686_24_gram2062_left_eq box27686_24_gram2062_right_eq box27686_24_gram2063_checked box27686_24_gram2070_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
