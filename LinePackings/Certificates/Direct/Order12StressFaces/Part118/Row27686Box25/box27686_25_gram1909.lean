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
private def box27686_25_gram1909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1893_right.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
private def box27686_25_gram1909_run0 : Option (Grid 12) := box27686_25_gram1909_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1909_run0_eq : (box27686_25_gram1893_right.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_25_gram1909_run0 := by decide +kernel

private theorem box27686_25_gram1909_run : box27686_25_gram1893_right.bind (run row27686Orientation.signs 2 0x92303270) = box27686_25_gram1909_run0 :=
  box27686_25_gram1909_run0_eq

private def box27686_25_gram1909_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1909_run0 0 0 1 7 (-61157902896872) false).map Grid.toRows)
private def box27686_25_gram1909_left : Option (Grid 12) := box27686_25_gram1909_leftRows.map Grid.ofRows
private theorem box27686_25_gram1909_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1909_run0 0 0 1 7 (-61157902896872) false = box27686_25_gram1909_left := by decide +kernel

private def box27686_25_gram1909_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1909_run0 0 0 1 7 (-61157902896872) true).map Grid.toRows)
private def box27686_25_gram1909_right : Option (Grid 12) := box27686_25_gram1909_rightRows.map Grid.ofRows
private theorem box27686_25_gram1909_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1909_run0 0 0 1 7 (-61157902896872) true = box27686_25_gram1909_right := by decide +kernel

private def box27686_25_gram1910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1909_left.bind (run row27686Orientation.signs 7 0x9140403132709143637143717031))).map Grid.toRows)
private def box27686_25_gram1910_run0 : Option (Grid 12) := box27686_25_gram1910_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1910_run0_eq : (box27686_25_gram1909_left.bind (run row27686Orientation.signs 7 0x9140403132709143637143717031)) = box27686_25_gram1910_run0 := by decide +kernel

private theorem box27686_25_gram1910_run : box27686_25_gram1909_left.bind (run row27686Orientation.signs 7 0x9140403132709143637143717031) = box27686_25_gram1910_run0 :=
  box27686_25_gram1910_run0_eq

private def box27686_25_gram1910_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1910_run0 0 0 1 10 (128847213238437) false).map Grid.toRows)
private def box27686_25_gram1910_left : Option (Grid 12) := box27686_25_gram1910_leftRows.map Grid.ofRows
private theorem box27686_25_gram1910_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1910_run0 0 0 1 10 (128847213238437) false = box27686_25_gram1910_left := by decide +kernel

private def box27686_25_gram1910_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1910_run0 0 0 1 10 (128847213238437) true).map Grid.toRows)
private def box27686_25_gram1910_right : Option (Grid 12) := box27686_25_gram1910_rightRows.map Grid.ofRows
private theorem box27686_25_gram1910_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1910_run0 0 0 1 10 (128847213238437) true = box27686_25_gram1910_right := by decide +kernel

private def box27686_25_gram1911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1910_left.bind (run row27686Orientation.signs 32 0x98408073847187a18193984080737653637287a184a1847181939840847184a0a94084938193a983984084938073984084a7a67587a3a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_25_gram1911_run0 : Option (Grid 12) := box27686_25_gram1911_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1911_run0_eq : (box27686_25_gram1910_left.bind (run row27686Orientation.signs 32 0x98408073847187a18193984080737653637287a184a1847181939840847184a0a94084938193a983984084938073984084a7a67587a3a073807387a175a1a471a371)) = box27686_25_gram1911_run0 := by decide +kernel

private def box27686_25_gram1911_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1911_run0.bind (run row27686Orientation.signs 1 0x9840))).map Grid.toRows)
private def box27686_25_gram1911_run32 : Option (Grid 12) := box27686_25_gram1911_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1911_run32_eq : (box27686_25_gram1911_run0.bind (run row27686Orientation.signs 1 0x9840)) = box27686_25_gram1911_run32 := by decide +kernel

private theorem box27686_25_gram1911_run : box27686_25_gram1910_left.bind (run row27686Orientation.signs 33 0x98408073847187a18193984080737653637287a184a1847181939840847184a0a94084938193a983984084938073984084a7a67587a3a073807387a175a1a471a371) = box27686_25_gram1911_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x98408073847187a18193984080737653637287a184a1847181939840847184a0a94084938193a983984084938073984084a7a67587a3a073807387a175a1a471a371 box27686_25_gram1911_run0_eq (box27686_25_gram1911_run32_eq)

private def box27686_25_gram1911_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1911_run32 0 0 3 7 (61007627871623) false).map Grid.toRows)
private def box27686_25_gram1911_left : Option (Grid 12) := box27686_25_gram1911_leftRows.map Grid.ofRows
private theorem box27686_25_gram1911_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1911_run32 0 0 3 7 (61007627871623) false = box27686_25_gram1911_left := by decide +kernel

private def box27686_25_gram1911_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1911_run32 0 0 3 7 (61007627871623) true).map Grid.toRows)
private def box27686_25_gram1911_right : Option (Grid 12) := box27686_25_gram1911_rightRows.map Grid.ofRows
private theorem box27686_25_gram1911_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1911_run32 0 0 3 7 (61007627871623) true = box27686_25_gram1911_right := by decide +kernel

private def box27686_25_gram1912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1911_left.bind (run row27686Orientation.signs 32 0x826186b996b898b6617581938273917387a1967186217621984086b996b861a598a396a3819397838273917380737692635287a18471a621862192a0a940974061a592a381939783a273827352732173a6539043635287a1874140313270a94098a3849381935273a07391436372a3715371437170313270))).map Grid.toRows)
private def box27686_25_gram1912_run0 : Option (Grid 12) := box27686_25_gram1912_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1912_run0_eq : (box27686_25_gram1911_left.bind (run row27686Orientation.signs 32 0x826186b996b898b6617581938273917387a1967186217621984086b996b861a598a396a3819397838273917380737692635287a18471a621862192a0a940974061a592a381939783a273827352732173a6539043635287a1874140313270a94098a3849381935273a07391436372a3715371437170313270)) = box27686_25_gram1912_run0 := by decide +kernel

private def box27686_25_gram1912_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1912_run0.bind (run row27686Orientation.signs 28 0x826186b996b898b6617581938273917387a1967186217621984086b996b861a598a396a3819397838273917380737692635287a18471a621))).map Grid.toRows)
private def box27686_25_gram1912_run32 : Option (Grid 12) := box27686_25_gram1912_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1912_run32_eq : (box27686_25_gram1912_run0.bind (run row27686Orientation.signs 28 0x826186b996b898b6617581938273917387a1967186217621984086b996b861a598a396a3819397838273917380737692635287a18471a621)) = box27686_25_gram1912_run32 := by decide +kernel

private theorem box27686_25_gram1912_run : box27686_25_gram1911_left.bind (run row27686Orientation.signs 60 0x826186b996b898b6617581938273917387a1967186217621984086b996b861a598a396a3819397838273917380737692635287a18471a621862192a0a940974061a592a381939783a273827352732173a6539043635287a1874140313270a94098a3849381935273a07391436372a3715371437170313270) = box27686_25_gram1912_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x826186b996b898b6617581938273917387a1967186217621984086b996b861a598a396a3819397838273917380737692635287a18471a621862192a0a940974061a592a381939783a273827352732173a6539043635287a1874140313270a94098a3849381935273a07391436372a3715371437170313270 box27686_25_gram1912_run0_eq (box27686_25_gram1912_run32_eq)

def box27686_25_gram1912 : Tree 12 := .close 60 0x826186b996b898b6617581938273917387a1967186217621984086b996b861a598a396a3819397838273917380737692635287a18471a621862192a0a940974061a592a381939783a273827352732173a6539043635287a1874140313270a94098a3849381935273a07391436372a3715371437170313270
private theorem box27686_25_gram1912_checked : box27686_25_gram1912.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1911_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1912_run (by decide +kernel)

private def box27686_25_gram1913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1911_right.bind (run row27686Orientation.signs 32 0x98b6967597837692956287a19671957197318621762192a0a940984096b861a5917481939783827391738073769287a1847187419031a6218621984061a58193978382739173807387a184718741a621974061a5917492a381939783a273527391732173a6539043635287a1403192a03270a94084938193a98397835273a073914390436372a3715371437170313270))).map Grid.toRows)
private def box27686_25_gram1913_run0 : Option (Grid 12) := box27686_25_gram1913_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1913_run0_eq : (box27686_25_gram1911_right.bind (run row27686Orientation.signs 32 0x98b6967597837692956287a19671957197318621762192a0a940984096b861a5917481939783827391738073769287a1847187419031a6218621984061a58193978382739173807387a184718741a621974061a5917492a381939783a273527391732173a6539043635287a1403192a03270a94084938193a98397835273a073914390436372a3715371437170313270)) = box27686_25_gram1913_run0 := by decide +kernel

private def box27686_25_gram1913_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1913_run0.bind (run row27686Orientation.signs 32 0x98b6967597837692956287a19671957197318621762192a0a940984096b861a5917481939783827391738073769287a1847187419031a6218621984061a58193978382739173807387a184718741a621))).map Grid.toRows)
private def box27686_25_gram1913_run32 : Option (Grid 12) := box27686_25_gram1913_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1913_run32_eq : (box27686_25_gram1913_run0.bind (run row27686Orientation.signs 32 0x98b6967597837692956287a19671957197318621762192a0a940984096b861a5917481939783827391738073769287a1847187419031a6218621984061a58193978382739173807387a184718741a621)) = box27686_25_gram1913_run32 := by decide +kernel

private def box27686_25_gram1913_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1913_run32.bind (run row27686Orientation.signs 8 0x98b6967597837692956287a196719571))).map Grid.toRows)
private def box27686_25_gram1913_run64 : Option (Grid 12) := box27686_25_gram1913_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1913_run64_eq : (box27686_25_gram1913_run32.bind (run row27686Orientation.signs 8 0x98b6967597837692956287a196719571)) = box27686_25_gram1913_run64 := by decide +kernel

private theorem box27686_25_gram1913_run : box27686_25_gram1911_right.bind (run row27686Orientation.signs 72 0x98b6967597837692956287a19671957197318621762192a0a940984096b861a5917481939783827391738073769287a1847187419031a6218621984061a58193978382739173807387a184718741a621974061a5917492a381939783a273527391732173a6539043635287a1403192a03270a94084938193a98397835273a073914390436372a3715371437170313270) = box27686_25_gram1913_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x98b6967597837692956287a19671957197318621762192a0a940984096b861a5917481939783827391738073769287a1847187419031a6218621984061a58193978382739173807387a184718741a621974061a5917492a381939783a273527391732173a6539043635287a1403192a03270a94084938193a98397835273a073914390436372a3715371437170313270 box27686_25_gram1913_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x98b6967597837692956287a19671957197318621762192a0a940984096b861a5917481939783827391738073769287a1847187419031a6218621984061a58193978382739173807387a184718741a621 box27686_25_gram1913_run32_eq (box27686_25_gram1913_run64_eq))

def box27686_25_gram1913 : Tree 12 := .close 72 0x98b6967597837692956287a19671957197318621762192a0a940984096b861a5917481939783827391738073769287a1847187419031a6218621984061a58193978382739173807387a184718741a621974061a5917492a381939783a273527391732173a6539043635287a1403192a03270a94084938193a98397835273a073914390436372a3715371437170313270
private theorem box27686_25_gram1913_checked : box27686_25_gram1913.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1911_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1913_run (by decide +kernel)

def box27686_25_gram1911 : Tree 12 := .split 33 0x98408073847187a18193984080737653637287a184a1847181939840847184a0a94084938193a983984084938073984084a7a67587a3a073807387a175a1a471a371 3 7 (61007627871623) box27686_25_gram1912 box27686_25_gram1913
private theorem box27686_25_gram1911_checked : box27686_25_gram1911.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1910_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1911_run box27686_25_gram1911_left_eq box27686_25_gram1911_right_eq box27686_25_gram1912_checked box27686_25_gram1913_checked

private def box27686_25_gram1914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1910_right.bind (run row27686Orientation.signs 8 0x76a2a67587a3a27387a175a1a471a371))).map Grid.toRows)
private def box27686_25_gram1914_run0 : Option (Grid 12) := box27686_25_gram1914_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1914_run0_eq : (box27686_25_gram1910_right.bind (run row27686Orientation.signs 8 0x76a2a67587a3a27387a175a1a471a371)) = box27686_25_gram1914_run0 := by decide +kernel

private theorem box27686_25_gram1914_run : box27686_25_gram1910_right.bind (run row27686Orientation.signs 8 0x76a2a67587a3a27387a175a1a471a371) = box27686_25_gram1914_run0 :=
  box27686_25_gram1914_run0_eq

private def box27686_25_gram1914_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1914_run0 0 0 3 7 (61007627871623) false).map Grid.toRows)
private def box27686_25_gram1914_left : Option (Grid 12) := box27686_25_gram1914_leftRows.map Grid.ofRows
private theorem box27686_25_gram1914_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1914_run0 0 0 3 7 (61007627871623) false = box27686_25_gram1914_left := by decide +kernel

private def box27686_25_gram1914_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1914_run0 0 0 3 7 (61007627871623) true).map Grid.toRows)
private def box27686_25_gram1914_right : Option (Grid 12) := box27686_25_gram1914_rightRows.map Grid.ofRows
private theorem box27686_25_gram1914_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1914_run0 0 0 3 7 (61007627871623) true = box27686_25_gram1914_right := by decide +kernel

private def box27686_25_gram1915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1914_left.bind (run row27686Orientation.signs 32 0x826186b996b898b661a59671a62186217621984096b861a5827376a287a18471a621862161a58193a62198409740914061a584939783a273827321738073a653914390436352847140313270984084a743a787a35273807390436372a37153714371973170313270))).map Grid.toRows)
private def box27686_25_gram1915_run0 : Option (Grid 12) := box27686_25_gram1915_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1915_run0_eq : (box27686_25_gram1914_left.bind (run row27686Orientation.signs 32 0x826186b996b898b661a59671a62186217621984096b861a5827376a287a18471a621862161a58193a62198409740914061a584939783a273827321738073a653914390436352847140313270984084a743a787a35273807390436372a37153714371973170313270)) = box27686_25_gram1915_run0 := by decide +kernel

private def box27686_25_gram1915_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1915_run0.bind (run row27686Orientation.signs 20 0x826186b996b898b661a59671a62186217621984096b861a5827376a287a18471a621862161a58193))).map Grid.toRows)
private def box27686_25_gram1915_run32 : Option (Grid 12) := box27686_25_gram1915_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1915_run32_eq : (box27686_25_gram1915_run0.bind (run row27686Orientation.signs 20 0x826186b996b898b661a59671a62186217621984096b861a5827376a287a18471a621862161a58193)) = box27686_25_gram1915_run32 := by decide +kernel

private theorem box27686_25_gram1915_run : box27686_25_gram1914_left.bind (run row27686Orientation.signs 52 0x826186b996b898b661a59671a62186217621984096b861a5827376a287a18471a621862161a58193a62198409740914061a584939783a273827321738073a653914390436352847140313270984084a743a787a35273807390436372a37153714371973170313270) = box27686_25_gram1915_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x826186b996b898b661a59671a62186217621984096b861a5827376a287a18471a621862161a58193a62198409740914061a584939783a273827321738073a653914390436352847140313270984084a743a787a35273807390436372a37153714371973170313270 box27686_25_gram1915_run0_eq (box27686_25_gram1915_run32_eq)

def box27686_25_gram1915 : Tree 12 := .close 52 0x826186b996b898b661a59671a62186217621984096b861a5827376a287a18471a621862161a58193a62198409740914061a584939783a273827321738073a653914390436352847140313270984084a743a787a35273807390436372a37153714371973170313270
private theorem box27686_25_gram1915_checked : box27686_25_gram1915.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1914_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1915_run (by decide +kernel)

private def box27686_25_gram1916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1914_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b8967561758193967186217621984061a58073769287a18471a62161a596a392a3819363529571a62192a0a9409840974061a58493a983a2738273527321738073a653914390436352847140313270984084a743a787a35273a07380736372a072a37163715371973170313270))).map Grid.toRows)
private def box27686_25_gram1916_run0 : Option (Grid 12) := box27686_25_gram1916_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1916_run0_eq : (box27686_25_gram1914_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b8967561758193967186217621984061a58073769287a18471a62161a596a392a3819363529571a62192a0a9409840974061a58493a983a2738273527321738073a653914390436352847140313270984084a743a787a35273a07380736372a072a37163715371973170313270)) = box27686_25_gram1916_run0 := by decide +kernel

private def box27686_25_gram1916_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1916_run0.bind (run row27686Orientation.signs 28 0x98b696718621762186b996b8967561758193967186217621984061a58073769287a18471a62161a596a392a3819363529571a62192a0a940))).map Grid.toRows)
private def box27686_25_gram1916_run32 : Option (Grid 12) := box27686_25_gram1916_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1916_run32_eq : (box27686_25_gram1916_run0.bind (run row27686Orientation.signs 28 0x98b696718621762186b996b8967561758193967186217621984061a58073769287a18471a62161a596a392a3819363529571a62192a0a940)) = box27686_25_gram1916_run32 := by decide +kernel

private theorem box27686_25_gram1916_run : box27686_25_gram1914_right.bind (run row27686Orientation.signs 60 0x98b696718621762186b996b8967561758193967186217621984061a58073769287a18471a62161a596a392a3819363529571a62192a0a9409840974061a58493a983a2738273527321738073a653914390436352847140313270984084a743a787a35273a07380736372a072a37163715371973170313270) = box27686_25_gram1916_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x98b696718621762186b996b8967561758193967186217621984061a58073769287a18471a62161a596a392a3819363529571a62192a0a9409840974061a58493a983a2738273527321738073a653914390436352847140313270984084a743a787a35273a07380736372a072a37163715371973170313270 box27686_25_gram1916_run0_eq (box27686_25_gram1916_run32_eq)

def box27686_25_gram1916 : Tree 12 := .close 60 0x98b696718621762186b996b8967561758193967186217621984061a58073769287a18471a62161a596a392a3819363529571a62192a0a9409840974061a58493a983a2738273527321738073a653914390436352847140313270984084a743a787a35273a07380736372a072a37163715371973170313270
private theorem box27686_25_gram1916_checked : box27686_25_gram1916.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1914_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1916_run (by decide +kernel)

def box27686_25_gram1914 : Tree 12 := .split 8 0x76a2a67587a3a27387a175a1a471a371 3 7 (61007627871623) box27686_25_gram1915 box27686_25_gram1916
private theorem box27686_25_gram1914_checked : box27686_25_gram1914.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1910_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1914_run box27686_25_gram1914_left_eq box27686_25_gram1914_right_eq box27686_25_gram1915_checked box27686_25_gram1916_checked

def box27686_25_gram1910 : Tree 12 := .split 7 0x9140403132709143637143717031 1 10 (128847213238437) box27686_25_gram1911 box27686_25_gram1914
private theorem box27686_25_gram1910_checked : box27686_25_gram1910.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1909_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1910_run box27686_25_gram1910_left_eq box27686_25_gram1910_right_eq box27686_25_gram1911_checked box27686_25_gram1914_checked

private def box27686_25_gram1917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1909_right.bind (run row27686Orientation.signs 6 0x637276536372327043717031))).map Grid.toRows)
private def box27686_25_gram1917_run0 : Option (Grid 12) := box27686_25_gram1917_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1917_run0_eq : (box27686_25_gram1909_right.bind (run row27686Orientation.signs 6 0x637276536372327043717031)) = box27686_25_gram1917_run0 := by decide +kernel

private theorem box27686_25_gram1917_run : box27686_25_gram1909_right.bind (run row27686Orientation.signs 6 0x637276536372327043717031) = box27686_25_gram1917_run0 :=
  box27686_25_gram1917_run0_eq

private def box27686_25_gram1917_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1917_run0 0 0 1 10 (128847213238437) false).map Grid.toRows)
private def box27686_25_gram1917_left : Option (Grid 12) := box27686_25_gram1917_leftRows.map Grid.ofRows
private theorem box27686_25_gram1917_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1917_run0 0 0 1 10 (128847213238437) false = box27686_25_gram1917_left := by decide +kernel

private def box27686_25_gram1917_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1917_run0 0 0 1 10 (128847213238437) true).map Grid.toRows)
private def box27686_25_gram1917_right : Option (Grid 12) := box27686_25_gram1917_rightRows.map Grid.ofRows
private theorem box27686_25_gram1917_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1917_run0 0 0 1 10 (128847213238437) true = box27686_25_gram1917_right := by decide +kernel

private def box27686_25_gram1918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1917_left.bind (run row27686Orientation.signs 12 0x527387a132707051503150735371403187a375a1a471a371))).map Grid.toRows)
private def box27686_25_gram1918_run0 : Option (Grid 12) := box27686_25_gram1918_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1918_run0_eq : (box27686_25_gram1917_left.bind (run row27686Orientation.signs 12 0x527387a132707051503150735371403187a375a1a471a371)) = box27686_25_gram1918_run0 := by decide +kernel

private theorem box27686_25_gram1918_run : box27686_25_gram1917_left.bind (run row27686Orientation.signs 12 0x527387a132707051503150735371403187a375a1a471a371) = box27686_25_gram1918_run0 :=
  box27686_25_gram1918_run0_eq

private def box27686_25_gram1918_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1918_run0 0 0 3 7 (61007627871623) false).map Grid.toRows)
private def box27686_25_gram1918_left : Option (Grid 12) := box27686_25_gram1918_leftRows.map Grid.ofRows
private theorem box27686_25_gram1918_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1918_run0 0 0 3 7 (61007627871623) false = box27686_25_gram1918_left := by decide +kernel

private def box27686_25_gram1918_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1918_run0 0 0 3 7 (61007627871623) true).map Grid.toRows)
private def box27686_25_gram1918_right : Option (Grid 12) := box27686_25_gram1918_rightRows.map Grid.ofRows
private theorem box27686_25_gram1918_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1918_run0 0 0 3 7 (61007627871623) true = box27686_25_gram1918_right := by decide +kernel

private def box27686_25_gram1919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1918_left.bind (run row27686Orientation.signs 32 0x98b698a3a98396718621762186b996b8617581939671973186217621a940984061a584939783827381732173a0738073a653765391439043635287a18471705150313270984084a743a787a3527381738073a371537170313270))).map Grid.toRows)
private def box27686_25_gram1919_run0 : Option (Grid 12) := box27686_25_gram1919_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1919_run0_eq : (box27686_25_gram1918_left.bind (run row27686Orientation.signs 32 0x98b698a3a98396718621762186b996b8617581939671973186217621a940984061a584939783827381732173a0738073a653765391439043635287a18471705150313270984084a743a787a3527381738073a371537170313270)) = box27686_25_gram1919_run0 := by decide +kernel

private def box27686_25_gram1919_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1919_run0.bind (run row27686Orientation.signs 13 0x98b698a3a98396718621762186b996b861758193967197318621))).map Grid.toRows)
private def box27686_25_gram1919_run32 : Option (Grid 12) := box27686_25_gram1919_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1919_run32_eq : (box27686_25_gram1919_run0.bind (run row27686Orientation.signs 13 0x98b698a3a98396718621762186b996b861758193967197318621)) = box27686_25_gram1919_run32 := by decide +kernel

private theorem box27686_25_gram1919_run : box27686_25_gram1918_left.bind (run row27686Orientation.signs 45 0x98b698a3a98396718621762186b996b8617581939671973186217621a940984061a584939783827381732173a0738073a653765391439043635287a18471705150313270984084a743a787a3527381738073a371537170313270) = box27686_25_gram1919_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x98b698a3a98396718621762186b996b8617581939671973186217621a940984061a584939783827381732173a0738073a653765391439043635287a18471705150313270984084a743a787a3527381738073a371537170313270 box27686_25_gram1919_run0_eq (box27686_25_gram1919_run32_eq)

def box27686_25_gram1919 : Tree 12 := .close 45 0x98b698a3a98396718621762186b996b8617581939671973186217621a940984061a584939783827381732173a0738073a653765391439043635287a18471705150313270984084a743a787a3527381738073a371537170313270
private theorem box27686_25_gram1919_checked : box27686_25_gram1919.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1918_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1919_run (by decide +kernel)

private def box27686_25_gram1920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1918_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b8617581939671973186217621984061a5849381939783827321738073765391439043635284714031a62184a03270984084a743a761a587a3a273527381732173a0738073a653a0726352a371537170313270))).map Grid.toRows)
private def box27686_25_gram1920_run0 : Option (Grid 12) := box27686_25_gram1920_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1920_run0_eq : (box27686_25_gram1918_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b8617581939671973186217621984061a5849381939783827321738073765391439043635284714031a62184a03270984084a743a761a587a3a273527381732173a0738073a653a0726352a371537170313270)) = box27686_25_gram1920_run0 := by decide +kernel

private def box27686_25_gram1920_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1920_run0.bind (run row27686Orientation.signs 15 0x98b696718621762186b996b8617581939671973186217621984061a58493))).map Grid.toRows)
private def box27686_25_gram1920_run32 : Option (Grid 12) := box27686_25_gram1920_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1920_run32_eq : (box27686_25_gram1920_run0.bind (run row27686Orientation.signs 15 0x98b696718621762186b996b8617581939671973186217621984061a58493)) = box27686_25_gram1920_run32 := by decide +kernel

private theorem box27686_25_gram1920_run : box27686_25_gram1918_right.bind (run row27686Orientation.signs 47 0x98b696718621762186b996b8617581939671973186217621984061a5849381939783827321738073765391439043635284714031a62184a03270984084a743a761a587a3a273527381732173a0738073a653a0726352a371537170313270) = box27686_25_gram1920_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x98b696718621762186b996b8617581939671973186217621984061a5849381939783827321738073765391439043635284714031a62184a03270984084a743a761a587a3a273527381732173a0738073a653a0726352a371537170313270 box27686_25_gram1920_run0_eq (box27686_25_gram1920_run32_eq)

def box27686_25_gram1920 : Tree 12 := .close 47 0x98b696718621762186b996b8617581939671973186217621984061a5849381939783827321738073765391439043635284714031a62184a03270984084a743a761a587a3a273527381732173a0738073a653a0726352a371537170313270
private theorem box27686_25_gram1920_checked : box27686_25_gram1920.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1918_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1920_run (by decide +kernel)

def box27686_25_gram1918 : Tree 12 := .split 12 0x527387a132707051503150735371403187a375a1a471a371 3 7 (61007627871623) box27686_25_gram1919 box27686_25_gram1920
private theorem box27686_25_gram1918_checked : box27686_25_gram1918.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1917_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1918_run box27686_25_gram1918_left_eq box27686_25_gram1918_right_eq box27686_25_gram1919_checked box27686_25_gram1920_checked

private def box27686_25_gram1921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1917_right.bind (run row27686Orientation.signs 8 0x5273705150315073537187a175a1a471))).map Grid.toRows)
private def box27686_25_gram1921_run0 : Option (Grid 12) := box27686_25_gram1921_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1921_run0_eq : (box27686_25_gram1917_right.bind (run row27686Orientation.signs 8 0x5273705150315073537187a175a1a471)) = box27686_25_gram1921_run0 := by decide +kernel

private theorem box27686_25_gram1921_run : box27686_25_gram1917_right.bind (run row27686Orientation.signs 8 0x5273705150315073537187a175a1a471) = box27686_25_gram1921_run0 :=
  box27686_25_gram1921_run0_eq

private def box27686_25_gram1921_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1921_run0 0 0 3 7 (61007627871623) false).map Grid.toRows)
private def box27686_25_gram1921_left : Option (Grid 12) := box27686_25_gram1921_leftRows.map Grid.ofRows
private theorem box27686_25_gram1921_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1921_run0 0 0 3 7 (61007627871623) false = box27686_25_gram1921_left := by decide +kernel

private def box27686_25_gram1921_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1921_run0 0 0 3 7 (61007627871623) true).map Grid.toRows)
private def box27686_25_gram1921_right : Option (Grid 12) := box27686_25_gram1921_rightRows.map Grid.ofRows
private theorem box27686_25_gram1921_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1921_run0 0 0 3 7 (61007627871623) true = box27686_25_gram1921_right := by decide +kernel

private def box27686_25_gram1922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1921_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b66175967186217621984084a76175827381732173807387a182a197317621327061a58173217391439043705150314031a621327043a761a587a3a2732173a65376536352a3715371437170313270))).map Grid.toRows)
private def box27686_25_gram1922_run0 : Option (Grid 12) := box27686_25_gram1922_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1922_run0_eq : (box27686_25_gram1921_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b66175967186217621984084a76175827381732173807387a182a197317621327061a58173217391439043705150314031a621327043a761a587a3a2732173a65376536352a3715371437170313270)) = box27686_25_gram1922_run0 := by decide +kernel

private def box27686_25_gram1922_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1922_run0.bind (run row27686Orientation.signs 13 0x81628132826186b996b898b66175967186217621984084a76175))).map Grid.toRows)
private def box27686_25_gram1922_run32 : Option (Grid 12) := box27686_25_gram1922_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1922_run32_eq : (box27686_25_gram1922_run0.bind (run row27686Orientation.signs 13 0x81628132826186b996b898b66175967186217621984084a76175)) = box27686_25_gram1922_run32 := by decide +kernel

private theorem box27686_25_gram1922_run : box27686_25_gram1921_left.bind (run row27686Orientation.signs 45 0x81628132826186b996b898b66175967186217621984084a76175827381732173807387a182a197317621327061a58173217391439043705150314031a621327043a761a587a3a2732173a65376536352a3715371437170313270) = box27686_25_gram1922_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x81628132826186b996b898b66175967186217621984084a76175827381732173807387a182a197317621327061a58173217391439043705150314031a621327043a761a587a3a2732173a65376536352a3715371437170313270 box27686_25_gram1922_run0_eq (box27686_25_gram1922_run32_eq)

def box27686_25_gram1922 : Tree 12 := .close 45 0x81628132826186b996b898b66175967186217621984084a76175827381732173807387a182a197317621327061a58173217391439043705150314031a621327043a761a587a3a2732173a65376536352a3715371437170313270
private theorem box27686_25_gram1922_checked : box27686_25_gram1922.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1921_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1922_run (by decide +kernel)

private def box27686_25_gram1923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1921_right.bind (run row27686Orientation.signs 32 0x826186b996b898b66175984396718471862176216175849381939731762184a0984061a582732173807391439043a05150314031a621327084a743a761a587a3a2732173a6537653a0726352a371537170313270))).map Grid.toRows)
private def box27686_25_gram1923_run0 : Option (Grid 12) := box27686_25_gram1923_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1923_run0_eq : (box27686_25_gram1921_right.bind (run row27686Orientation.signs 32 0x826186b996b898b66175984396718471862176216175849381939731762184a0984061a582732173807391439043a05150314031a621327084a743a761a587a3a2732173a6537653a0726352a371537170313270)) = box27686_25_gram1923_run0 := by decide +kernel

private def box27686_25_gram1923_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1923_run0.bind (run row27686Orientation.signs 10 0x826186b996b898b6617598439671847186217621))).map Grid.toRows)
private def box27686_25_gram1923_run32 : Option (Grid 12) := box27686_25_gram1923_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1923_run32_eq : (box27686_25_gram1923_run0.bind (run row27686Orientation.signs 10 0x826186b996b898b6617598439671847186217621)) = box27686_25_gram1923_run32 := by decide +kernel

private theorem box27686_25_gram1923_run : box27686_25_gram1921_right.bind (run row27686Orientation.signs 42 0x826186b996b898b66175984396718471862176216175849381939731762184a0984061a582732173807391439043a05150314031a621327084a743a761a587a3a2732173a6537653a0726352a371537170313270) = box27686_25_gram1923_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x826186b996b898b66175984396718471862176216175849381939731762184a0984061a582732173807391439043a05150314031a621327084a743a761a587a3a2732173a6537653a0726352a371537170313270 box27686_25_gram1923_run0_eq (box27686_25_gram1923_run32_eq)

def box27686_25_gram1923 : Tree 12 := .close 42 0x826186b996b898b66175984396718471862176216175849381939731762184a0984061a582732173807391439043a05150314031a621327084a743a761a587a3a2732173a6537653a0726352a371537170313270
private theorem box27686_25_gram1923_checked : box27686_25_gram1923.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1921_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1923_run (by decide +kernel)

def box27686_25_gram1921 : Tree 12 := .split 8 0x5273705150315073537187a175a1a471 3 7 (61007627871623) box27686_25_gram1922 box27686_25_gram1923
private theorem box27686_25_gram1921_checked : box27686_25_gram1921.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1917_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1921_run box27686_25_gram1921_left_eq box27686_25_gram1921_right_eq box27686_25_gram1922_checked box27686_25_gram1923_checked

def box27686_25_gram1917 : Tree 12 := .split 6 0x637276536372327043717031 1 10 (128847213238437) box27686_25_gram1918 box27686_25_gram1921
private theorem box27686_25_gram1917_checked : box27686_25_gram1917.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1909_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1917_run box27686_25_gram1917_left_eq box27686_25_gram1917_right_eq box27686_25_gram1918_checked box27686_25_gram1921_checked

def box27686_25_gram1909 : Tree 12 := .split 2 0x92303270 1 7 (-61157902896872) box27686_25_gram1910 box27686_25_gram1917
theorem box27686_25_gram1909_checked : box27686_25_gram1909.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1893_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1909_run box27686_25_gram1909_left_eq box27686_25_gram1909_right_eq box27686_25_gram1910_checked box27686_25_gram1917_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
