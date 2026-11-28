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
private def box27686_24_gram2032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2016_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_24_gram2032_run0 : Option (Grid 12) := box27686_24_gram2032_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2032_run0_eq : (box27686_24_gram2016_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_24_gram2032_run0 := by decide +kernel

private theorem box27686_24_gram2032_run : box27686_24_gram2016_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_24_gram2032_run0 :=
  box27686_24_gram2032_run0_eq

private def box27686_24_gram2032_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2032_run0 0 0 1 10 (151587809946824) false).map Grid.toRows)
private def box27686_24_gram2032_left : Option (Grid 12) := box27686_24_gram2032_leftRows.map Grid.ofRows
private theorem box27686_24_gram2032_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2032_run0 0 0 1 10 (151587809946824) false = box27686_24_gram2032_left := by decide +kernel

private def box27686_24_gram2032_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2032_run0 0 0 1 10 (151587809946824) true).map Grid.toRows)
private def box27686_24_gram2032_right : Option (Grid 12) := box27686_24_gram2032_rightRows.map Grid.ofRows
private theorem box27686_24_gram2032_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2032_run0 0 0 1 10 (151587809946824) true = box27686_24_gram2032_right := by decide +kernel

private def box27686_24_gram2033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2032_left.bind (run row27686Orientation.signs 2 0x507375a1))).map Grid.toRows)
private def box27686_24_gram2033_run0 : Option (Grid 12) := box27686_24_gram2033_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2033_run0_eq : (box27686_24_gram2032_left.bind (run row27686Orientation.signs 2 0x507375a1)) = box27686_24_gram2033_run0 := by decide +kernel

private theorem box27686_24_gram2033_run : box27686_24_gram2032_left.bind (run row27686Orientation.signs 2 0x507375a1) = box27686_24_gram2033_run0 :=
  box27686_24_gram2033_run0_eq

private def box27686_24_gram2033_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2033_run0 0 0 1 7 (-60678974701468) false).map Grid.toRows)
private def box27686_24_gram2033_left : Option (Grid 12) := box27686_24_gram2033_leftRows.map Grid.ofRows
private theorem box27686_24_gram2033_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2033_run0 0 0 1 7 (-60678974701468) false = box27686_24_gram2033_left := by decide +kernel

private def box27686_24_gram2033_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2033_run0 0 0 1 7 (-60678974701468) true).map Grid.toRows)
private def box27686_24_gram2033_right : Option (Grid 12) := box27686_24_gram2033_rightRows.map Grid.ofRows
private theorem box27686_24_gram2033_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2033_run0 0 0 1 7 (-60678974701468) true = box27686_24_gram2033_right := by decide +kernel

private def box27686_24_gram2034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2033_left.bind (run row27686Orientation.signs 12 0x76536372705197315031327032a775a1a471a37153717031))).map Grid.toRows)
private def box27686_24_gram2034_run0 : Option (Grid 12) := box27686_24_gram2034_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2034_run0_eq : (box27686_24_gram2033_left.bind (run row27686Orientation.signs 12 0x76536372705197315031327032a775a1a471a37153717031)) = box27686_24_gram2034_run0 := by decide +kernel

private theorem box27686_24_gram2034_run : box27686_24_gram2033_left.bind (run row27686Orientation.signs 12 0x76536372705197315031327032a775a1a471a37153717031) = box27686_24_gram2034_run0 :=
  box27686_24_gram2034_run0_eq

private def box27686_24_gram2034_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2034_run0 0 0 3 7 (84280726046032) false).map Grid.toRows)
private def box27686_24_gram2034_left : Option (Grid 12) := box27686_24_gram2034_leftRows.map Grid.ofRows
private theorem box27686_24_gram2034_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2034_run0 0 0 3 7 (84280726046032) false = box27686_24_gram2034_left := by decide +kernel

private def box27686_24_gram2034_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2034_run0 0 0 3 7 (84280726046032) true).map Grid.toRows)
private def box27686_24_gram2034_right : Option (Grid 12) := box27686_24_gram2034_rightRows.map Grid.ofRows
private theorem box27686_24_gram2034_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2034_run0 0 0 3 7 (84280726046032) true = box27686_24_gram2034_right := by decide +kernel

private def box27686_24_gram2035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2034_left.bind (run row27686Orientation.signs 32 0x21a7a283a273826186b996b898b661a5a67196718621762186b998b661a5a67196718621762186b961759671762161758193762198409740213061a582738073a65376539143904363524031327084a743a732a787a352736372a371537170313270))).map Grid.toRows)
private def box27686_24_gram2035_run0 : Option (Grid 12) := box27686_24_gram2035_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2035_run0_eq : (box27686_24_gram2034_left.bind (run row27686Orientation.signs 32 0x21a7a283a273826186b996b898b661a5a67196718621762186b998b661a5a67196718621762186b961759671762161758193762198409740213061a582738073a65376539143904363524031327084a743a732a787a352736372a371537170313270)) = box27686_24_gram2035_run0 := by decide +kernel

private def box27686_24_gram2035_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2035_run0.bind (run row27686Orientation.signs 17 0x21a7a283a273826186b996b898b661a5a67196718621762186b998b661a5a6719671))).map Grid.toRows)
private def box27686_24_gram2035_run32 : Option (Grid 12) := box27686_24_gram2035_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2035_run32_eq : (box27686_24_gram2035_run0.bind (run row27686Orientation.signs 17 0x21a7a283a273826186b996b898b661a5a67196718621762186b998b661a5a6719671)) = box27686_24_gram2035_run32 := by decide +kernel

private theorem box27686_24_gram2035_run : box27686_24_gram2034_left.bind (run row27686Orientation.signs 49 0x21a7a283a273826186b996b898b661a5a67196718621762186b998b661a5a67196718621762186b961759671762161758193762198409740213061a582738073a65376539143904363524031327084a743a732a787a352736372a371537170313270) = box27686_24_gram2035_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x21a7a283a273826186b996b898b661a5a67196718621762186b998b661a5a67196718621762186b961759671762161758193762198409740213061a582738073a65376539143904363524031327084a743a732a787a352736372a371537170313270 box27686_24_gram2035_run0_eq (box27686_24_gram2035_run32_eq)

def box27686_24_gram2035 : Tree 12 := .close 49 0x21a7a283a273826186b996b898b661a5a67196718621762186b998b661a5a67196718621762186b961759671762161758193762198409740213061a582738073a65376539143904363524031327084a743a732a787a352736372a371537170313270
private theorem box27686_24_gram2035_checked : box27686_24_gram2035.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2034_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2035_run (by decide +kernel)

private def box27686_24_gram2036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2034_right.bind (run row27686Orientation.signs 32 0x96b898b6967186217621984086b996b884a798b661a581938073a671967187618621762186b998b661a58193a671967186217621984086b99675617581939571762198a084a0a9409740213061a582738073a6537653914390436352a05150314031327084a743a732a787a3a27352736372a3715371327170313270))).map Grid.toRows)
private def box27686_24_gram2036_run0 : Option (Grid 12) := box27686_24_gram2036_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2036_run0_eq : (box27686_24_gram2034_right.bind (run row27686Orientation.signs 32 0x96b898b6967186217621984086b996b884a798b661a581938073a671967187618621762186b998b661a58193a671967186217621984086b99675617581939571762198a084a0a9409740213061a582738073a6537653914390436352a05150314031327084a743a732a787a3a27352736372a3715371327170313270)) = box27686_24_gram2036_run0 := by decide +kernel

private def box27686_24_gram2036_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2036_run0.bind (run row27686Orientation.signs 30 0x96b898b6967186217621984086b996b884a798b661a581938073a671967187618621762186b998b661a58193a671967186217621984086b996756175))).map Grid.toRows)
private def box27686_24_gram2036_run32 : Option (Grid 12) := box27686_24_gram2036_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2036_run32_eq : (box27686_24_gram2036_run0.bind (run row27686Orientation.signs 30 0x96b898b6967186217621984086b996b884a798b661a581938073a671967187618621762186b998b661a58193a671967186217621984086b996756175)) = box27686_24_gram2036_run32 := by decide +kernel

private theorem box27686_24_gram2036_run : box27686_24_gram2034_right.bind (run row27686Orientation.signs 62 0x96b898b6967186217621984086b996b884a798b661a581938073a671967187618621762186b998b661a58193a671967186217621984086b99675617581939571762198a084a0a9409740213061a582738073a6537653914390436352a05150314031327084a743a732a787a3a27352736372a3715371327170313270) = box27686_24_gram2036_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x96b898b6967186217621984086b996b884a798b661a581938073a671967187618621762186b998b661a58193a671967186217621984086b99675617581939571762198a084a0a9409740213061a582738073a6537653914390436352a05150314031327084a743a732a787a3a27352736372a3715371327170313270 box27686_24_gram2036_run0_eq (box27686_24_gram2036_run32_eq)

def box27686_24_gram2036 : Tree 12 := .close 62 0x96b898b6967186217621984086b996b884a798b661a581938073a671967187618621762186b998b661a58193a671967186217621984086b99675617581939571762198a084a0a9409740213061a582738073a6537653914390436352a05150314031327084a743a732a787a3a27352736372a3715371327170313270
private theorem box27686_24_gram2036_checked : box27686_24_gram2036.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2034_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2036_run (by decide +kernel)

def box27686_24_gram2034 : Tree 12 := .split 12 0x76536372705197315031327032a775a1a471a37153717031 3 7 (84280726046032) box27686_24_gram2035 box27686_24_gram2036
private theorem box27686_24_gram2034_checked : box27686_24_gram2034.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2033_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2034_run box27686_24_gram2034_left_eq box27686_24_gram2034_right_eq box27686_24_gram2035_checked box27686_24_gram2036_checked

private def box27686_24_gram2037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2033_right.bind (run row27686Orientation.signs 12 0x70a26372a0515031a2735371327032a775a1a471a3717031))).map Grid.toRows)
private def box27686_24_gram2037_run0 : Option (Grid 12) := box27686_24_gram2037_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2037_run0_eq : (box27686_24_gram2033_right.bind (run row27686Orientation.signs 12 0x70a26372a0515031a2735371327032a775a1a471a3717031)) = box27686_24_gram2037_run0 := by decide +kernel

private theorem box27686_24_gram2037_run : box27686_24_gram2033_right.bind (run row27686Orientation.signs 12 0x70a26372a0515031a2735371327032a775a1a471a3717031) = box27686_24_gram2037_run0 :=
  box27686_24_gram2037_run0_eq

private def box27686_24_gram2037_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2037_run0 0 0 3 7 (84280726046032) false).map Grid.toRows)
private def box27686_24_gram2037_left : Option (Grid 12) := box27686_24_gram2037_leftRows.map Grid.ofRows
private theorem box27686_24_gram2037_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2037_run0 0 0 3 7 (84280726046032) false = box27686_24_gram2037_left := by decide +kernel

private def box27686_24_gram2037_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2037_run0 0 0 3 7 (84280726046032) true).map Grid.toRows)
private def box27686_24_gram2037_right : Option (Grid 12) := box27686_24_gram2037_rightRows.map Grid.ofRows
private theorem box27686_24_gram2037_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2037_run0 0 0 3 7 (84280726046032) true = box27686_24_gram2037_right := by decide +kernel

private def box27686_24_gram2038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2037_left.bind (run row27686Orientation.signs 32 0x96b898b6967197318621762198a0213086b921a798b661a5867382738073914382a1a6719671637197317621632198a032a0a9409740213043a7617587a380a3a27380739143a3724031762132a0213043a721a761a587a3a273a6537653a3726352a051503132a032a7a2735273a072a371537170313270))).map Grid.toRows)
private def box27686_24_gram2038_run0 : Option (Grid 12) := box27686_24_gram2038_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2038_run0_eq : (box27686_24_gram2037_left.bind (run row27686Orientation.signs 32 0x96b898b6967197318621762198a0213086b921a798b661a5867382738073914382a1a6719671637197317621632198a032a0a9409740213043a7617587a380a3a27380739143a3724031762132a0213043a721a761a587a3a273a6537653a3726352a051503132a032a7a2735273a072a371537170313270)) = box27686_24_gram2038_run0 := by decide +kernel

private def box27686_24_gram2038_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2038_run0.bind (run row27686Orientation.signs 28 0x96b898b6967197318621762198a0213086b921a798b661a5867382738073914382a1a6719671637197317621632198a032a0a94097402130))).map Grid.toRows)
private def box27686_24_gram2038_run32 : Option (Grid 12) := box27686_24_gram2038_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2038_run32_eq : (box27686_24_gram2038_run0.bind (run row27686Orientation.signs 28 0x96b898b6967197318621762198a0213086b921a798b661a5867382738073914382a1a6719671637197317621632198a032a0a94097402130)) = box27686_24_gram2038_run32 := by decide +kernel

private theorem box27686_24_gram2038_run : box27686_24_gram2037_left.bind (run row27686Orientation.signs 60 0x96b898b6967197318621762198a0213086b921a798b661a5867382738073914382a1a6719671637197317621632198a032a0a9409740213043a7617587a380a3a27380739143a3724031762132a0213043a721a761a587a3a273a6537653a3726352a051503132a032a7a2735273a072a371537170313270) = box27686_24_gram2038_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x96b898b6967197318621762198a0213086b921a798b661a5867382738073914382a1a6719671637197317621632198a032a0a9409740213043a7617587a380a3a27380739143a3724031762132a0213043a721a761a587a3a273a6537653a3726352a051503132a032a7a2735273a072a371537170313270 box27686_24_gram2038_run0_eq (box27686_24_gram2038_run32_eq)

def box27686_24_gram2038 : Tree 12 := .close 60 0x96b898b6967197318621762198a0213086b921a798b661a5867382738073914382a1a6719671637197317621632198a032a0a9409740213043a7617587a380a3a27380739143a3724031762132a0213043a721a761a587a3a273a6537653a3726352a051503132a032a7a2735273a072a371537170313270
private theorem box27686_24_gram2038_checked : box27686_24_gram2038.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2037_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2038_run (by decide +kernel)

private def box27686_24_gram2039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2037_right.bind (run row27686Orientation.signs 32 0x96b898b686a38673a3729671a6217621a321632198a0a94097402130321021a7617587a380a3a273a07380739143a3727032403176212130321043a721a761a5a2737653a372a6213270213032a721a761a587a3a273a072a371973170313270))).map Grid.toRows)
private def box27686_24_gram2039_run0 : Option (Grid 12) := box27686_24_gram2039_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2039_run0_eq : (box27686_24_gram2037_right.bind (run row27686Orientation.signs 32 0x96b898b686a38673a3729671a6217621a321632198a0a94097402130321021a7617587a380a3a273a07380739143a3727032403176212130321043a721a761a5a2737653a372a6213270213032a721a761a587a3a273a072a371973170313270)) = box27686_24_gram2039_run0 := by decide +kernel

private def box27686_24_gram2039_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2039_run0.bind (run row27686Orientation.signs 16 0x96b898b686a38673a3729671a6217621a321632198a0a94097402130321021a7))).map Grid.toRows)
private def box27686_24_gram2039_run32 : Option (Grid 12) := box27686_24_gram2039_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2039_run32_eq : (box27686_24_gram2039_run0.bind (run row27686Orientation.signs 16 0x96b898b686a38673a3729671a6217621a321632198a0a94097402130321021a7)) = box27686_24_gram2039_run32 := by decide +kernel

private theorem box27686_24_gram2039_run : box27686_24_gram2037_right.bind (run row27686Orientation.signs 48 0x96b898b686a38673a3729671a6217621a321632198a0a94097402130321021a7617587a380a3a273a07380739143a3727032403176212130321043a721a761a5a2737653a372a6213270213032a721a761a587a3a273a072a371973170313270) = box27686_24_gram2039_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x96b898b686a38673a3729671a6217621a321632198a0a94097402130321021a7617587a380a3a273a07380739143a3727032403176212130321043a721a761a5a2737653a372a6213270213032a721a761a587a3a273a072a371973170313270 box27686_24_gram2039_run0_eq (box27686_24_gram2039_run32_eq)

def box27686_24_gram2039 : Tree 12 := .close 48 0x96b898b686a38673a3729671a6217621a321632198a0a94097402130321021a7617587a380a3a273a07380739143a3727032403176212130321043a721a761a5a2737653a372a6213270213032a721a761a587a3a273a072a371973170313270
private theorem box27686_24_gram2039_checked : box27686_24_gram2039.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2037_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2039_run (by decide +kernel)

def box27686_24_gram2037 : Tree 12 := .split 12 0x70a26372a0515031a2735371327032a775a1a471a3717031 3 7 (84280726046032) box27686_24_gram2038 box27686_24_gram2039
private theorem box27686_24_gram2037_checked : box27686_24_gram2037.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2033_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2037_run box27686_24_gram2037_left_eq box27686_24_gram2037_right_eq box27686_24_gram2038_checked box27686_24_gram2039_checked

def box27686_24_gram2033 : Tree 12 := .split 2 0x507375a1 1 7 (-60678974701468) box27686_24_gram2034 box27686_24_gram2037
private theorem box27686_24_gram2033_checked : box27686_24_gram2033.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2032_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2033_run box27686_24_gram2033_left_eq box27686_24_gram2033_right_eq box27686_24_gram2034_checked box27686_24_gram2037_checked

private def box27686_24_gram2040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2032_right.bind (run row27686Orientation.signs 14 0x2130327070a2a05150315371705143a732a7507387a175a1a471a371))).map Grid.toRows)
private def box27686_24_gram2040_run0 : Option (Grid 12) := box27686_24_gram2040_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2040_run0_eq : (box27686_24_gram2032_right.bind (run row27686Orientation.signs 14 0x2130327070a2a05150315371705143a732a7507387a175a1a471a371)) = box27686_24_gram2040_run0 := by decide +kernel

private theorem box27686_24_gram2040_run : box27686_24_gram2032_right.bind (run row27686Orientation.signs 14 0x2130327070a2a05150315371705143a732a7507387a175a1a471a371) = box27686_24_gram2040_run0 :=
  box27686_24_gram2040_run0_eq

private def box27686_24_gram2040_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2040_run0 0 0 1 7 (-60678974701468) false).map Grid.toRows)
private def box27686_24_gram2040_left : Option (Grid 12) := box27686_24_gram2040_leftRows.map Grid.ofRows
private theorem box27686_24_gram2040_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2040_run0 0 0 1 7 (-60678974701468) false = box27686_24_gram2040_left := by decide +kernel

private def box27686_24_gram2040_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2040_run0 0 0 1 7 (-60678974701468) true).map Grid.toRows)
private def box27686_24_gram2040_right : Option (Grid 12) := box27686_24_gram2040_rightRows.map Grid.ofRows
private theorem box27686_24_gram2040_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2040_run0 0 0 1 7 (-60678974701468) true = box27686_24_gram2040_right := by decide +kernel

private def box27686_24_gram2041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2040_left.bind (run row27686Orientation.signs 32 0x86b961a5a6719671762161a5a671a6217621213061a58273a621327061a598409740914370a24031a621213043a732a761a580a3a2738073a351a05150313270637253717051974184a732a7a675a273914375a1a471a3717031))).map Grid.toRows)
private def box27686_24_gram2041_run0 : Option (Grid 12) := box27686_24_gram2041_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2041_run0_eq : (box27686_24_gram2040_left.bind (run row27686Orientation.signs 32 0x86b961a5a6719671762161a5a671a6217621213061a58273a621327061a598409740914370a24031a621213043a732a761a580a3a2738073a351a05150313270637253717051974184a732a7a675a273914375a1a471a3717031)) = box27686_24_gram2041_run0 := by decide +kernel

private def box27686_24_gram2041_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2041_run0.bind (run row27686Orientation.signs 13 0x86b961a5a6719671762161a5a671a6217621213061a58273a621))).map Grid.toRows)
private def box27686_24_gram2041_run32 : Option (Grid 12) := box27686_24_gram2041_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2041_run32_eq : (box27686_24_gram2041_run0.bind (run row27686Orientation.signs 13 0x86b961a5a6719671762161a5a671a6217621213061a58273a621)) = box27686_24_gram2041_run32 := by decide +kernel

private theorem box27686_24_gram2041_run : box27686_24_gram2040_left.bind (run row27686Orientation.signs 45 0x86b961a5a6719671762161a5a671a6217621213061a58273a621327061a598409740914370a24031a621213043a732a761a580a3a2738073a351a05150313270637253717051974184a732a7a675a273914375a1a471a3717031) = box27686_24_gram2041_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x86b961a5a6719671762161a5a671a6217621213061a58273a621327061a598409740914370a24031a621213043a732a761a580a3a2738073a351a05150313270637253717051974184a732a7a675a273914375a1a471a3717031 box27686_24_gram2041_run0_eq (box27686_24_gram2041_run32_eq)

private def box27686_24_gram2041_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2041_run32 0 0 3 7 (84280726046032) false).map Grid.toRows)
private def box27686_24_gram2041_left : Option (Grid 12) := box27686_24_gram2041_leftRows.map Grid.ofRows
private theorem box27686_24_gram2041_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2041_run32 0 0 3 7 (84280726046032) false = box27686_24_gram2041_left := by decide +kernel

private def box27686_24_gram2041_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2041_run32 0 0 3 7 (84280726046032) true).map Grid.toRows)
private def box27686_24_gram2041_right : Option (Grid 12) := box27686_24_gram2041_rightRows.map Grid.ofRows
private theorem box27686_24_gram2041_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2041_run32 0 0 3 7 (84280726046032) true = box27686_24_gram2041_right := by decide +kernel

private def box27686_24_gram2042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2041_left.bind (run row27686Orientation.signs 32 0x96b898b696718621762198409740213086b921a798b661a58673a273827380739143904370a2a67196716371a0515031403176216321327098409740213086b984a743a732a721a798b661a587a3a27380739143a6719671a371537143717031862176213270))).map Grid.toRows)
private def box27686_24_gram2042_run0 : Option (Grid 12) := box27686_24_gram2042_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2042_run0_eq : (box27686_24_gram2041_left.bind (run row27686Orientation.signs 32 0x96b898b696718621762198409740213086b921a798b661a58673a273827380739143904370a2a67196716371a0515031403176216321327098409740213086b984a743a732a721a798b661a587a3a27380739143a6719671a371537143717031862176213270)) = box27686_24_gram2042_run0 := by decide +kernel

private def box27686_24_gram2042_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2042_run0.bind (run row27686Orientation.signs 19 0x96b898b696718621762198409740213086b921a798b661a58673a273827380739143904370a2))).map Grid.toRows)
private def box27686_24_gram2042_run32 : Option (Grid 12) := box27686_24_gram2042_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2042_run32_eq : (box27686_24_gram2042_run0.bind (run row27686Orientation.signs 19 0x96b898b696718621762198409740213086b921a798b661a58673a273827380739143904370a2)) = box27686_24_gram2042_run32 := by decide +kernel

private theorem box27686_24_gram2042_run : box27686_24_gram2041_left.bind (run row27686Orientation.signs 51 0x96b898b696718621762198409740213086b921a798b661a58673a273827380739143904370a2a67196716371a0515031403176216321327098409740213086b984a743a732a721a798b661a587a3a27380739143a6719671a371537143717031862176213270) = box27686_24_gram2042_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x96b898b696718621762198409740213086b921a798b661a58673a273827380739143904370a2a67196716371a0515031403176216321327098409740213086b984a743a732a721a798b661a587a3a27380739143a6719671a371537143717031862176213270 box27686_24_gram2042_run0_eq (box27686_24_gram2042_run32_eq)

def box27686_24_gram2042 : Tree 12 := .close 51 0x96b898b696718621762198409740213086b921a798b661a58673a273827380739143904370a2a67196716371a0515031403176216321327098409740213086b984a743a732a721a798b661a587a3a27380739143a6719671a371537143717031862176213270
private theorem box27686_24_gram2042_checked : box27686_24_gram2042.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2041_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2042_run (by decide +kernel)

private def box27686_24_gram2043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2041_right.bind (run row27686Orientation.signs 27 0x81b6b176b193b7838673b16221a7b3a6b29661a5637587a392a3a273a372a6719671a621762163213270a9409740213032a770313270))).map Grid.toRows)
private def box27686_24_gram2043_run0 : Option (Grid 12) := box27686_24_gram2043_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2043_run0_eq : (box27686_24_gram2041_right.bind (run row27686Orientation.signs 27 0x81b6b176b193b7838673b16221a7b3a6b29661a5637587a392a3a273a372a6719671a621762163213270a9409740213032a770313270)) = box27686_24_gram2043_run0 := by decide +kernel

private theorem box27686_24_gram2043_run : box27686_24_gram2041_right.bind (run row27686Orientation.signs 27 0x81b6b176b193b7838673b16221a7b3a6b29661a5637587a392a3a273a372a6719671a621762163213270a9409740213032a770313270) = box27686_24_gram2043_run0 :=
  box27686_24_gram2043_run0_eq

def box27686_24_gram2043 : Tree 12 := .close 27 0x81b6b176b193b7838673b16221a7b3a6b29661a5637587a392a3a273a372a6719671a621762163213270a9409740213032a770313270
private theorem box27686_24_gram2043_checked : box27686_24_gram2043.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2041_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2043_run (by decide +kernel)

def box27686_24_gram2041 : Tree 12 := .split 45 0x86b961a5a6719671762161a5a671a6217621213061a58273a621327061a598409740914370a24031a621213043a732a761a580a3a2738073a351a05150313270637253717051974184a732a7a675a273914375a1a471a3717031 3 7 (84280726046032) box27686_24_gram2042 box27686_24_gram2043
private theorem box27686_24_gram2041_checked : box27686_24_gram2041.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2040_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2041_run box27686_24_gram2041_left_eq box27686_24_gram2041_right_eq box27686_24_gram2042_checked box27686_24_gram2043_checked

private def box27686_24_gram2044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2040_right.bind (run row27686Orientation.signs 15 0x724142312130321042a721a7a27332712130321032a721a7a273a471a371))).map Grid.toRows)
private def box27686_24_gram2044_run0 : Option (Grid 12) := box27686_24_gram2044_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2044_run0_eq : (box27686_24_gram2040_right.bind (run row27686Orientation.signs 15 0x724142312130321042a721a7a27332712130321032a721a7a273a471a371)) = box27686_24_gram2044_run0 := by decide +kernel

private theorem box27686_24_gram2044_run : box27686_24_gram2040_right.bind (run row27686Orientation.signs 15 0x724142312130321042a721a7a27332712130321032a721a7a273a471a371) = box27686_24_gram2044_run0 :=
  box27686_24_gram2044_run0_eq

def box27686_24_gram2044 : Tree 12 := .close 15 0x724142312130321042a721a7a27332712130321032a721a7a273a471a371
private theorem box27686_24_gram2044_checked : box27686_24_gram2044.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2040_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2044_run (by decide +kernel)

def box27686_24_gram2040 : Tree 12 := .split 14 0x2130327070a2a05150315371705143a732a7507387a175a1a471a371 1 7 (-60678974701468) box27686_24_gram2041 box27686_24_gram2044
private theorem box27686_24_gram2040_checked : box27686_24_gram2040.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2032_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2040_run box27686_24_gram2040_left_eq box27686_24_gram2040_right_eq box27686_24_gram2041_checked box27686_24_gram2044_checked

def box27686_24_gram2032 : Tree 12 := .split 1 0x7031 1 10 (151587809946824) box27686_24_gram2033 box27686_24_gram2040
theorem box27686_24_gram2032_checked : box27686_24_gram2032.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2016_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2032_run box27686_24_gram2032_left_eq box27686_24_gram2032_right_eq box27686_24_gram2033_checked box27686_24_gram2040_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
