module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram2183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2165_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
private def box27686_27_gram2183_run0 : Option (Grid 12) := box27686_27_gram2183_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2183_run0_eq : (box27686_27_gram2165_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_27_gram2183_run0 := by decide +kernel

private theorem box27686_27_gram2183_run : box27686_27_gram2165_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_27_gram2183_run0 :=
  box27686_27_gram2183_run0_eq

private def box27686_27_gram2183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2183_run0 0 0 1 10 (129890654105473) false).map Grid.toRows)
private def box27686_27_gram2183_left : Option (Grid 12) := box27686_27_gram2183_leftRows.map Grid.ofRows
private theorem box27686_27_gram2183_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2183_run0 0 0 1 10 (129890654105473) false = box27686_27_gram2183_left := by decide +kernel

private def box27686_27_gram2183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2183_run0 0 0 1 10 (129890654105473) true).map Grid.toRows)
private def box27686_27_gram2183_right : Option (Grid 12) := box27686_27_gram2183_rightRows.map Grid.ofRows
private theorem box27686_27_gram2183_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2183_run0 0 0 1 10 (129890654105473) true = box27686_27_gram2183_right := by decide +kernel

private def box27686_27_gram2184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2183_left.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
private def box27686_27_gram2184_run0 : Option (Grid 12) := box27686_27_gram2184_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2184_run0_eq : (box27686_27_gram2183_left.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_27_gram2184_run0 := by decide +kernel

private theorem box27686_27_gram2184_run : box27686_27_gram2183_left.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_27_gram2184_run0 :=
  box27686_27_gram2184_run0_eq

private def box27686_27_gram2184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2184_run0 0 0 1 7 (-61789466856046) false).map Grid.toRows)
private def box27686_27_gram2184_left : Option (Grid 12) := box27686_27_gram2184_leftRows.map Grid.ofRows
private theorem box27686_27_gram2184_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2184_run0 0 0 1 7 (-61789466856046) false = box27686_27_gram2184_left := by decide +kernel

private def box27686_27_gram2184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2184_run0 0 0 1 7 (-61789466856046) true).map Grid.toRows)
private def box27686_27_gram2184_right : Option (Grid 12) := box27686_27_gram2184_rightRows.map Grid.ofRows
private theorem box27686_27_gram2184_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2184_run0 0 0 1 7 (-61789466856046) true = box27686_27_gram2184_right := by decide +kernel

private def box27686_27_gram2185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2184_left.bind (run row27686Orientation.signs 19 0x984084a0807384937653637297314031984084a787a380a3a073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_27_gram2185_run0 : Option (Grid 12) := box27686_27_gram2185_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2185_run0_eq : (box27686_27_gram2184_left.bind (run row27686Orientation.signs 19 0x984084a0807384937653637297314031984084a787a380a3a073914375a1a471a37143717031)) = box27686_27_gram2185_run0 := by decide +kernel

private theorem box27686_27_gram2185_run : box27686_27_gram2184_left.bind (run row27686Orientation.signs 19 0x984084a0807384937653637297314031984084a787a380a3a073914375a1a471a37143717031) = box27686_27_gram2185_run0 :=
  box27686_27_gram2185_run0_eq

private def box27686_27_gram2185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2185_run0 0 0 3 7 (61749709646715) false).map Grid.toRows)
private def box27686_27_gram2185_left : Option (Grid 12) := box27686_27_gram2185_leftRows.map Grid.ofRows
private theorem box27686_27_gram2185_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2185_run0 0 0 3 7 (61749709646715) false = box27686_27_gram2185_left := by decide +kernel

private def box27686_27_gram2185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2185_run0 0 0 3 7 (61749709646715) true).map Grid.toRows)
private def box27686_27_gram2185_right : Option (Grid 12) := box27686_27_gram2185_rightRows.map Grid.ofRows
private theorem box27686_27_gram2185_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2185_run0 0 0 3 7 (61749709646715) true = box27686_27_gram2185_right := by decide +kernel

private def box27686_27_gram2186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2185_left.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b86175967186217621984061a5807376928471a62196b861a59783827387a1a621862161a592a381938273a6536352874192a0a94098409740914081939873a2735273217380738471403132709840974084a787a38493914390436372a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram2186_run0 : Option (Grid 12) := box27686_27_gram2186_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2186_run0_eq : (box27686_27_gram2185_left.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b86175967186217621984061a5807376928471a62196b861a59783827387a1a621862161a592a381938273a6536352874192a0a94098409740914081939873a2735273217380738471403132709840974084a787a38493914390436372a3715371437170313270)) = box27686_27_gram2186_run0 := by decide +kernel

private def box27686_27_gram2186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2186_run0.bind (run row27686Orientation.signs 27 0x60828072607276816081826186b996b86175967186217621984061a5807376928471a62196b861a59783827387a1a621862161a592a3))).map Grid.toRows)
private def box27686_27_gram2186_run32 : Option (Grid 12) := box27686_27_gram2186_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2186_run32_eq : (box27686_27_gram2186_run0.bind (run row27686Orientation.signs 27 0x60828072607276816081826186b996b86175967186217621984061a5807376928471a62196b861a59783827387a1a621862161a592a3)) = box27686_27_gram2186_run32 := by decide +kernel

private theorem box27686_27_gram2186_run : box27686_27_gram2185_left.bind (run row27686Orientation.signs 59 0x60828072607276816081826186b996b86175967186217621984061a5807376928471a62196b861a59783827387a1a621862161a592a381938273a6536352874192a0a94098409740914081939873a2735273217380738471403132709840974084a787a38493914390436372a3715371437170313270) = box27686_27_gram2186_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x60828072607276816081826186b996b86175967186217621984061a5807376928471a62196b861a59783827387a1a621862161a592a381938273a6536352874192a0a94098409740914081939873a2735273217380738471403132709840974084a787a38493914390436372a3715371437170313270 box27686_27_gram2186_run0_eq (box27686_27_gram2186_run32_eq)

def box27686_27_gram2186 : Tree 12 := .close 59 0x60828072607276816081826186b996b86175967186217621984061a5807376928471a62196b861a59783827387a1a621862161a592a381938273a6536352874192a0a94098409740914081939873a2735273217380738471403132709840974084a787a38493914390436372a3715371437170313270
private theorem box27686_27_gram2186_checked : box27686_27_gram2186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2185_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2186_run (by decide +kernel)

private def box27686_27_gram2187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2185_right.bind (run row27686Orientation.signs 32 0x81939173769296b89783862198408273807387a18471874181939173978387a1847181939173978387a181939173978387a161a592a38193a6536352a94098409740a27352732173807390438471403184a092a03270a94087a38493a983a273a073914390436372a37163715371437170313270))).map Grid.toRows)
private def box27686_27_gram2187_run0 : Option (Grid 12) := box27686_27_gram2187_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2187_run0_eq : (box27686_27_gram2185_right.bind (run row27686Orientation.signs 32 0x81939173769296b89783862198408273807387a18471874181939173978387a1847181939173978387a181939173978387a161a592a38193a6536352a94098409740a27352732173807390438471403184a092a03270a94087a38493a983a273a073914390436372a37163715371437170313270)) = box27686_27_gram2187_run0 := by decide +kernel

private def box27686_27_gram2187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2187_run0.bind (run row27686Orientation.signs 26 0x81939173769296b89783862198408273807387a18471874181939173978387a1847181939173978387a181939173978387a161a5))).map Grid.toRows)
private def box27686_27_gram2187_run32 : Option (Grid 12) := box27686_27_gram2187_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2187_run32_eq : (box27686_27_gram2187_run0.bind (run row27686Orientation.signs 26 0x81939173769296b89783862198408273807387a18471874181939173978387a1847181939173978387a181939173978387a161a5)) = box27686_27_gram2187_run32 := by decide +kernel

private theorem box27686_27_gram2187_run : box27686_27_gram2185_right.bind (run row27686Orientation.signs 58 0x81939173769296b89783862198408273807387a18471874181939173978387a1847181939173978387a181939173978387a161a592a38193a6536352a94098409740a27352732173807390438471403184a092a03270a94087a38493a983a273a073914390436372a37163715371437170313270) = box27686_27_gram2187_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x81939173769296b89783862198408273807387a18471874181939173978387a1847181939173978387a181939173978387a161a592a38193a6536352a94098409740a27352732173807390438471403184a092a03270a94087a38493a983a273a073914390436372a37163715371437170313270 box27686_27_gram2187_run0_eq (box27686_27_gram2187_run32_eq)

private def box27686_27_gram2187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2187_run32 0 0 1 10 (124242844696180) false).map Grid.toRows)
private def box27686_27_gram2187_left : Option (Grid 12) := box27686_27_gram2187_leftRows.map Grid.ofRows
private theorem box27686_27_gram2187_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2187_run32 0 0 1 10 (124242844696180) false = box27686_27_gram2187_left := by decide +kernel

private def box27686_27_gram2187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2187_run32 0 0 1 10 (124242844696180) true).map Grid.toRows)
private def box27686_27_gram2187_right : Option (Grid 12) := box27686_27_gram2187_rightRows.map Grid.ofRows
private theorem box27686_27_gram2187_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2187_run32 0 0 1 10 (124242844696180) true = box27686_27_gram2187_right := by decide +kernel

private def box27686_27_gram2188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2187_left.bind (run row27686Orientation.signs 32 0x856285a185718261862186b996b896a561758193957352739173a653635295715371973186217621a940984061a59174a9839783827352738073a653763287a175a184a1a471a371))).map Grid.toRows)
private def box27686_27_gram2188_run0 : Option (Grid 12) := box27686_27_gram2188_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2188_run0_eq : (box27686_27_gram2187_left.bind (run row27686Orientation.signs 32 0x856285a185718261862186b996b896a561758193957352739173a653635295715371973186217621a940984061a59174a9839783827352738073a653763287a175a184a1a471a371)) = box27686_27_gram2188_run0 := by decide +kernel

private def box27686_27_gram2188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2188_run0.bind (run row27686Orientation.signs 4 0x856285a185718261))).map Grid.toRows)
private def box27686_27_gram2188_run32 : Option (Grid 12) := box27686_27_gram2188_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2188_run32_eq : (box27686_27_gram2188_run0.bind (run row27686Orientation.signs 4 0x856285a185718261)) = box27686_27_gram2188_run32 := by decide +kernel

private theorem box27686_27_gram2188_run : box27686_27_gram2187_left.bind (run row27686Orientation.signs 36 0x856285a185718261862186b996b896a561758193957352739173a653635295715371973186217621a940984061a59174a9839783827352738073a653763287a175a184a1a471a371) = box27686_27_gram2188_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x856285a185718261862186b996b896a561758193957352739173a653635295715371973186217621a940984061a59174a9839783827352738073a653763287a175a184a1a471a371 box27686_27_gram2188_run0_eq (box27686_27_gram2188_run32_eq)

def box27686_27_gram2188 : Tree 12 := .close 36 0x856285a185718261862186b996b896a561758193957352739173a653635295715371973186217621a940984061a59174a9839783827352738073a653763287a175a184a1a471a371
private theorem box27686_27_gram2188_checked : box27686_27_gram2188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2187_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2188_run (by decide +kernel)

private def box27686_27_gram2189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2187_right.bind (run row27686Orientation.signs 31 0x98b698a3967186217621a940974086b996b8617598a396a34031a62186217621a94043a761a5a6759783a2738273a073a653763287a175a182a1a471a371))).map Grid.toRows)
private def box27686_27_gram2189_run0 : Option (Grid 12) := box27686_27_gram2189_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2189_run0_eq : (box27686_27_gram2187_right.bind (run row27686Orientation.signs 31 0x98b698a3967186217621a940974086b996b8617598a396a34031a62186217621a94043a761a5a6759783a2738273a073a653763287a175a182a1a471a371)) = box27686_27_gram2189_run0 := by decide +kernel

private theorem box27686_27_gram2189_run : box27686_27_gram2187_right.bind (run row27686Orientation.signs 31 0x98b698a3967186217621a940974086b996b8617598a396a34031a62186217621a94043a761a5a6759783a2738273a073a653763287a175a182a1a471a371) = box27686_27_gram2189_run0 :=
  box27686_27_gram2189_run0_eq

def box27686_27_gram2189 : Tree 12 := .close 31 0x98b698a3967186217621a940974086b996b8617598a396a34031a62186217621a94043a761a5a6759783a2738273a073a653763287a175a182a1a471a371
private theorem box27686_27_gram2189_checked : box27686_27_gram2189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2187_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2189_run (by decide +kernel)

def box27686_27_gram2187 : Tree 12 := .split 58 0x81939173769296b89783862198408273807387a18471874181939173978387a1847181939173978387a181939173978387a161a592a38193a6536352a94098409740a27352732173807390438471403184a092a03270a94087a38493a983a273a073914390436372a37163715371437170313270 1 10 (124242844696180) box27686_27_gram2188 box27686_27_gram2189
private theorem box27686_27_gram2187_checked : box27686_27_gram2187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2185_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2187_run box27686_27_gram2187_left_eq box27686_27_gram2187_right_eq box27686_27_gram2188_checked box27686_27_gram2189_checked

def box27686_27_gram2185 : Tree 12 := .split 19 0x984084a0807384937653637297314031984084a787a380a3a073914375a1a471a37143717031 3 7 (61749709646715) box27686_27_gram2186 box27686_27_gram2187
private theorem box27686_27_gram2185_checked : box27686_27_gram2185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2184_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2185_run box27686_27_gram2185_left_eq box27686_27_gram2185_right_eq box27686_27_gram2186_checked box27686_27_gram2187_checked

private def box27686_27_gram2190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2184_right.bind (run row27686Orientation.signs 12 0x70515073637253714031327087a375a1a471a37143717031))).map Grid.toRows)
private def box27686_27_gram2190_run0 : Option (Grid 12) := box27686_27_gram2190_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2190_run0_eq : (box27686_27_gram2184_right.bind (run row27686Orientation.signs 12 0x70515073637253714031327087a375a1a471a37143717031)) = box27686_27_gram2190_run0 := by decide +kernel

private theorem box27686_27_gram2190_run : box27686_27_gram2184_right.bind (run row27686Orientation.signs 12 0x70515073637253714031327087a375a1a471a37143717031) = box27686_27_gram2190_run0 :=
  box27686_27_gram2190_run0_eq

private def box27686_27_gram2190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2190_run0 0 0 3 7 (61749709646715) false).map Grid.toRows)
private def box27686_27_gram2190_left : Option (Grid 12) := box27686_27_gram2190_leftRows.map Grid.ofRows
private theorem box27686_27_gram2190_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2190_run0 0 0 3 7 (61749709646715) false = box27686_27_gram2190_left := by decide +kernel

private def box27686_27_gram2190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2190_run0 0 0 3 7 (61749709646715) true).map Grid.toRows)
private def box27686_27_gram2190_right : Option (Grid 12) := box27686_27_gram2190_rightRows.map Grid.ofRows
private theorem box27686_27_gram2190_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2190_run0 0 0 3 7 (61749709646715) true = box27686_27_gram2190_right := by decide +kernel

private def box27686_27_gram2191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2190_left.bind (run row27686Orientation.signs 32 0x98b698a3a983a38296718261862186b996b86175967186217621984061a584719731a62184a061a584939783a2738273817321738073a653765391439043635287a182a140313270a940984084a743a787a3527381732173a0738073a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram2191_run0 : Option (Grid 12) := box27686_27_gram2191_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2191_run0_eq : (box27686_27_gram2190_left.bind (run row27686Orientation.signs 32 0x98b698a3a983a38296718261862186b996b86175967186217621984061a584719731a62184a061a584939783a2738273817321738073a653765391439043635287a182a140313270a940984084a743a787a3527381732173a0738073a3715371437170313270)) = box27686_27_gram2191_run0 := by decide +kernel

private def box27686_27_gram2191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2191_run0.bind (run row27686Orientation.signs 19 0x98b698a3a983a38296718261862186b996b86175967186217621984061a584719731a62184a0))).map Grid.toRows)
private def box27686_27_gram2191_run32 : Option (Grid 12) := box27686_27_gram2191_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2191_run32_eq : (box27686_27_gram2191_run0.bind (run row27686Orientation.signs 19 0x98b698a3a983a38296718261862186b996b86175967186217621984061a584719731a62184a0)) = box27686_27_gram2191_run32 := by decide +kernel

private theorem box27686_27_gram2191_run : box27686_27_gram2190_left.bind (run row27686Orientation.signs 51 0x98b698a3a983a38296718261862186b996b86175967186217621984061a584719731a62184a061a584939783a2738273817321738073a653765391439043635287a182a140313270a940984084a743a787a3527381732173a0738073a3715371437170313270) = box27686_27_gram2191_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x98b698a3a983a38296718261862186b996b86175967186217621984061a584719731a62184a061a584939783a2738273817321738073a653765391439043635287a182a140313270a940984084a743a787a3527381732173a0738073a3715371437170313270 box27686_27_gram2191_run0_eq (box27686_27_gram2191_run32_eq)

def box27686_27_gram2191 : Tree 12 := .close 51 0x98b698a3a983a38296718261862186b996b86175967186217621984061a584719731a62184a061a584939783a2738273817321738073a653765391439043635287a182a140313270a940984084a743a787a3527381732173a0738073a3715371437170313270
private theorem box27686_27_gram2191_checked : box27686_27_gram2191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2190_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2191_run (by decide +kernel)

private def box27686_27_gram2192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2190_right.bind (run row27686Orientation.signs 32 0x409898b6807387a19671847186217621984086b996b861758193827387a19671847186217621984061a58193827380737653984387a184719731a62184a061a5849381939783a27321738073a65391439043635240313270984084a743a787a35273a07380739043a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram2192_run0 : Option (Grid 12) := box27686_27_gram2192_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2192_run0_eq : (box27686_27_gram2190_right.bind (run row27686Orientation.signs 32 0x409898b6807387a19671847186217621984086b996b861758193827387a19671847186217621984061a58193827380737653984387a184719731a62184a061a5849381939783a27321738073a65391439043635240313270984084a743a787a35273a07380739043a3715371437170313270)) = box27686_27_gram2192_run0 := by decide +kernel

private def box27686_27_gram2192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2192_run0.bind (run row27686Orientation.signs 25 0x409898b6807387a19671847186217621984086b996b861758193827387a19671847186217621984061a58193827380737653))).map Grid.toRows)
private def box27686_27_gram2192_run32 : Option (Grid 12) := box27686_27_gram2192_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2192_run32_eq : (box27686_27_gram2192_run0.bind (run row27686Orientation.signs 25 0x409898b6807387a19671847186217621984086b996b861758193827387a19671847186217621984061a58193827380737653)) = box27686_27_gram2192_run32 := by decide +kernel

private theorem box27686_27_gram2192_run : box27686_27_gram2190_right.bind (run row27686Orientation.signs 57 0x409898b6807387a19671847186217621984086b996b861758193827387a19671847186217621984061a58193827380737653984387a184719731a62184a061a5849381939783a27321738073a65391439043635240313270984084a743a787a35273a07380739043a3715371437170313270) = box27686_27_gram2192_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x409898b6807387a19671847186217621984086b996b861758193827387a19671847186217621984061a58193827380737653984387a184719731a62184a061a5849381939783a27321738073a65391439043635240313270984084a743a787a35273a07380739043a3715371437170313270 box27686_27_gram2192_run0_eq (box27686_27_gram2192_run32_eq)

def box27686_27_gram2192 : Tree 12 := .close 57 0x409898b6807387a19671847186217621984086b996b861758193827387a19671847186217621984061a58193827380737653984387a184719731a62184a061a5849381939783a27321738073a65391439043635240313270984084a743a787a35273a07380739043a3715371437170313270
private theorem box27686_27_gram2192_checked : box27686_27_gram2192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2190_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2192_run (by decide +kernel)

def box27686_27_gram2190 : Tree 12 := .split 12 0x70515073637253714031327087a375a1a471a37143717031 3 7 (61749709646715) box27686_27_gram2191 box27686_27_gram2192
private theorem box27686_27_gram2190_checked : box27686_27_gram2190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2184_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2190_run box27686_27_gram2190_left_eq box27686_27_gram2190_right_eq box27686_27_gram2191_checked box27686_27_gram2192_checked

def box27686_27_gram2184 : Tree 12 := .split 3 0x43a7a471a371 1 7 (-61789466856046) box27686_27_gram2185 box27686_27_gram2190
private theorem box27686_27_gram2184_checked : box27686_27_gram2184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2183_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2184_run box27686_27_gram2184_left_eq box27686_27_gram2184_right_eq box27686_27_gram2185_checked box27686_27_gram2190_checked

private def box27686_27_gram2193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2183_right.bind (run row27686Orientation.signs 4 0x43a782a1a471a371))).map Grid.toRows)
private def box27686_27_gram2193_run0 : Option (Grid 12) := box27686_27_gram2193_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2193_run0_eq : (box27686_27_gram2183_right.bind (run row27686Orientation.signs 4 0x43a782a1a471a371)) = box27686_27_gram2193_run0 := by decide +kernel

private theorem box27686_27_gram2193_run : box27686_27_gram2183_right.bind (run row27686Orientation.signs 4 0x43a782a1a471a371) = box27686_27_gram2193_run0 :=
  box27686_27_gram2193_run0_eq

private def box27686_27_gram2193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2193_run0 0 0 1 7 (-61789466856046) false).map Grid.toRows)
private def box27686_27_gram2193_left : Option (Grid 12) := box27686_27_gram2193_leftRows.map Grid.ofRows
private theorem box27686_27_gram2193_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2193_run0 0 0 1 7 (-61789466856046) false = box27686_27_gram2193_left := by decide +kernel

private def box27686_27_gram2193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2193_run0 0 0 1 7 (-61789466856046) true).map Grid.toRows)
private def box27686_27_gram2193_right : Option (Grid 12) := box27686_27_gram2193_rightRows.map Grid.ofRows
private theorem box27686_27_gram2193_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2193_run0 0 0 1 7 (-61789466856046) true = box27686_27_gram2193_right := by decide +kernel

private def box27686_27_gram2194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2193_left.bind (run row27686Orientation.signs 7 0x97314031914375a1a47143717031))).map Grid.toRows)
private def box27686_27_gram2194_run0 : Option (Grid 12) := box27686_27_gram2194_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2194_run0_eq : (box27686_27_gram2193_left.bind (run row27686Orientation.signs 7 0x97314031914375a1a47143717031)) = box27686_27_gram2194_run0 := by decide +kernel

private theorem box27686_27_gram2194_run : box27686_27_gram2193_left.bind (run row27686Orientation.signs 7 0x97314031914375a1a47143717031) = box27686_27_gram2194_run0 :=
  box27686_27_gram2194_run0_eq

private def box27686_27_gram2194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2194_run0 0 0 3 7 (61749709646715) false).map Grid.toRows)
private def box27686_27_gram2194_left : Option (Grid 12) := box27686_27_gram2194_leftRows.map Grid.ofRows
private theorem box27686_27_gram2194_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2194_run0 0 0 3 7 (61749709646715) false = box27686_27_gram2194_left := by decide +kernel

private def box27686_27_gram2194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2194_run0 0 0 3 7 (61749709646715) true).map Grid.toRows)
private def box27686_27_gram2194_right : Option (Grid 12) := box27686_27_gram2194_rightRows.map Grid.ofRows
private theorem box27686_27_gram2194_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2194_run0 0 0 3 7 (61749709646715) true = box27686_27_gram2194_right := by decide +kernel

private def box27686_27_gram2195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2194_left.bind (run row27686Orientation.signs 32 0x826186b996b898b661a581939671a62186217621984086b996b8617581939671847186217621984061a58193807376a287a1a621984061a58471a62161a5819398738073a653635287a1984097408493a27382735273217380739143904340313270984084a743a787a380a3a0736372a371537170313270))).map Grid.toRows)
private def box27686_27_gram2195_run0 : Option (Grid 12) := box27686_27_gram2195_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2195_run0_eq : (box27686_27_gram2194_left.bind (run row27686Orientation.signs 32 0x826186b996b898b661a581939671a62186217621984086b996b8617581939671847186217621984061a58193807376a287a1a621984061a58471a62161a5819398738073a653635287a1984097408493a27382735273217380739143904340313270984084a743a787a380a3a0736372a371537170313270)) = box27686_27_gram2195_run0 := by decide +kernel

private def box27686_27_gram2195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2195_run0.bind (run row27686Orientation.signs 28 0x826186b996b898b661a581939671a62186217621984086b996b8617581939671847186217621984061a58193807376a287a1a621984061a5))).map Grid.toRows)
private def box27686_27_gram2195_run32 : Option (Grid 12) := box27686_27_gram2195_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2195_run32_eq : (box27686_27_gram2195_run0.bind (run row27686Orientation.signs 28 0x826186b996b898b661a581939671a62186217621984086b996b8617581939671847186217621984061a58193807376a287a1a621984061a5)) = box27686_27_gram2195_run32 := by decide +kernel

private theorem box27686_27_gram2195_run : box27686_27_gram2194_left.bind (run row27686Orientation.signs 60 0x826186b996b898b661a581939671a62186217621984086b996b8617581939671847186217621984061a58193807376a287a1a621984061a58471a62161a5819398738073a653635287a1984097408493a27382735273217380739143904340313270984084a743a787a380a3a0736372a371537170313270) = box27686_27_gram2195_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x826186b996b898b661a581939671a62186217621984086b996b8617581939671847186217621984061a58193807376a287a1a621984061a58471a62161a5819398738073a653635287a1984097408493a27382735273217380739143904340313270984084a743a787a380a3a0736372a371537170313270 box27686_27_gram2195_run0_eq (box27686_27_gram2195_run32_eq)

def box27686_27_gram2195 : Tree 12 := .close 60 0x826186b996b898b661a581939671a62186217621984086b996b8617581939671847186217621984061a58193807376a287a1a621984061a58471a62161a5819398738073a653635287a1984097408493a27382735273217380739143904340313270984084a743a787a380a3a0736372a371537170313270
private theorem box27686_27_gram2195_checked : box27686_27_gram2195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2194_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2195_run (by decide +kernel)

private def box27686_27_gram2196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2194_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b996b861758193967186217621984061a576a28471a62161a5a62161a5a62161a58193a621984061a5a62161a5a62161a58073a653635297408493a27382735273217391439043637240313270984084a743a787a3807376536372a37153717031))).map Grid.toRows)
private def box27686_27_gram2196_run0 : Option (Grid 12) := box27686_27_gram2196_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2196_run0_eq : (box27686_27_gram2194_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b996b861758193967186217621984061a576a28471a62161a5a62161a5a62161a58193a621984061a5a62161a5a62161a58073a653635297408493a27382735273217391439043637240313270984084a743a787a3807376536372a37153717031)) = box27686_27_gram2196_run0 := by decide +kernel

private def box27686_27_gram2196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2196_run0.bind (run row27686Orientation.signs 23 0x86b996b898b696718621762186b996b861758193967186217621984061a576a28471a62161a5a62161a5a62161a5))).map Grid.toRows)
private def box27686_27_gram2196_run32 : Option (Grid 12) := box27686_27_gram2196_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2196_run32_eq : (box27686_27_gram2196_run0.bind (run row27686Orientation.signs 23 0x86b996b898b696718621762186b996b861758193967186217621984061a576a28471a62161a5a62161a5a62161a5)) = box27686_27_gram2196_run32 := by decide +kernel

private theorem box27686_27_gram2196_run : box27686_27_gram2194_right.bind (run row27686Orientation.signs 55 0x86b996b898b696718621762186b996b861758193967186217621984061a576a28471a62161a5a62161a5a62161a58193a621984061a5a62161a5a62161a58073a653635297408493a27382735273217391439043637240313270984084a743a787a3807376536372a37153717031) = box27686_27_gram2196_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x86b996b898b696718621762186b996b861758193967186217621984061a576a28471a62161a5a62161a5a62161a58193a621984061a5a62161a5a62161a58073a653635297408493a27382735273217391439043637240313270984084a743a787a3807376536372a37153717031 box27686_27_gram2196_run0_eq (box27686_27_gram2196_run32_eq)

def box27686_27_gram2196 : Tree 12 := .close 55 0x86b996b898b696718621762186b996b861758193967186217621984061a576a28471a62161a5a62161a5a62161a58193a621984061a5a62161a5a62161a58073a653635297408493a27382735273217391439043637240313270984084a743a787a3807376536372a37153717031
private theorem box27686_27_gram2196_checked : box27686_27_gram2196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2194_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2196_run (by decide +kernel)

def box27686_27_gram2194 : Tree 12 := .split 7 0x97314031914375a1a47143717031 3 7 (61749709646715) box27686_27_gram2195 box27686_27_gram2196
private theorem box27686_27_gram2194_checked : box27686_27_gram2194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2193_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2194_run box27686_27_gram2194_left_eq box27686_27_gram2194_right_eq box27686_27_gram2195_checked box27686_27_gram2196_checked

private def box27686_27_gram2197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2193_right.bind (run row27686Orientation.signs 6 0x6372327087a175a1a4717031))).map Grid.toRows)
private def box27686_27_gram2197_run0 : Option (Grid 12) := box27686_27_gram2197_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2197_run0_eq : (box27686_27_gram2193_right.bind (run row27686Orientation.signs 6 0x6372327087a175a1a4717031)) = box27686_27_gram2197_run0 := by decide +kernel

private theorem box27686_27_gram2197_run : box27686_27_gram2193_right.bind (run row27686Orientation.signs 6 0x6372327087a175a1a4717031) = box27686_27_gram2197_run0 :=
  box27686_27_gram2197_run0_eq

private def box27686_27_gram2197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2197_run0 0 0 3 7 (61749709646715) false).map Grid.toRows)
private def box27686_27_gram2197_left : Option (Grid 12) := box27686_27_gram2197_leftRows.map Grid.ofRows
private theorem box27686_27_gram2197_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2197_run0 0 0 3 7 (61749709646715) false = box27686_27_gram2197_left := by decide +kernel

private def box27686_27_gram2197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2197_run0 0 0 3 7 (61749709646715) true).map Grid.toRows)
private def box27686_27_gram2197_right : Option (Grid 12) := box27686_27_gram2197_rightRows.map Grid.ofRows
private theorem box27686_27_gram2197_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2197_run0 0 0 3 7 (61749709646715) true = box27686_27_gram2197_right := by decide +kernel

private def box27686_27_gram2198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2197_left.bind (run row27686Orientation.signs 32 0x218682a3a2738173a3828732826186b996b898b6967186217621984086b996b884a798b6617587a1967186217621984086b961758173807382a196717621984084a76175a273827387a19731762161a5817321738073a65376539143904363524031327043a787a35273a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram2198_run0 : Option (Grid 12) := box27686_27_gram2198_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2198_run0_eq : (box27686_27_gram2197_left.bind (run row27686Orientation.signs 32 0x218682a3a2738173a3828732826186b996b898b6967186217621984086b996b884a798b6617587a1967186217621984086b961758173807382a196717621984084a76175a273827387a19731762161a5817321738073a65376539143904363524031327043a787a35273a3715371437170313270)) = box27686_27_gram2198_run0 := by decide +kernel

private def box27686_27_gram2198_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2198_run0.bind (run row27686Orientation.signs 26 0x218682a3a2738173a3828732826186b996b898b6967186217621984086b996b884a798b6617587a1967186217621984086b96175))).map Grid.toRows)
private def box27686_27_gram2198_run32 : Option (Grid 12) := box27686_27_gram2198_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2198_run32_eq : (box27686_27_gram2198_run0.bind (run row27686Orientation.signs 26 0x218682a3a2738173a3828732826186b996b898b6967186217621984086b996b884a798b6617587a1967186217621984086b96175)) = box27686_27_gram2198_run32 := by decide +kernel

private theorem box27686_27_gram2198_run : box27686_27_gram2197_left.bind (run row27686Orientation.signs 58 0x218682a3a2738173a3828732826186b996b898b6967186217621984086b996b884a798b6617587a1967186217621984086b961758173807382a196717621984084a76175a273827387a19731762161a5817321738073a65376539143904363524031327043a787a35273a3715371437170313270) = box27686_27_gram2198_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x218682a3a2738173a3828732826186b996b898b6967186217621984086b996b884a798b6617587a1967186217621984086b961758173807382a196717621984084a76175a273827387a19731762161a5817321738073a65376539143904363524031327043a787a35273a3715371437170313270 box27686_27_gram2198_run0_eq (box27686_27_gram2198_run32_eq)

def box27686_27_gram2198 : Tree 12 := .close 58 0x218682a3a2738173a3828732826186b996b898b6967186217621984086b996b884a798b6617587a1967186217621984086b961758173807382a196717621984084a76175a273827387a19731762161a5817321738073a65376539143904363524031327043a787a35273a3715371437170313270
private theorem box27686_27_gram2198_checked : box27686_27_gram2198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2197_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2198_run (by decide +kernel)

private def box27686_27_gram2199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2197_right.bind (run row27686Orientation.signs 32 0x409884a798b687a3a3828732826186b996b898b696718621762186b961758193967176219840617582a19731762184a061a58493a273827321738073a65376539143904363524031327043a787a35273a073a072a371537143717031))).map Grid.toRows)
private def box27686_27_gram2199_run0 : Option (Grid 12) := box27686_27_gram2199_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2199_run0_eq : (box27686_27_gram2197_right.bind (run row27686Orientation.signs 32 0x409884a798b687a3a3828732826186b996b898b696718621762186b961758193967176219840617582a19731762184a061a58493a273827321738073a65376539143904363524031327043a787a35273a073a072a371537143717031)) = box27686_27_gram2199_run0 := by decide +kernel

private def box27686_27_gram2199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2199_run0.bind (run row27686Orientation.signs 14 0x409884a798b687a3a3828732826186b996b898b696718621762186b9))).map Grid.toRows)
private def box27686_27_gram2199_run32 : Option (Grid 12) := box27686_27_gram2199_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2199_run32_eq : (box27686_27_gram2199_run0.bind (run row27686Orientation.signs 14 0x409884a798b687a3a3828732826186b996b898b696718621762186b9)) = box27686_27_gram2199_run32 := by decide +kernel

private theorem box27686_27_gram2199_run : box27686_27_gram2197_right.bind (run row27686Orientation.signs 46 0x409884a798b687a3a3828732826186b996b898b696718621762186b961758193967176219840617582a19731762184a061a58493a273827321738073a65376539143904363524031327043a787a35273a073a072a371537143717031) = box27686_27_gram2199_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x409884a798b687a3a3828732826186b996b898b696718621762186b961758193967176219840617582a19731762184a061a58493a273827321738073a65376539143904363524031327043a787a35273a073a072a371537143717031 box27686_27_gram2199_run0_eq (box27686_27_gram2199_run32_eq)

def box27686_27_gram2199 : Tree 12 := .close 46 0x409884a798b687a3a3828732826186b996b898b696718621762186b961758193967176219840617582a19731762184a061a58493a273827321738073a65376539143904363524031327043a787a35273a073a072a371537143717031
private theorem box27686_27_gram2199_checked : box27686_27_gram2199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2197_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2199_run (by decide +kernel)

def box27686_27_gram2197 : Tree 12 := .split 6 0x6372327087a175a1a4717031 3 7 (61749709646715) box27686_27_gram2198 box27686_27_gram2199
private theorem box27686_27_gram2197_checked : box27686_27_gram2197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2193_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2197_run box27686_27_gram2197_left_eq box27686_27_gram2197_right_eq box27686_27_gram2198_checked box27686_27_gram2199_checked

def box27686_27_gram2193 : Tree 12 := .split 4 0x43a782a1a471a371 1 7 (-61789466856046) box27686_27_gram2194 box27686_27_gram2197
private theorem box27686_27_gram2193_checked : box27686_27_gram2193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2183_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2193_run box27686_27_gram2193_left_eq box27686_27_gram2193_right_eq box27686_27_gram2194_checked box27686_27_gram2197_checked

def box27686_27_gram2183 : Tree 12 := .split 3 0x923032707031 1 10 (129890654105473) box27686_27_gram2184 box27686_27_gram2193
theorem box27686_27_gram2183_checked : box27686_27_gram2183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2165_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2183_run box27686_27_gram2183_left_eq box27686_27_gram2183_right_eq box27686_27_gram2184_checked box27686_27_gram2193_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
