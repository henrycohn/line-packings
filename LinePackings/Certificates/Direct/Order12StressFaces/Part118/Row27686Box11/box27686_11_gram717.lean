module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_11_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram716_left.bind (run row27686Orientation.signs 2 0x87a175a1))).map Grid.toRows)
private def box27686_11_gram717_run0 : Option (Grid 12) := box27686_11_gram717_run0Rows.map Grid.ofRows
private theorem box27686_11_gram717_run0_eq : (box27686_11_gram716_left.bind (run row27686Orientation.signs 2 0x87a175a1)) = box27686_11_gram717_run0 := by decide +kernel

private theorem box27686_11_gram717_run : box27686_11_gram716_left.bind (run row27686Orientation.signs 2 0x87a175a1) = box27686_11_gram717_run0 :=
  box27686_11_gram717_run0_eq

private def box27686_11_gram717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram717_run0 0 0 3 7 (97934230229851) false).map Grid.toRows)
private def box27686_11_gram717_left : Option (Grid 12) := box27686_11_gram717_leftRows.map Grid.ofRows
private theorem box27686_11_gram717_left_eq : splitChild? row27686Orientation.signs box27686_11_gram717_run0 0 0 3 7 (97934230229851) false = box27686_11_gram717_left := by decide +kernel

private def box27686_11_gram717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram717_run0 0 0 3 7 (97934230229851) true).map Grid.toRows)
private def box27686_11_gram717_right : Option (Grid 12) := box27686_11_gram717_rightRows.map Grid.ofRows
private theorem box27686_11_gram717_right_eq : splitChild? row27686Orientation.signs box27686_11_gram717_run0 0 0 3 7 (97934230229851) true = box27686_11_gram717_right := by decide +kernel

private def box27686_11_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram717_left.bind (run row27686Orientation.signs 6 0x923097833270983080737031))).map Grid.toRows)
private def box27686_11_gram718_run0 : Option (Grid 12) := box27686_11_gram718_run0Rows.map Grid.ofRows
private theorem box27686_11_gram718_run0_eq : (box27686_11_gram717_left.bind (run row27686Orientation.signs 6 0x923097833270983080737031)) = box27686_11_gram718_run0 := by decide +kernel

private theorem box27686_11_gram718_run : box27686_11_gram717_left.bind (run row27686Orientation.signs 6 0x923097833270983080737031) = box27686_11_gram718_run0 :=
  box27686_11_gram718_run0_eq

private def box27686_11_gram718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram718_run0 0 0 1 7 (-31178645585804) false).map Grid.toRows)
private def box27686_11_gram718_left : Option (Grid 12) := box27686_11_gram718_leftRows.map Grid.ofRows
private theorem box27686_11_gram718_left_eq : splitChild? row27686Orientation.signs box27686_11_gram718_run0 0 0 1 7 (-31178645585804) false = box27686_11_gram718_left := by decide +kernel

private def box27686_11_gram718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram718_run0 0 0 1 7 (-31178645585804) true).map Grid.toRows)
private def box27686_11_gram718_right : Option (Grid 12) := box27686_11_gram718_rightRows.map Grid.ofRows
private theorem box27686_11_gram718_right_eq : splitChild? row27686Orientation.signs box27686_11_gram718_run0 0 0 1 7 (-31178645585804) true = box27686_11_gram718_right := by decide +kernel

private def box27686_11_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram718_left.bind (run row27686Orientation.signs 32 0xa21021b8b298b19882a7b297b197a087819397839183827381732173807387a1b7817081987197418741703192a084909840b198b197b7857194a97491748193b7839783b18391838173807387a1b781a081408198718571847185419731873190318490b3989174b1938193978391838173807387a1a27140319840917484938193a9839783a27321739843914387a184a14371403184a084903270983043a784a591748173a073807387a175a1a4715471a3717031))).map Grid.toRows)
private def box27686_11_gram719_run0 : Option (Grid 12) := box27686_11_gram719_run0Rows.map Grid.ofRows
private theorem box27686_11_gram719_run0_eq : (box27686_11_gram718_left.bind (run row27686Orientation.signs 32 0xa21021b8b298b19882a7b297b197a087819397839183827381732173807387a1b7817081987197418741703192a084909840b198b197b7857194a97491748193b7839783b18391838173807387a1b781a081408198718571847185419731873190318490b3989174b1938193978391838173807387a1a27140319840917484938193a9839783a27321739843914387a184a14371403184a084903270983043a784a591748173a073807387a175a1a4715471a3717031)) = box27686_11_gram719_run0 := by decide +kernel

private def box27686_11_gram719_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram719_run0.bind (run row27686Orientation.signs 32 0xa21021b8b298b19882a7b297b197a087819397839183827381732173807387a1b7817081987197418741703192a084909840b198b197b7857194a97491748193b7839783b18391838173807387a1b781a081408198718571847185419731873190318490b3989174b1938193978391838173807387a1))).map Grid.toRows)
private def box27686_11_gram719_run32 : Option (Grid 12) := box27686_11_gram719_run32Rows.map Grid.ofRows
private theorem box27686_11_gram719_run32_eq : (box27686_11_gram719_run0.bind (run row27686Orientation.signs 32 0xa21021b8b298b19882a7b297b197a087819397839183827381732173807387a1b7817081987197418741703192a084909840b198b197b7857194a97491748193b7839783b18391838173807387a1b781a081408198718571847185419731873190318490b3989174b1938193978391838173807387a1)) = box27686_11_gram719_run32 := by decide +kernel

private def box27686_11_gram719_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram719_run32.bind (run row27686Orientation.signs 27 0xa21021b8b298b19882a7b297b197a087819397839183827381732173807387a1b7817081987197418741703192a084909840b198b197))).map Grid.toRows)
private def box27686_11_gram719_run64 : Option (Grid 12) := box27686_11_gram719_run64Rows.map Grid.ofRows
private theorem box27686_11_gram719_run64_eq : (box27686_11_gram719_run32.bind (run row27686Orientation.signs 27 0xa21021b8b298b19882a7b297b197a087819397839183827381732173807387a1b7817081987197418741703192a084909840b198b197)) = box27686_11_gram719_run64 := by decide +kernel

private theorem box27686_11_gram719_run : box27686_11_gram718_left.bind (run row27686Orientation.signs 91 0xa21021b8b298b19882a7b297b197a087819397839183827381732173807387a1b7817081987197418741703192a084909840b198b197b7857194a97491748193b7839783b18391838173807387a1b781a081408198718571847185419731873190318490b3989174b1938193978391838173807387a1a27140319840917484938193a9839783a27321739843914387a184a14371403184a084903270983043a784a591748173a073807387a175a1a4715471a3717031) = box27686_11_gram719_run64 :=
  run_from_eq row27686Orientation.signs 32 59 0xa21021b8b298b19882a7b297b197a087819397839183827381732173807387a1b7817081987197418741703192a084909840b198b197b7857194a97491748193b7839783b18391838173807387a1b781a081408198718571847185419731873190318490b3989174b1938193978391838173807387a1a27140319840917484938193a9839783a27321739843914387a184a14371403184a084903270983043a784a591748173a073807387a175a1a4715471a3717031 box27686_11_gram719_run0_eq (run_from_eq row27686Orientation.signs 32 27 0xa21021b8b298b19882a7b297b197a087819397839183827381732173807387a1b7817081987197418741703192a084909840b198b197b7857194a97491748193b7839783b18391838173807387a1b781a081408198718571847185419731873190318490b3989174b1938193978391838173807387a1 box27686_11_gram719_run32_eq (box27686_11_gram719_run64_eq))

def box27686_11_gram719 : Tree 12 := .close 91 0xa21021b8b298b19882a7b297b197a087819397839183827381732173807387a1b7817081987197418741703192a084909840b198b197b7857194a97491748193b7839783b18391838173807387a1b781a081408198718571847185419731873190318490b3989174b1938193978391838173807387a1a27140319840917484938193a9839783a27321739843914387a184a14371403184a084903270983043a784a591748173a073807387a175a1a4715471a3717031
private theorem box27686_11_gram719_checked : box27686_11_gram719.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram718_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram719_run (by decide +kernel)

private def box27686_11_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram718_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_11_gram720_run0 : Option (Grid 12) := box27686_11_gram720_run0Rows.map Grid.ofRows
private theorem box27686_11_gram720_run0_eq : (box27686_11_gram718_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_11_gram720_run0 := by decide +kernel

private theorem box27686_11_gram720_run : box27686_11_gram718_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_11_gram720_run0 :=
  box27686_11_gram720_run0_eq

private def box27686_11_gram720_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram720_run0 0 0 1 10 (77798873050951) false).map Grid.toRows)
private def box27686_11_gram720_left : Option (Grid 12) := box27686_11_gram720_leftRows.map Grid.ofRows
private theorem box27686_11_gram720_left_eq : splitChild? row27686Orientation.signs box27686_11_gram720_run0 0 0 1 10 (77798873050951) false = box27686_11_gram720_left := by decide +kernel

private def box27686_11_gram720_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram720_run0 0 0 1 10 (77798873050951) true).map Grid.toRows)
private def box27686_11_gram720_right : Option (Grid 12) := box27686_11_gram720_rightRows.map Grid.ofRows
private theorem box27686_11_gram720_right_eq : splitChild? row27686Orientation.signs box27686_11_gram720_run0 0 0 1 10 (77798873050951) true = box27686_11_gram720_right := by decide +kernel

private def box27686_11_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram720_left.bind (run row27686Orientation.signs 7 0x7653537187a175a154a1a4716320))).map Grid.toRows)
private def box27686_11_gram721_run0 : Option (Grid 12) := box27686_11_gram721_run0Rows.map Grid.ofRows
private theorem box27686_11_gram721_run0_eq : (box27686_11_gram720_left.bind (run row27686Orientation.signs 7 0x7653537187a175a154a1a4716320)) = box27686_11_gram721_run0 := by decide +kernel

private theorem box27686_11_gram721_run : box27686_11_gram720_left.bind (run row27686Orientation.signs 7 0x7653537187a175a154a1a4716320) = box27686_11_gram721_run0 :=
  box27686_11_gram721_run0_eq

private def box27686_11_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram721_run0 0 0 3 7 (91930326432614) false).map Grid.toRows)
private def box27686_11_gram721_left : Option (Grid 12) := box27686_11_gram721_leftRows.map Grid.ofRows
private theorem box27686_11_gram721_left_eq : splitChild? row27686Orientation.signs box27686_11_gram721_run0 0 0 3 7 (91930326432614) false = box27686_11_gram721_left := by decide +kernel

private def box27686_11_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram721_run0 0 0 3 7 (91930326432614) true).map Grid.toRows)
private def box27686_11_gram721_right : Option (Grid 12) := box27686_11_gram721_rightRows.map Grid.ofRows
private theorem box27686_11_gram721_right_eq : splitChild? row27686Orientation.signs box27686_11_gram721_run0 0 0 3 7 (91930326432614) true = box27686_11_gram721_right := by decide +kernel

private def box27686_11_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram721_left.bind (run row27686Orientation.signs 26 0x52868576867585738273763287a163a886a5a6858173a6537653635287a185a1327063208573527381736072a371537170313270))).map Grid.toRows)
private def box27686_11_gram722_run0 : Option (Grid 12) := box27686_11_gram722_run0Rows.map Grid.ofRows
private theorem box27686_11_gram722_run0_eq : (box27686_11_gram721_left.bind (run row27686Orientation.signs 26 0x52868576867585738273763287a163a886a5a6858173a6537653635287a185a1327063208573527381736072a371537170313270)) = box27686_11_gram722_run0 := by decide +kernel

private theorem box27686_11_gram722_run : box27686_11_gram721_left.bind (run row27686Orientation.signs 26 0x52868576867585738273763287a163a886a5a6858173a6537653635287a185a1327063208573527381736072a371537170313270) = box27686_11_gram722_run0 :=
  box27686_11_gram722_run0_eq

def box27686_11_gram722 : Tree 12 := .close 26 0x52868576867585738273763287a163a886a5a6858173a6537653635287a185a1327063208573527381736072a371537170313270
private theorem box27686_11_gram722_checked : box27686_11_gram722.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram721_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram722_run (by decide +kernel)

private def box27686_11_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram721_right.bind (run row27686Orientation.signs 32 0x98b696757632867163719541762196b863a8a6858675617591839173817387a185a1a6217621983086a561a597838573a273817321738073a6537653635287a13270983063205273817380736072a371537170313270))).map Grid.toRows)
private def box27686_11_gram723_run0 : Option (Grid 12) := box27686_11_gram723_run0Rows.map Grid.ofRows
private theorem box27686_11_gram723_run0_eq : (box27686_11_gram721_right.bind (run row27686Orientation.signs 32 0x98b696757632867163719541762196b863a8a6858675617591839173817387a185a1a6217621983086a561a597838573a273817321738073a6537653635287a13270983063205273817380736072a371537170313270)) = box27686_11_gram723_run0 := by decide +kernel

private def box27686_11_gram723_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram723_run0.bind (run row27686Orientation.signs 11 0x98b696757632867163719541762196b863a8a6858675))).map Grid.toRows)
private def box27686_11_gram723_run32 : Option (Grid 12) := box27686_11_gram723_run32Rows.map Grid.ofRows
private theorem box27686_11_gram723_run32_eq : (box27686_11_gram723_run0.bind (run row27686Orientation.signs 11 0x98b696757632867163719541762196b863a8a6858675)) = box27686_11_gram723_run32 := by decide +kernel

private theorem box27686_11_gram723_run : box27686_11_gram721_right.bind (run row27686Orientation.signs 43 0x98b696757632867163719541762196b863a8a6858675617591839173817387a185a1a6217621983086a561a597838573a273817321738073a6537653635287a13270983063205273817380736072a371537170313270) = box27686_11_gram723_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x98b696757632867163719541762196b863a8a6858675617591839173817387a185a1a6217621983086a561a597838573a273817321738073a6537653635287a13270983063205273817380736072a371537170313270 box27686_11_gram723_run0_eq (box27686_11_gram723_run32_eq)

def box27686_11_gram723 : Tree 12 := .close 43 0x98b696757632867163719541762196b863a8a6858675617591839173817387a185a1a6217621983086a561a597838573a273817321738073a6537653635287a13270983063205273817380736072a371537170313270
private theorem box27686_11_gram723_checked : box27686_11_gram723.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram721_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram723_run (by decide +kernel)

def box27686_11_gram721 : Tree 12 := .split 7 0x7653537187a175a154a1a4716320 3 7 (91930326432614) box27686_11_gram722 box27686_11_gram723
private theorem box27686_11_gram721_checked : box27686_11_gram721.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram720_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram721_run box27686_11_gram721_left_eq box27686_11_gram721_right_eq box27686_11_gram722_checked box27686_11_gram723_checked

private def box27686_11_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram720_right.bind (run row27686Orientation.signs 5 0x76536320607287a175a1))).map Grid.toRows)
private def box27686_11_gram724_run0 : Option (Grid 12) := box27686_11_gram724_run0Rows.map Grid.ofRows
private theorem box27686_11_gram724_run0_eq : (box27686_11_gram720_right.bind (run row27686Orientation.signs 5 0x76536320607287a175a1)) = box27686_11_gram724_run0 := by decide +kernel

private theorem box27686_11_gram724_run : box27686_11_gram720_right.bind (run row27686Orientation.signs 5 0x76536320607287a175a1) = box27686_11_gram724_run0 :=
  box27686_11_gram724_run0_eq

private def box27686_11_gram724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram724_run0 0 0 3 7 (91930326432614) false).map Grid.toRows)
private def box27686_11_gram724_left : Option (Grid 12) := box27686_11_gram724_leftRows.map Grid.ofRows
private theorem box27686_11_gram724_left_eq : splitChild? row27686Orientation.signs box27686_11_gram724_run0 0 0 3 7 (91930326432614) false = box27686_11_gram724_left := by decide +kernel

private def box27686_11_gram724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram724_run0 0 0 3 7 (91930326432614) true).map Grid.toRows)
private def box27686_11_gram724_right : Option (Grid 12) := box27686_11_gram724_rightRows.map Grid.ofRows
private theorem box27686_11_gram724_right_eq : splitChild? row27686Orientation.signs box27686_11_gram724_run0 0 0 3 7 (91930326432614) true = box27686_11_gram724_right := by decide +kernel

private def box27686_11_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram724_left.bind (run row27686Orientation.signs 24 0x706276816081618761758173807387a1762161a581732173a6537653635287a13270632052738173a371537170313270))).map Grid.toRows)
private def box27686_11_gram725_run0 : Option (Grid 12) := box27686_11_gram725_run0Rows.map Grid.ofRows
private theorem box27686_11_gram725_run0_eq : (box27686_11_gram724_left.bind (run row27686Orientation.signs 24 0x706276816081618761758173807387a1762161a581732173a6537653635287a13270632052738173a371537170313270)) = box27686_11_gram725_run0 := by decide +kernel

private theorem box27686_11_gram725_run : box27686_11_gram724_left.bind (run row27686Orientation.signs 24 0x706276816081618761758173807387a1762161a581732173a6537653635287a13270632052738173a371537170313270) = box27686_11_gram725_run0 :=
  box27686_11_gram725_run0_eq

def box27686_11_gram725 : Tree 12 := .close 24 0x706276816081618761758173807387a1762161a581732173a6537653635287a13270632052738173a371537170313270
private theorem box27686_11_gram725_checked : box27686_11_gram725.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram724_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram725_run (by decide +kernel)

private def box27686_11_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram724_right.bind (run row27686Orientation.signs 32 0xa0868076a6837683867380736073637260727632a6817681a67186716371762163a8a685867561758573817387a1a6718671762161a581732173a6537653a072635287a13270632052738173a0736072a371537170313270))).map Grid.toRows)
private def box27686_11_gram726_run0 : Option (Grid 12) := box27686_11_gram726_run0Rows.map Grid.ofRows
private theorem box27686_11_gram726_run0_eq : (box27686_11_gram724_right.bind (run row27686Orientation.signs 32 0xa0868076a6837683867380736073637260727632a6817681a67186716371762163a8a685867561758573817387a1a6718671762161a581732173a6537653a072635287a13270632052738173a0736072a371537170313270)) = box27686_11_gram726_run0 := by decide +kernel

private def box27686_11_gram726_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram726_run0.bind (run row27686Orientation.signs 12 0xa0868076a6837683867380736073637260727632a6817681))).map Grid.toRows)
private def box27686_11_gram726_run32 : Option (Grid 12) := box27686_11_gram726_run32Rows.map Grid.ofRows
private theorem box27686_11_gram726_run32_eq : (box27686_11_gram726_run0.bind (run row27686Orientation.signs 12 0xa0868076a6837683867380736073637260727632a6817681)) = box27686_11_gram726_run32 := by decide +kernel

private theorem box27686_11_gram726_run : box27686_11_gram724_right.bind (run row27686Orientation.signs 44 0xa0868076a6837683867380736073637260727632a6817681a67186716371762163a8a685867561758573817387a1a6718671762161a581732173a6537653a072635287a13270632052738173a0736072a371537170313270) = box27686_11_gram726_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0xa0868076a6837683867380736073637260727632a6817681a67186716371762163a8a685867561758573817387a1a6718671762161a581732173a6537653a072635287a13270632052738173a0736072a371537170313270 box27686_11_gram726_run0_eq (box27686_11_gram726_run32_eq)

def box27686_11_gram726 : Tree 12 := .close 44 0xa0868076a6837683867380736073637260727632a6817681a67186716371762163a8a685867561758573817387a1a6718671762161a581732173a6537653a072635287a13270632052738173a0736072a371537170313270
private theorem box27686_11_gram726_checked : box27686_11_gram726.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram724_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram726_run (by decide +kernel)

def box27686_11_gram724 : Tree 12 := .split 5 0x76536320607287a175a1 3 7 (91930326432614) box27686_11_gram725 box27686_11_gram726
private theorem box27686_11_gram724_checked : box27686_11_gram724.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram720_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram724_run box27686_11_gram724_left_eq box27686_11_gram724_right_eq box27686_11_gram725_checked box27686_11_gram726_checked

def box27686_11_gram720 : Tree 12 := .split 1 0x7031 1 10 (77798873050951) box27686_11_gram721 box27686_11_gram724
private theorem box27686_11_gram720_checked : box27686_11_gram720.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram718_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram720_run box27686_11_gram720_left_eq box27686_11_gram720_right_eq box27686_11_gram721_checked box27686_11_gram724_checked

def box27686_11_gram718 : Tree 12 := .split 6 0x923097833270983080737031 1 7 (-31178645585804) box27686_11_gram719 box27686_11_gram720
private theorem box27686_11_gram718_checked : box27686_11_gram718.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram717_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram718_run box27686_11_gram718_left_eq box27686_11_gram718_right_eq box27686_11_gram719_checked box27686_11_gram720_checked

private def box27686_11_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram717_right.bind (run row27686Orientation.signs 2 0x81739230))).map Grid.toRows)
private def box27686_11_gram727_run0 : Option (Grid 12) := box27686_11_gram727_run0Rows.map Grid.ofRows
private theorem box27686_11_gram727_run0_eq : (box27686_11_gram717_right.bind (run row27686Orientation.signs 2 0x81739230)) = box27686_11_gram727_run0 := by decide +kernel

private theorem box27686_11_gram727_run : box27686_11_gram717_right.bind (run row27686Orientation.signs 2 0x81739230) = box27686_11_gram727_run0 :=
  box27686_11_gram727_run0_eq

private def box27686_11_gram727_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram727_run0 0 0 1 7 (-31178645585804) false).map Grid.toRows)
private def box27686_11_gram727_left : Option (Grid 12) := box27686_11_gram727_leftRows.map Grid.ofRows
private theorem box27686_11_gram727_left_eq : splitChild? row27686Orientation.signs box27686_11_gram727_run0 0 0 1 7 (-31178645585804) false = box27686_11_gram727_left := by decide +kernel

private def box27686_11_gram727_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram727_run0 0 0 1 7 (-31178645585804) true).map Grid.toRows)
private def box27686_11_gram727_right : Option (Grid 12) := box27686_11_gram727_rightRows.map Grid.ofRows
private theorem box27686_11_gram727_right_eq : splitChild? row27686Orientation.signs box27686_11_gram727_run0 0 0 1 7 (-31178645585804) true = box27686_11_gram727_right := by decide +kernel

private def box27686_11_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram727_left.bind (run row27686Orientation.signs 32 0x9762974192a0a980768096709840762086b976b960a996b8b798a087a68571847084a9749174819397839183817380739672607287a1b781a481a08170814081987185718471974187418541903192a08490a980984086409174b19381939783918381738073647287a1a081408184718731903142a084909840b39891748193b7839783918381738073645387a1a08140818471a27187418490984063209174849397838173217380739843914387a184a140815471437184a084903270983084a743a7a2738173a0738073607287a175a1a471a371637176517031))).map Grid.toRows)
private def box27686_11_gram728_run0 : Option (Grid 12) := box27686_11_gram728_run0Rows.map Grid.ofRows
private theorem box27686_11_gram728_run0_eq : (box27686_11_gram727_left.bind (run row27686Orientation.signs 32 0x9762974192a0a980768096709840762086b976b960a996b8b798a087a68571847084a9749174819397839183817380739672607287a1b781a481a08170814081987185718471974187418541903192a08490a980984086409174b19381939783918381738073647287a1a081408184718731903142a084909840b39891748193b7839783918381738073645387a1a08140818471a27187418490984063209174849397838173217380739843914387a184a140815471437184a084903270983084a743a7a2738173a0738073607287a175a1a471a371637176517031)) = box27686_11_gram728_run0 := by decide +kernel

private def box27686_11_gram728_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram728_run0.bind (run row27686Orientation.signs 32 0x9762974192a0a980768096709840762086b976b960a996b8b798a087a68571847084a9749174819397839183817380739672607287a1b781a481a08170814081987185718471974187418541903192a08490a980984086409174b19381939783918381738073647287a1a081408184718731903142a084909840b39891748193b7839783918381738073645387a1a08140818471a271874184909840))).map Grid.toRows)
private def box27686_11_gram728_run32 : Option (Grid 12) := box27686_11_gram728_run32Rows.map Grid.ofRows
private theorem box27686_11_gram728_run32_eq : (box27686_11_gram728_run0.bind (run row27686Orientation.signs 32 0x9762974192a0a980768096709840762086b976b960a996b8b798a087a68571847084a9749174819397839183817380739672607287a1b781a481a08170814081987185718471974187418541903192a08490a980984086409174b19381939783918381738073647287a1a081408184718731903142a084909840b39891748193b7839783918381738073645387a1a08140818471a271874184909840)) = box27686_11_gram728_run32 := by decide +kernel

private def box27686_11_gram728_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram728_run32.bind (run row27686Orientation.signs 32 0x9762974192a0a980768096709840762086b976b960a996b8b798a087a68571847084a9749174819397839183817380739672607287a1b781a481a08170814081987185718471974187418541903192a08490a980984086409174b193))).map Grid.toRows)
private def box27686_11_gram728_run64 : Option (Grid 12) := box27686_11_gram728_run64Rows.map Grid.ofRows
private theorem box27686_11_gram728_run64_eq : (box27686_11_gram728_run32.bind (run row27686Orientation.signs 32 0x9762974192a0a980768096709840762086b976b960a996b8b798a087a68571847084a9749174819397839183817380739672607287a1b781a481a08170814081987185718471974187418541903192a08490a980984086409174b193)) = box27686_11_gram728_run64 := by decide +kernel

private def box27686_11_gram728_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram728_run64.bind (run row27686Orientation.signs 14 0x9762974192a0a980768096709840762086b976b960a996b8b798a087))).map Grid.toRows)
private def box27686_11_gram728_run96 : Option (Grid 12) := box27686_11_gram728_run96Rows.map Grid.ofRows
private theorem box27686_11_gram728_run96_eq : (box27686_11_gram728_run64.bind (run row27686Orientation.signs 14 0x9762974192a0a980768096709840762086b976b960a996b8b798a087)) = box27686_11_gram728_run96 := by decide +kernel

private theorem box27686_11_gram728_run : box27686_11_gram727_left.bind (run row27686Orientation.signs 110 0x9762974192a0a980768096709840762086b976b960a996b8b798a087a68571847084a9749174819397839183817380739672607287a1b781a481a08170814081987185718471974187418541903192a08490a980984086409174b19381939783918381738073647287a1a081408184718731903142a084909840b39891748193b7839783918381738073645387a1a08140818471a27187418490984063209174849397838173217380739843914387a184a140815471437184a084903270983084a743a7a2738173a0738073607287a175a1a471a371637176517031) = box27686_11_gram728_run96 :=
  run_from_eq row27686Orientation.signs 32 78 0x9762974192a0a980768096709840762086b976b960a996b8b798a087a68571847084a9749174819397839183817380739672607287a1b781a481a08170814081987185718471974187418541903192a08490a980984086409174b19381939783918381738073647287a1a081408184718731903142a084909840b39891748193b7839783918381738073645387a1a08140818471a27187418490984063209174849397838173217380739843914387a184a140815471437184a084903270983084a743a7a2738173a0738073607287a175a1a471a371637176517031 box27686_11_gram728_run0_eq (run_from_eq row27686Orientation.signs 32 46 0x9762974192a0a980768096709840762086b976b960a996b8b798a087a68571847084a9749174819397839183817380739672607287a1b781a481a08170814081987185718471974187418541903192a08490a980984086409174b19381939783918381738073647287a1a081408184718731903142a084909840b39891748193b7839783918381738073645387a1a08140818471a271874184909840 box27686_11_gram728_run32_eq (run_from_eq row27686Orientation.signs 32 14 0x9762974192a0a980768096709840762086b976b960a996b8b798a087a68571847084a9749174819397839183817380739672607287a1b781a481a08170814081987185718471974187418541903192a08490a980984086409174b193 box27686_11_gram728_run64_eq (box27686_11_gram728_run96_eq)))

def box27686_11_gram728 : Tree 12 := .close 110 0x9762974192a0a980768096709840762086b976b960a996b8b798a087a68571847084a9749174819397839183817380739672607287a1b781a481a08170814081987185718471974187418541903192a08490a980984086409174b19381939783918381738073647287a1a081408184718731903142a084909840b39891748193b7839783918381738073645387a1a08140818471a27187418490984063209174849397838173217380739843914387a184a140815471437184a084903270983084a743a7a2738173a0738073607287a175a1a471a371637176517031
private theorem box27686_11_gram728_checked : box27686_11_gram728.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram727_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram728_run (by decide +kernel)

private def box27686_11_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram727_right.bind (run row27686Orientation.signs 5 0x21739143327043717031))).map Grid.toRows)
private def box27686_11_gram729_run0 : Option (Grid 12) := box27686_11_gram729_run0Rows.map Grid.ofRows
private theorem box27686_11_gram729_run0_eq : (box27686_11_gram727_right.bind (run row27686Orientation.signs 5 0x21739143327043717031)) = box27686_11_gram729_run0 := by decide +kernel

private theorem box27686_11_gram729_run : box27686_11_gram727_right.bind (run row27686Orientation.signs 5 0x21739143327043717031) = box27686_11_gram729_run0 :=
  box27686_11_gram729_run0_eq

private def box27686_11_gram729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram729_run0 0 0 1 10 (77798873050951) false).map Grid.toRows)
private def box27686_11_gram729_left : Option (Grid 12) := box27686_11_gram729_leftRows.map Grid.ofRows
private theorem box27686_11_gram729_left_eq : splitChild? row27686Orientation.signs box27686_11_gram729_run0 0 0 1 10 (77798873050951) false = box27686_11_gram729_left := by decide +kernel

private def box27686_11_gram729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram729_run0 0 0 1 10 (77798873050951) true).map Grid.toRows)
private def box27686_11_gram729_right : Option (Grid 12) := box27686_11_gram729_rightRows.map Grid.ofRows
private theorem box27686_11_gram729_right_eq : splitChild? row27686Orientation.signs box27686_11_gram729_run0 0 0 1 10 (77798873050951) true = box27686_11_gram729_right := by decide +kernel

private def box27686_11_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram729_left.bind (run row27686Orientation.signs 17 0x76536320607276539830632084a7607287a1547153718173807387a175a1a471a271))).map Grid.toRows)
private def box27686_11_gram730_run0 : Option (Grid 12) := box27686_11_gram730_run0Rows.map Grid.ofRows
private theorem box27686_11_gram730_run0_eq : (box27686_11_gram729_left.bind (run row27686Orientation.signs 17 0x76536320607276539830632084a7607287a1547153718173807387a175a1a471a271)) = box27686_11_gram730_run0 := by decide +kernel

private theorem box27686_11_gram730_run : box27686_11_gram729_left.bind (run row27686Orientation.signs 17 0x76536320607276539830632084a7607287a1547153718173807387a175a1a471a271) = box27686_11_gram730_run0 :=
  box27686_11_gram730_run0_eq

private def box27686_11_gram730_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram730_run0 0 0 3 7 (103938134027088) false).map Grid.toRows)
private def box27686_11_gram730_left : Option (Grid 12) := box27686_11_gram730_leftRows.map Grid.ofRows
private theorem box27686_11_gram730_left_eq : splitChild? row27686Orientation.signs box27686_11_gram730_run0 0 0 3 7 (103938134027088) false = box27686_11_gram730_left := by decide +kernel

private def box27686_11_gram730_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram730_run0 0 0 3 7 (103938134027088) true).map Grid.toRows)
private def box27686_11_gram730_right : Option (Grid 12) := box27686_11_gram730_rightRows.map Grid.ofRows
private theorem box27686_11_gram730_right_eq : splitChild? row27686Orientation.signs box27686_11_gram730_run0 0 0 3 7 (103938134027088) true = box27686_11_gram730_right := by decide +kernel

private def box27686_11_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram730_left.bind (run row27686Orientation.signs 32 0x409898b69675978384a186719541762196b88675617585a186719831762161a5918385738173a6537653635263205273217340513270983080735073a37153717031))).map Grid.toRows)
private def box27686_11_gram731_run0 : Option (Grid 12) := box27686_11_gram731_run0Rows.map Grid.ofRows
private theorem box27686_11_gram731_run0_eq : (box27686_11_gram730_left.bind (run row27686Orientation.signs 32 0x409898b69675978384a186719541762196b88675617585a186719831762161a5918385738173a6537653635263205273217340513270983080735073a37153717031)) = box27686_11_gram731_run0 := by decide +kernel

private def box27686_11_gram731_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram731_run0.bind (run row27686Orientation.signs 1 0x4098))).map Grid.toRows)
private def box27686_11_gram731_run32 : Option (Grid 12) := box27686_11_gram731_run32Rows.map Grid.ofRows
private theorem box27686_11_gram731_run32_eq : (box27686_11_gram731_run0.bind (run row27686Orientation.signs 1 0x4098)) = box27686_11_gram731_run32 := by decide +kernel

private theorem box27686_11_gram731_run : box27686_11_gram730_left.bind (run row27686Orientation.signs 33 0x409898b69675978384a186719541762196b88675617585a186719831762161a5918385738173a6537653635263205273217340513270983080735073a37153717031) = box27686_11_gram731_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x409898b69675978384a186719541762196b88675617585a186719831762161a5918385738173a6537653635263205273217340513270983080735073a37153717031 box27686_11_gram731_run0_eq (box27686_11_gram731_run32_eq)

def box27686_11_gram731 : Tree 12 := .close 33 0x409898b69675978384a186719541762196b88675617585a186719831762161a5918385738173a6537653635263205273217340513270983080735073a37153717031
private theorem box27686_11_gram731_checked : box27686_11_gram731.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram730_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram731_run (by decide +kernel)

private def box27686_11_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram730_right.bind (run row27686Orientation.signs 32 0x82655263856252a1867182717621218086b996b863a882b661a5a685a690864086b996b8b2976453b7929672607287a1b7816371983192a06370864086b996b8b297b19761a5a685a97497839183857382738173807376536453b7929672607287a184a1b781a0816371a2719831903192a04390b18063708640b09864a561a5a685a974b193b7839783918381732173807376536453607287a185a184a1a081a271405198319031503121a0849063703270b3a8b0a8a9839183857352738173a073807350737653a0726072a3716371537143717031))).map Grid.toRows)
private def box27686_11_gram732_run0 : Option (Grid 12) := box27686_11_gram732_run0Rows.map Grid.ofRows
private theorem box27686_11_gram732_run0_eq : (box27686_11_gram730_right.bind (run row27686Orientation.signs 32 0x82655263856252a1867182717621218086b996b863a882b661a5a685a690864086b996b8b2976453b7929672607287a1b7816371983192a06370864086b996b8b297b19761a5a685a97497839183857382738173807376536453b7929672607287a184a1b781a0816371a2719831903192a04390b18063708640b09864a561a5a685a974b193b7839783918381732173807376536453607287a185a184a1a081a271405198319031503121a0849063703270b3a8b0a8a9839183857352738173a073807350737653a0726072a3716371537143717031)) = box27686_11_gram732_run0 := by decide +kernel

private def box27686_11_gram732_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram732_run0.bind (run row27686Orientation.signs 32 0x82655263856252a1867182717621218086b996b863a882b661a5a685a690864086b996b8b2976453b7929672607287a1b7816371983192a06370864086b996b8b297b19761a5a685a97497839183857382738173807376536453b7929672607287a184a1b781a0816371a2719831903192a04390b18063708640b09864a561a5a685a974b193b7839783918381732173807376536453))).map Grid.toRows)
private def box27686_11_gram732_run32 : Option (Grid 12) := box27686_11_gram732_run32Rows.map Grid.ofRows
private theorem box27686_11_gram732_run32_eq : (box27686_11_gram732_run0.bind (run row27686Orientation.signs 32 0x82655263856252a1867182717621218086b996b863a882b661a5a685a690864086b996b8b2976453b7929672607287a1b7816371983192a06370864086b996b8b297b19761a5a685a97497839183857382738173807376536453b7929672607287a184a1b781a0816371a2719831903192a04390b18063708640b09864a561a5a685a974b193b7839783918381732173807376536453)) = box27686_11_gram732_run32 := by decide +kernel

private def box27686_11_gram732_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram732_run32.bind (run row27686Orientation.signs 32 0x82655263856252a1867182717621218086b996b863a882b661a5a685a690864086b996b8b2976453b7929672607287a1b7816371983192a06370864086b996b8b297b19761a5a685a974978391838573827381738073))).map Grid.toRows)
private def box27686_11_gram732_run64 : Option (Grid 12) := box27686_11_gram732_run64Rows.map Grid.ofRows
private theorem box27686_11_gram732_run64_eq : (box27686_11_gram732_run32.bind (run row27686Orientation.signs 32 0x82655263856252a1867182717621218086b996b863a882b661a5a685a690864086b996b8b2976453b7929672607287a1b7816371983192a06370864086b996b8b297b19761a5a685a974978391838573827381738073)) = box27686_11_gram732_run64 := by decide +kernel

private def box27686_11_gram732_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram732_run64.bind (run row27686Orientation.signs 11 0x82655263856252a1867182717621218086b996b863a8))).map Grid.toRows)
private def box27686_11_gram732_run96 : Option (Grid 12) := box27686_11_gram732_run96Rows.map Grid.ofRows
private theorem box27686_11_gram732_run96_eq : (box27686_11_gram732_run64.bind (run row27686Orientation.signs 11 0x82655263856252a1867182717621218086b996b863a8)) = box27686_11_gram732_run96 := by decide +kernel

private theorem box27686_11_gram732_run : box27686_11_gram730_right.bind (run row27686Orientation.signs 107 0x82655263856252a1867182717621218086b996b863a882b661a5a685a690864086b996b8b2976453b7929672607287a1b7816371983192a06370864086b996b8b297b19761a5a685a97497839183857382738173807376536453b7929672607287a184a1b781a0816371a2719831903192a04390b18063708640b09864a561a5a685a974b193b7839783918381732173807376536453607287a185a184a1a081a271405198319031503121a0849063703270b3a8b0a8a9839183857352738173a073807350737653a0726072a3716371537143717031) = box27686_11_gram732_run96 :=
  run_from_eq row27686Orientation.signs 32 75 0x82655263856252a1867182717621218086b996b863a882b661a5a685a690864086b996b8b2976453b7929672607287a1b7816371983192a06370864086b996b8b297b19761a5a685a97497839183857382738173807376536453b7929672607287a184a1b781a0816371a2719831903192a04390b18063708640b09864a561a5a685a974b193b7839783918381732173807376536453607287a185a184a1a081a271405198319031503121a0849063703270b3a8b0a8a9839183857352738173a073807350737653a0726072a3716371537143717031 box27686_11_gram732_run0_eq (run_from_eq row27686Orientation.signs 32 43 0x82655263856252a1867182717621218086b996b863a882b661a5a685a690864086b996b8b2976453b7929672607287a1b7816371983192a06370864086b996b8b297b19761a5a685a97497839183857382738173807376536453b7929672607287a184a1b781a0816371a2719831903192a04390b18063708640b09864a561a5a685a974b193b7839783918381732173807376536453 box27686_11_gram732_run32_eq (run_from_eq row27686Orientation.signs 32 11 0x82655263856252a1867182717621218086b996b863a882b661a5a685a690864086b996b8b2976453b7929672607287a1b7816371983192a06370864086b996b8b297b19761a5a685a974978391838573827381738073 box27686_11_gram732_run64_eq (box27686_11_gram732_run96_eq)))

def box27686_11_gram732 : Tree 12 := .close 107 0x82655263856252a1867182717621218086b996b863a882b661a5a685a690864086b996b8b2976453b7929672607287a1b7816371983192a06370864086b996b8b297b19761a5a685a97497839183857382738173807376536453b7929672607287a184a1b781a0816371a2719831903192a04390b18063708640b09864a561a5a685a974b193b7839783918381732173807376536453607287a185a184a1a081a271405198319031503121a0849063703270b3a8b0a8a9839183857352738173a073807350737653a0726072a3716371537143717031
private theorem box27686_11_gram732_checked : box27686_11_gram732.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram730_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram732_run (by decide +kernel)

def box27686_11_gram730 : Tree 12 := .split 17 0x76536320607276539830632084a7607287a1547153718173807387a175a1a471a271 3 7 (103938134027088) box27686_11_gram731 box27686_11_gram732
private theorem box27686_11_gram730_checked : box27686_11_gram730.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram729_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram730_run box27686_11_gram730_left_eq box27686_11_gram730_right_eq box27686_11_gram731_checked box27686_11_gram732_checked

private def box27686_11_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram729_right.bind (run row27686Orientation.signs 10 0x9830807376534051632050736072547175a1a471))).map Grid.toRows)
private def box27686_11_gram733_run0 : Option (Grid 12) := box27686_11_gram733_run0Rows.map Grid.ofRows
private theorem box27686_11_gram733_run0_eq : (box27686_11_gram729_right.bind (run row27686Orientation.signs 10 0x9830807376534051632050736072547175a1a471)) = box27686_11_gram733_run0 := by decide +kernel

private theorem box27686_11_gram733_run : box27686_11_gram729_right.bind (run row27686Orientation.signs 10 0x9830807376534051632050736072547175a1a471) = box27686_11_gram733_run0 :=
  box27686_11_gram733_run0_eq

private def box27686_11_gram733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram733_run0 0 0 3 7 (103938134027088) false).map Grid.toRows)
private def box27686_11_gram733_left : Option (Grid 12) := box27686_11_gram733_leftRows.map Grid.ofRows
private theorem box27686_11_gram733_left_eq : splitChild? row27686Orientation.signs box27686_11_gram733_run0 0 0 3 7 (103938134027088) false = box27686_11_gram733_left := by decide +kernel

private def box27686_11_gram733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram733_run0 0 0 3 7 (103938134027088) true).map Grid.toRows)
private def box27686_11_gram733_right : Option (Grid 12) := box27686_11_gram733_rightRows.map Grid.ofRows
private theorem box27686_11_gram733_right_eq : splitChild? row27686Orientation.signs box27686_11_gram733_run0 0 0 3 7 (103938134027088) true = box27686_11_gram733_right := by decide +kernel

private def box27686_11_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram733_left.bind (run row27686Orientation.signs 30 0x98b69675978387a186719541762196b88675617586718571762161a5a65376536352983063205273817321738073607287a132707653a37153717031))).map Grid.toRows)
private def box27686_11_gram734_run0 : Option (Grid 12) := box27686_11_gram734_run0Rows.map Grid.ofRows
private theorem box27686_11_gram734_run0_eq : (box27686_11_gram733_left.bind (run row27686Orientation.signs 30 0x98b69675978387a186719541762196b88675617586718571762161a5a65376536352983063205273817321738073607287a132707653a37153717031)) = box27686_11_gram734_run0 := by decide +kernel

private theorem box27686_11_gram734_run : box27686_11_gram733_left.bind (run row27686Orientation.signs 30 0x98b69675978387a186719541762196b88675617586718571762161a5a65376536352983063205273817321738073607287a132707653a37153717031) = box27686_11_gram734_run0 :=
  box27686_11_gram734_run0_eq

def box27686_11_gram734 : Tree 12 := .close 30 0x98b69675978387a186719541762196b88675617586718571762161a5a65376536352983063205273817321738073607287a132707653a37153717031
private theorem box27686_11_gram734_checked : box27686_11_gram734.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram733_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram734_run (by decide +kernel)

private def box27686_11_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram733_right.bind (run row27686Orientation.signs 32 0x63707692607296b87692967292a0864096b8a9749783645360726370864098308073645376929672607287a184a192a0632096b8a97497838640983081738073765364536472607287a184a1a27140518490439063205273817321737653607287a150a14051503184a084903270632043a7a983a0737653a0726072a3716371537170313270))).map Grid.toRows)
private def box27686_11_gram735_run0 : Option (Grid 12) := box27686_11_gram735_run0Rows.map Grid.ofRows
private theorem box27686_11_gram735_run0_eq : (box27686_11_gram733_right.bind (run row27686Orientation.signs 32 0x63707692607296b87692967292a0864096b8a9749783645360726370864098308073645376929672607287a184a192a0632096b8a97497838640983081738073765364536472607287a184a1a27140518490439063205273817321737653607287a150a14051503184a084903270632043a7a983a0737653a0726072a3716371537170313270)) = box27686_11_gram735_run0 := by decide +kernel

private def box27686_11_gram735_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram735_run0.bind (run row27686Orientation.signs 32 0x63707692607296b87692967292a0864096b8a9749783645360726370864098308073645376929672607287a184a192a0632096b8a97497838640983081738073765364536472))).map Grid.toRows)
private def box27686_11_gram735_run32 : Option (Grid 12) := box27686_11_gram735_run32Rows.map Grid.ofRows
private theorem box27686_11_gram735_run32_eq : (box27686_11_gram735_run0.bind (run row27686Orientation.signs 32 0x63707692607296b87692967292a0864096b8a9749783645360726370864098308073645376929672607287a184a192a0632096b8a97497838640983081738073765364536472)) = box27686_11_gram735_run32 := by decide +kernel

private def box27686_11_gram735_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram735_run32.bind (run row27686Orientation.signs 3 0x637076926072))).map Grid.toRows)
private def box27686_11_gram735_run64 : Option (Grid 12) := box27686_11_gram735_run64Rows.map Grid.ofRows
private theorem box27686_11_gram735_run64_eq : (box27686_11_gram735_run32.bind (run row27686Orientation.signs 3 0x637076926072)) = box27686_11_gram735_run64 := by decide +kernel

private theorem box27686_11_gram735_run : box27686_11_gram733_right.bind (run row27686Orientation.signs 67 0x63707692607296b87692967292a0864096b8a9749783645360726370864098308073645376929672607287a184a192a0632096b8a97497838640983081738073765364536472607287a184a1a27140518490439063205273817321737653607287a150a14051503184a084903270632043a7a983a0737653a0726072a3716371537170313270) = box27686_11_gram735_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x63707692607296b87692967292a0864096b8a9749783645360726370864098308073645376929672607287a184a192a0632096b8a97497838640983081738073765364536472607287a184a1a27140518490439063205273817321737653607287a150a14051503184a084903270632043a7a983a0737653a0726072a3716371537170313270 box27686_11_gram735_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x63707692607296b87692967292a0864096b8a9749783645360726370864098308073645376929672607287a184a192a0632096b8a97497838640983081738073765364536472 box27686_11_gram735_run32_eq (box27686_11_gram735_run64_eq))

private def box27686_11_gram735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram735_run64 0 0 1 7 (-25351117152660) false).map Grid.toRows)
private def box27686_11_gram735_left : Option (Grid 12) := box27686_11_gram735_leftRows.map Grid.ofRows
private theorem box27686_11_gram735_left_eq : splitChild? row27686Orientation.signs box27686_11_gram735_run64 0 0 1 7 (-25351117152660) false = box27686_11_gram735_left := by decide +kernel

private def box27686_11_gram735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram735_run64 0 0 1 7 (-25351117152660) true).map Grid.toRows)
private def box27686_11_gram735_right : Option (Grid 12) := box27686_11_gram735_rightRows.map Grid.ofRows
private theorem box27686_11_gram735_right_eq : splitChild? row27686Orientation.signs box27686_11_gram735_run64 0 0 1 7 (-25351117152660) true = box27686_11_gram735_right := by decide +kernel

private def box27686_11_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram735_left.bind (run row27686Orientation.signs 28 0x98b6967586759783975398435371437195418541762184a043a761a59174918381732173a073a653635287a175a18571a4715471a3715371))).map Grid.toRows)
private def box27686_11_gram736_run0 : Option (Grid 12) := box27686_11_gram736_run0Rows.map Grid.ofRows
private theorem box27686_11_gram736_run0_eq : (box27686_11_gram735_left.bind (run row27686Orientation.signs 28 0x98b6967586759783975398435371437195418541762184a043a761a59174918381732173a073a653635287a175a18571a4715471a3715371)) = box27686_11_gram736_run0 := by decide +kernel

private theorem box27686_11_gram736_run : box27686_11_gram735_left.bind (run row27686Orientation.signs 28 0x98b6967586759783975398435371437195418541762184a043a761a59174918381732173a073a653635287a175a18571a4715471a3715371) = box27686_11_gram736_run0 :=
  box27686_11_gram736_run0_eq

def box27686_11_gram736 : Tree 12 := .close 28 0x98b6967586759783975398435371437195418541762184a043a761a59174918381732173a073a653635287a175a18571a4715471a3715371
private theorem box27686_11_gram736_checked : box27686_11_gram736.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram735_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram736_run (by decide +kernel)

private def box27686_11_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram735_right.bind (run row27686Orientation.signs 31 0x63b996b8b39898b69675867563758573975353719541762121a0983096b821a761a5a0738073a6539143a072635287a175a1a37153714371a27170318640))).map Grid.toRows)
private def box27686_11_gram737_run0 : Option (Grid 12) := box27686_11_gram737_run0Rows.map Grid.ofRows
private theorem box27686_11_gram737_run0_eq : (box27686_11_gram735_right.bind (run row27686Orientation.signs 31 0x63b996b8b39898b69675867563758573975353719541762121a0983096b821a761a5a0738073a6539143a072635287a175a1a37153714371a27170318640)) = box27686_11_gram737_run0 := by decide +kernel

private theorem box27686_11_gram737_run : box27686_11_gram735_right.bind (run row27686Orientation.signs 31 0x63b996b8b39898b69675867563758573975353719541762121a0983096b821a761a5a0738073a6539143a072635287a175a1a37153714371a27170318640) = box27686_11_gram737_run0 :=
  box27686_11_gram737_run0_eq

def box27686_11_gram737 : Tree 12 := .close 31 0x63b996b8b39898b69675867563758573975353719541762121a0983096b821a761a5a0738073a6539143a072635287a175a1a37153714371a27170318640
private theorem box27686_11_gram737_checked : box27686_11_gram737.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram735_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram737_run (by decide +kernel)

def box27686_11_gram735 : Tree 12 := .split 67 0x63707692607296b87692967292a0864096b8a9749783645360726370864098308073645376929672607287a184a192a0632096b8a97497838640983081738073765364536472607287a184a1a27140518490439063205273817321737653607287a150a14051503184a084903270632043a7a983a0737653a0726072a3716371537170313270 1 7 (-25351117152660) box27686_11_gram736 box27686_11_gram737
private theorem box27686_11_gram735_checked : box27686_11_gram735.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram733_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram735_run box27686_11_gram735_left_eq box27686_11_gram735_right_eq box27686_11_gram736_checked box27686_11_gram737_checked

def box27686_11_gram733 : Tree 12 := .split 10 0x9830807376534051632050736072547175a1a471 3 7 (103938134027088) box27686_11_gram734 box27686_11_gram735
private theorem box27686_11_gram733_checked : box27686_11_gram733.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram729_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram733_run box27686_11_gram733_left_eq box27686_11_gram733_right_eq box27686_11_gram734_checked box27686_11_gram735_checked

def box27686_11_gram729 : Tree 12 := .split 5 0x21739143327043717031 1 10 (77798873050951) box27686_11_gram730 box27686_11_gram733
private theorem box27686_11_gram729_checked : box27686_11_gram729.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram727_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram729_run box27686_11_gram729_left_eq box27686_11_gram729_right_eq box27686_11_gram730_checked box27686_11_gram733_checked

def box27686_11_gram727 : Tree 12 := .split 2 0x81739230 1 7 (-31178645585804) box27686_11_gram728 box27686_11_gram729
private theorem box27686_11_gram727_checked : box27686_11_gram727.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram717_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram727_run box27686_11_gram727_left_eq box27686_11_gram727_right_eq box27686_11_gram728_checked box27686_11_gram729_checked

def box27686_11_gram717 : Tree 12 := .split 2 0x87a175a1 3 7 (97934230229851) box27686_11_gram718 box27686_11_gram727
theorem box27686_11_gram717_checked : box27686_11_gram717.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram716_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram717_run box27686_11_gram717_left_eq box27686_11_gram717_right_eq box27686_11_gram718_checked box27686_11_gram727_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
