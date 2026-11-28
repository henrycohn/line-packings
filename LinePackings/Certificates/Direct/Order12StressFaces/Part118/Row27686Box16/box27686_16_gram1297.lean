module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram1297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1285_right.bind (run row27686Orientation.signs 6 0xa051923043a75073a3717031))).map Grid.toRows)
private def box27686_16_gram1297_run0 : Option (Grid 12) := box27686_16_gram1297_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1297_run0_eq : (box27686_16_gram1285_right.bind (run row27686Orientation.signs 6 0xa051923043a75073a3717031)) = box27686_16_gram1297_run0 := by decide +kernel

private theorem box27686_16_gram1297_run : box27686_16_gram1285_right.bind (run row27686Orientation.signs 6 0xa051923043a75073a3717031) = box27686_16_gram1297_run0 :=
  box27686_16_gram1297_run0_eq

private def box27686_16_gram1297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1297_run0 0 0 1 7 (-56861732013596) false).map Grid.toRows)
private def box27686_16_gram1297_left : Option (Grid 12) := box27686_16_gram1297_leftRows.map Grid.ofRows
private theorem box27686_16_gram1297_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1297_run0 0 0 1 7 (-56861732013596) false = box27686_16_gram1297_left := by decide +kernel

private def box27686_16_gram1297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1297_run0 0 0 1 7 (-56861732013596) true).map Grid.toRows)
private def box27686_16_gram1297_right : Option (Grid 12) := box27686_16_gram1297_rightRows.map Grid.ofRows
private theorem box27686_16_gram1297_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1297_run0 0 0 1 7 (-56861732013596) true = box27686_16_gram1297_right := by decide +kernel

private def box27686_16_gram1298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1297_left.bind (run row27686Orientation.signs 21 0x81939843847187a181939840849398a084a0a94080734031327084a787a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_16_gram1298_run0 : Option (Grid 12) := box27686_16_gram1298_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1298_run0_eq : (box27686_16_gram1297_left.bind (run row27686Orientation.signs 21 0x81939843847187a181939840849398a084a0a94080734031327084a787a3a0739143a471a37143717031)) = box27686_16_gram1298_run0 := by decide +kernel

private theorem box27686_16_gram1298_run : box27686_16_gram1297_left.bind (run row27686Orientation.signs 21 0x81939843847187a181939840849398a084a0a94080734031327084a787a3a0739143a471a37143717031) = box27686_16_gram1298_run0 :=
  box27686_16_gram1298_run0_eq

private def box27686_16_gram1298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1298_run0 0 0 1 10 (126123127244601) false).map Grid.toRows)
private def box27686_16_gram1298_left : Option (Grid 12) := box27686_16_gram1298_leftRows.map Grid.ofRows
private theorem box27686_16_gram1298_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1298_run0 0 0 1 10 (126123127244601) false = box27686_16_gram1298_left := by decide +kernel

private def box27686_16_gram1298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1298_run0 0 0 1 10 (126123127244601) true).map Grid.toRows)
private def box27686_16_gram1298_right : Option (Grid 12) := box27686_16_gram1298_rightRows.map Grid.ofRows
private theorem box27686_16_gram1298_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1298_run0 0 0 1 10 (126123127244601) true = box27686_16_gram1298_right := by decide +kernel

private def box27686_16_gram1299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1298_left.bind (run row27686Orientation.signs 32 0xb795b562b781b28195718741973184902180b19882a7b297b785b1849174b793b7839783b1838273807387a185a184a185718741903192a084909840b398819352739173973190319174a9839783a2738073984387a175a184a1a471a371a051))).map Grid.toRows)
private def box27686_16_gram1299_run0 : Option (Grid 12) := box27686_16_gram1299_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1299_run0_eq : (box27686_16_gram1298_left.bind (run row27686Orientation.signs 32 0xb795b562b781b28195718741973184902180b19882a7b297b785b1849174b793b7839783b1838273807387a185a184a185718741903192a084909840b398819352739173973190319174a9839783a2738073984387a175a184a1a471a371a051)) = box27686_16_gram1299_run0 := by decide +kernel

private def box27686_16_gram1299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1299_run0.bind (run row27686Orientation.signs 16 0xb795b562b781b28195718741973184902180b19882a7b297b785b1849174b793))).map Grid.toRows)
private def box27686_16_gram1299_run32 : Option (Grid 12) := box27686_16_gram1299_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1299_run32_eq : (box27686_16_gram1299_run0.bind (run row27686Orientation.signs 16 0xb795b562b781b28195718741973184902180b19882a7b297b785b1849174b793)) = box27686_16_gram1299_run32 := by decide +kernel

private theorem box27686_16_gram1299_run : box27686_16_gram1298_left.bind (run row27686Orientation.signs 48 0xb795b562b781b28195718741973184902180b19882a7b297b785b1849174b793b7839783b1838273807387a185a184a185718741903192a084909840b398819352739173973190319174a9839783a2738073984387a175a184a1a471a371a051) = box27686_16_gram1299_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0xb795b562b781b28195718741973184902180b19882a7b297b785b1849174b793b7839783b1838273807387a185a184a185718741903192a084909840b398819352739173973190319174a9839783a2738073984387a175a184a1a471a371a051 box27686_16_gram1299_run0_eq (box27686_16_gram1299_run32_eq)

def box27686_16_gram1299 : Tree 12 := .close 48 0xb795b562b781b28195718741973184902180b19882a7b297b785b1849174b793b7839783b1838273807387a185a184a185718741903192a084909840b398819352739173973190319174a9839783a2738073984387a175a184a1a471a371a051
private theorem box27686_16_gram1299_checked : box27686_16_gram1299.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1298_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1299_run (by decide +kernel)

private def box27686_16_gram1300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1298_right.bind (run row27686Orientation.signs 9 0x76536372537143a787a175a1a471a371a051))).map Grid.toRows)
private def box27686_16_gram1300_run0 : Option (Grid 12) := box27686_16_gram1300_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1300_run0_eq : (box27686_16_gram1298_right.bind (run row27686Orientation.signs 9 0x76536372537143a787a175a1a471a371a051)) = box27686_16_gram1300_run0 := by decide +kernel

private theorem box27686_16_gram1300_run : box27686_16_gram1298_right.bind (run row27686Orientation.signs 9 0x76536372537143a787a175a1a471a371a051) = box27686_16_gram1300_run0 :=
  box27686_16_gram1300_run0_eq

private def box27686_16_gram1300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1300_run0 0 0 3 7 (81584725255150) false).map Grid.toRows)
private def box27686_16_gram1300_left : Option (Grid 12) := box27686_16_gram1300_leftRows.map Grid.ofRows
private theorem box27686_16_gram1300_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1300_run0 0 0 3 7 (81584725255150) false = box27686_16_gram1300_left := by decide +kernel

private def box27686_16_gram1300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1300_run0 0 0 3 7 (81584725255150) true).map Grid.toRows)
private def box27686_16_gram1300_right : Option (Grid 12) := box27686_16_gram1300_rightRows.map Grid.ofRows
private theorem box27686_16_gram1300_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1300_run0 0 0 3 7 (81584725255150) true = box27686_16_gram1300_right := by decide +kernel

private def box27686_16_gram1301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1300_left.bind (run row27686Orientation.signs 32 0x98b696759671957186217621984082a761a59174978382738073a6537692635287a1874184a092a09740849381939783a27352732173807391439043637287a1a051503140313270984043a78193a983765391436372a3715371437170313270))).map Grid.toRows)
private def box27686_16_gram1301_run0 : Option (Grid 12) := box27686_16_gram1301_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1301_run0_eq : (box27686_16_gram1300_left.bind (run row27686Orientation.signs 32 0x98b696759671957186217621984082a761a59174978382738073a6537692635287a1874184a092a09740849381939783a27352732173807391439043637287a1a051503140313270984043a78193a983765391436372a3715371437170313270)) = box27686_16_gram1301_run0 := by decide +kernel

private def box27686_16_gram1301_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1301_run0.bind (run row27686Orientation.signs 16 0x98b696759671957186217621984082a761a59174978382738073a65376926352))).map Grid.toRows)
private def box27686_16_gram1301_run32 : Option (Grid 12) := box27686_16_gram1301_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1301_run32_eq : (box27686_16_gram1301_run0.bind (run row27686Orientation.signs 16 0x98b696759671957186217621984082a761a59174978382738073a65376926352)) = box27686_16_gram1301_run32 := by decide +kernel

private theorem box27686_16_gram1301_run : box27686_16_gram1300_left.bind (run row27686Orientation.signs 48 0x98b696759671957186217621984082a761a59174978382738073a6537692635287a1874184a092a09740849381939783a27352732173807391439043637287a1a051503140313270984043a78193a983765391436372a3715371437170313270) = box27686_16_gram1301_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x98b696759671957186217621984082a761a59174978382738073a6537692635287a1874184a092a09740849381939783a27352732173807391439043637287a1a051503140313270984043a78193a983765391436372a3715371437170313270 box27686_16_gram1301_run0_eq (box27686_16_gram1301_run32_eq)

def box27686_16_gram1301 : Tree 12 := .close 48 0x98b696759671957186217621984082a761a59174978382738073a6537692635287a1874184a092a09740849381939783a27352732173807391439043637287a1a051503140313270984043a78193a983765391436372a3715371437170313270
private theorem box27686_16_gram1301_checked : box27686_16_gram1301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1300_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1301_run (by decide +kernel)

private def box27686_16_gram1302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1300_right.bind (run row27686Orientation.signs 32 0x52b6b281b571b19882a7b1849174b7939783b1838273b79287a1874192a0a98098409740b398849381939783a27352732173807398439143904387a1403184a0327043a732a78193a07380739143a37143717031))).map Grid.toRows)
private def box27686_16_gram1302_run0 : Option (Grid 12) := box27686_16_gram1302_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1302_run0_eq : (box27686_16_gram1300_right.bind (run row27686Orientation.signs 32 0x52b6b281b571b19882a7b1849174b7939783b1838273b79287a1874192a0a98098409740b398849381939783a27352732173807398439143904387a1403184a0327043a732a78193a07380739143a37143717031)) = box27686_16_gram1302_run0 := by decide +kernel

private def box27686_16_gram1302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1302_run0.bind (run row27686Orientation.signs 10 0x52b6b281b571b19882a7b1849174b7939783b183))).map Grid.toRows)
private def box27686_16_gram1302_run32 : Option (Grid 12) := box27686_16_gram1302_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1302_run32_eq : (box27686_16_gram1302_run0.bind (run row27686Orientation.signs 10 0x52b6b281b571b19882a7b1849174b7939783b183)) = box27686_16_gram1302_run32 := by decide +kernel

private theorem box27686_16_gram1302_run : box27686_16_gram1300_right.bind (run row27686Orientation.signs 42 0x52b6b281b571b19882a7b1849174b7939783b1838273b79287a1874192a0a98098409740b398849381939783a27352732173807398439143904387a1403184a0327043a732a78193a07380739143a37143717031) = box27686_16_gram1302_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x52b6b281b571b19882a7b1849174b7939783b1838273b79287a1874192a0a98098409740b398849381939783a27352732173807398439143904387a1403184a0327043a732a78193a07380739143a37143717031 box27686_16_gram1302_run0_eq (box27686_16_gram1302_run32_eq)

def box27686_16_gram1302 : Tree 12 := .close 42 0x52b6b281b571b19882a7b1849174b7939783b1838273b79287a1874192a0a98098409740b398849381939783a27352732173807398439143904387a1403184a0327043a732a78193a07380739143a37143717031
private theorem box27686_16_gram1302_checked : box27686_16_gram1302.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1300_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1302_run (by decide +kernel)

def box27686_16_gram1300 : Tree 12 := .split 9 0x76536372537143a787a175a1a471a371a051 3 7 (81584725255150) box27686_16_gram1301 box27686_16_gram1302
private theorem box27686_16_gram1300_checked : box27686_16_gram1300.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1298_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1300_run box27686_16_gram1300_left_eq box27686_16_gram1300_right_eq box27686_16_gram1301_checked box27686_16_gram1302_checked

def box27686_16_gram1298 : Tree 12 := .split 21 0x81939843847187a181939840849398a084a0a94080734031327084a787a3a0739143a471a37143717031 1 10 (126123127244601) box27686_16_gram1299 box27686_16_gram1300
private theorem box27686_16_gram1298_checked : box27686_16_gram1298.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1297_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1298_run box27686_16_gram1298_left_eq box27686_16_gram1298_right_eq box27686_16_gram1299_checked box27686_16_gram1300_checked

private def box27686_16_gram1303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1297_right.bind (run row27686Orientation.signs 26 0x807387a181939840807387a18193984084a0849098408073914384714031327084a743a787a3a073a07287a1a471a37143717031))).map Grid.toRows)
private def box27686_16_gram1303_run0 : Option (Grid 12) := box27686_16_gram1303_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1303_run0_eq : (box27686_16_gram1297_right.bind (run row27686Orientation.signs 26 0x807387a181939840807387a18193984084a0849098408073914384714031327084a743a787a3a073a07287a1a471a37143717031)) = box27686_16_gram1303_run0 := by decide +kernel

private theorem box27686_16_gram1303_run : box27686_16_gram1297_right.bind (run row27686Orientation.signs 26 0x807387a181939840807387a18193984084a0849098408073914384714031327084a743a787a3a073a07287a1a471a37143717031) = box27686_16_gram1303_run0 :=
  box27686_16_gram1303_run0_eq

private def box27686_16_gram1303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1303_run0 0 0 1 10 (126123127244601) false).map Grid.toRows)
private def box27686_16_gram1303_left : Option (Grid 12) := box27686_16_gram1303_leftRows.map Grid.ofRows
private theorem box27686_16_gram1303_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1303_run0 0 0 1 10 (126123127244601) false = box27686_16_gram1303_left := by decide +kernel

private def box27686_16_gram1303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1303_run0 0 0 1 10 (126123127244601) true).map Grid.toRows)
private def box27686_16_gram1303_right : Option (Grid 12) := box27686_16_gram1303_rightRows.map Grid.ofRows
private theorem box27686_16_gram1303_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1303_run0 0 0 1 10 (126123127244601) true = box27686_16_gram1303_right := by decide +kernel

private def box27686_16_gram1304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1303_left.bind (run row27686Orientation.signs 8 0x9840849343a7807387a175a1a47184a0))).map Grid.toRows)
private def box27686_16_gram1304_run0 : Option (Grid 12) := box27686_16_gram1304_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1304_run0_eq : (box27686_16_gram1303_left.bind (run row27686Orientation.signs 8 0x9840849343a7807387a175a1a47184a0)) = box27686_16_gram1304_run0 := by decide +kernel

private theorem box27686_16_gram1304_run : box27686_16_gram1303_left.bind (run row27686Orientation.signs 8 0x9840849343a7807387a175a1a47184a0) = box27686_16_gram1304_run0 :=
  box27686_16_gram1304_run0_eq

private def box27686_16_gram1304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1304_run0 0 0 3 7 (81584725255150) false).map Grid.toRows)
private def box27686_16_gram1304_left : Option (Grid 12) := box27686_16_gram1304_leftRows.map Grid.ofRows
private theorem box27686_16_gram1304_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1304_run0 0 0 3 7 (81584725255150) false = box27686_16_gram1304_left := by decide +kernel

private def box27686_16_gram1304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1304_run0 0 0 3 7 (81584725255150) true).map Grid.toRows)
private def box27686_16_gram1304_right : Option (Grid 12) := box27686_16_gram1304_rightRows.map Grid.ofRows
private theorem box27686_16_gram1304_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1304_run0 0 0 3 7 (81584725255150) true = box27686_16_gram1304_right := by decide +kernel

private def box27686_16_gram1305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1304_left.bind (run row27686Orientation.signs 32 0x409898b6967586759783807387a185a1967195718571847187419731903186217621984061a591748193978382739173a6537692635287a184a092a0a94098409174849381939783a27352732173807391439043637287a19731403184a03270984043a78193a07380737653914390436372a072a371537143717031))).map Grid.toRows)
private def box27686_16_gram1305_run0 : Option (Grid 12) := box27686_16_gram1305_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1305_run0_eq : (box27686_16_gram1304_left.bind (run row27686Orientation.signs 32 0x409898b6967586759783807387a185a1967195718571847187419731903186217621984061a591748193978382739173a6537692635287a184a092a0a94098409174849381939783a27352732173807391439043637287a19731403184a03270984043a78193a07380737653914390436372a072a371537143717031)) = box27686_16_gram1305_run0 := by decide +kernel

private def box27686_16_gram1305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1305_run0.bind (run row27686Orientation.signs 30 0x409898b6967586759783807387a185a1967195718571847187419731903186217621984061a591748193978382739173a6537692635287a184a092a0))).map Grid.toRows)
private def box27686_16_gram1305_run32 : Option (Grid 12) := box27686_16_gram1305_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1305_run32_eq : (box27686_16_gram1305_run0.bind (run row27686Orientation.signs 30 0x409898b6967586759783807387a185a1967195718571847187419731903186217621984061a591748193978382739173a6537692635287a184a092a0)) = box27686_16_gram1305_run32 := by decide +kernel

private theorem box27686_16_gram1305_run : box27686_16_gram1304_left.bind (run row27686Orientation.signs 62 0x409898b6967586759783807387a185a1967195718571847187419731903186217621984061a591748193978382739173a6537692635287a184a092a0a94098409174849381939783a27352732173807391439043637287a19731403184a03270984043a78193a07380737653914390436372a072a371537143717031) = box27686_16_gram1305_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x409898b6967586759783807387a185a1967195718571847187419731903186217621984061a591748193978382739173a6537692635287a184a092a0a94098409174849381939783a27352732173807391439043637287a19731403184a03270984043a78193a07380737653914390436372a072a371537143717031 box27686_16_gram1305_run0_eq (box27686_16_gram1305_run32_eq)

def box27686_16_gram1305 : Tree 12 := .close 62 0x409898b6967586759783807387a185a1967195718571847187419731903186217621984061a591748193978382739173a6537692635287a184a092a0a94098409174849381939783a27352732173807391439043637287a19731403184a03270984043a78193a07380737653914390436372a072a371537143717031
private theorem box27686_16_gram1305_checked : box27686_16_gram1305.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1304_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1305_run (by decide +kernel)

private def box27686_16_gram1306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1304_right.bind (run row27686Orientation.signs 32 0x409898b69675867597838573807387a185a196719571973186217621984061a5819382739173a65376926352847192a091749783637287a1819352732173807391439043769292a03270a94043a7a98397838573a273a073a371537197317031))).map Grid.toRows)
private def box27686_16_gram1306_run0 : Option (Grid 12) := box27686_16_gram1306_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1306_run0_eq : (box27686_16_gram1304_right.bind (run row27686Orientation.signs 32 0x409898b69675867597838573807387a185a196719571973186217621984061a5819382739173a65376926352847192a091749783637287a1819352732173807391439043769292a03270a94043a7a98397838573a273a073a371537197317031)) = box27686_16_gram1306_run0 := by decide +kernel

private def box27686_16_gram1306_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1306_run0.bind (run row27686Orientation.signs 16 0x409898b69675867597838573807387a185a196719571973186217621984061a5))).map Grid.toRows)
private def box27686_16_gram1306_run32 : Option (Grid 12) := box27686_16_gram1306_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1306_run32_eq : (box27686_16_gram1306_run0.bind (run row27686Orientation.signs 16 0x409898b69675867597838573807387a185a196719571973186217621984061a5)) = box27686_16_gram1306_run32 := by decide +kernel

private theorem box27686_16_gram1306_run : box27686_16_gram1304_right.bind (run row27686Orientation.signs 48 0x409898b69675867597838573807387a185a196719571973186217621984061a5819382739173a65376926352847192a091749783637287a1819352732173807391439043769292a03270a94043a7a98397838573a273a073a371537197317031) = box27686_16_gram1306_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x409898b69675867597838573807387a185a196719571973186217621984061a5819382739173a65376926352847192a091749783637287a1819352732173807391439043769292a03270a94043a7a98397838573a273a073a371537197317031 box27686_16_gram1306_run0_eq (box27686_16_gram1306_run32_eq)

def box27686_16_gram1306 : Tree 12 := .close 48 0x409898b69675867597838573807387a185a196719571973186217621984061a5819382739173a65376926352847192a091749783637287a1819352732173807391439043769292a03270a94043a7a98397838573a273a073a371537197317031
private theorem box27686_16_gram1306_checked : box27686_16_gram1306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1304_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1306_run (by decide +kernel)

def box27686_16_gram1304 : Tree 12 := .split 8 0x9840849343a7807387a175a1a47184a0 3 7 (81584725255150) box27686_16_gram1305 box27686_16_gram1306
private theorem box27686_16_gram1304_checked : box27686_16_gram1304.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1303_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1304_run box27686_16_gram1304_left_eq box27686_16_gram1304_right_eq box27686_16_gram1305_checked box27686_16_gram1306_checked

private def box27686_16_gram1307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1303_right.bind (run row27686Orientation.signs 15 0xa0515031984076a284715371403184a043a7a273a07387a175a1a471a371))).map Grid.toRows)
private def box27686_16_gram1307_run0 : Option (Grid 12) := box27686_16_gram1307_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1307_run0_eq : (box27686_16_gram1303_right.bind (run row27686Orientation.signs 15 0xa0515031984076a284715371403184a043a7a273a07387a175a1a471a371)) = box27686_16_gram1307_run0 := by decide +kernel

private theorem box27686_16_gram1307_run : box27686_16_gram1303_right.bind (run row27686Orientation.signs 15 0xa0515031984076a284715371403184a043a7a273a07387a175a1a471a371) = box27686_16_gram1307_run0 :=
  box27686_16_gram1307_run0_eq

private def box27686_16_gram1307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1307_run0 0 0 3 7 (81584725255150) false).map Grid.toRows)
private def box27686_16_gram1307_left : Option (Grid 12) := box27686_16_gram1307_leftRows.map Grid.ofRows
private theorem box27686_16_gram1307_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1307_run0 0 0 3 7 (81584725255150) false = box27686_16_gram1307_left := by decide +kernel

private def box27686_16_gram1307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1307_run0 0 0 3 7 (81584725255150) true).map Grid.toRows)
private def box27686_16_gram1307_right : Option (Grid 12) := box27686_16_gram1307_rightRows.map Grid.ofRows
private theorem box27686_16_gram1307_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1307_run0 0 0 3 7 (81584725255150) true = box27686_16_gram1307_right := by decide +kernel

private def box27686_16_gram1308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1307_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375978387a196719571973186217621984082a721a761a584938193a273827321738073a65398439143904376929672635287a19731403184a092a03270a94043a7819352738073914390436372a072a3715371437170313270))).map Grid.toRows)
private def box27686_16_gram1308_run0 : Option (Grid 12) := box27686_16_gram1308_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1308_run0_eq : (box27686_16_gram1307_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375978387a196719571973186217621984082a721a761a584938193a273827321738073a65398439143904376929672635287a19731403184a092a03270a94043a7819352738073914390436372a072a3715371437170313270)) = box27686_16_gram1308_run0 := by decide +kernel

private def box27686_16_gram1308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1308_run0.bind (run row27686Orientation.signs 18 0x63b996b8b39898b696756375978387a196719571973186217621984082a721a761a58493))).map Grid.toRows)
private def box27686_16_gram1308_run32 : Option (Grid 12) := box27686_16_gram1308_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1308_run32_eq : (box27686_16_gram1308_run0.bind (run row27686Orientation.signs 18 0x63b996b8b39898b696756375978387a196719571973186217621984082a721a761a58493)) = box27686_16_gram1308_run32 := by decide +kernel

private theorem box27686_16_gram1308_run : box27686_16_gram1307_left.bind (run row27686Orientation.signs 50 0x63b996b8b39898b696756375978387a196719571973186217621984082a721a761a584938193a273827321738073a65398439143904376929672635287a19731403184a092a03270a94043a7819352738073914390436372a072a3715371437170313270) = box27686_16_gram1308_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x63b996b8b39898b696756375978387a196719571973186217621984082a721a761a584938193a273827321738073a65398439143904376929672635287a19731403184a092a03270a94043a7819352738073914390436372a072a3715371437170313270 box27686_16_gram1308_run0_eq (box27686_16_gram1308_run32_eq)

def box27686_16_gram1308 : Tree 12 := .close 50 0x63b996b8b39898b696756375978387a196719571973186217621984082a721a761a584938193a273827321738073a65398439143904376929672635287a19731403184a092a03270a94043a7819352738073914390436372a072a3715371437170313270
private theorem box27686_16_gram1308_checked : box27686_16_gram1308.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1307_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1308_run (by decide +kernel)

private def box27686_16_gram1309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1307_right.bind (run row27686Orientation.signs 32 0x96b898b6967586217621984061a5978382738073a6537692635287a19571973184a092a0213021a784938193a273527380739143904387a1a051503140313270a94043a732a7819391436372a072a37153717031))).map Grid.toRows)
private def box27686_16_gram1309_run0 : Option (Grid 12) := box27686_16_gram1309_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1309_run0_eq : (box27686_16_gram1307_right.bind (run row27686Orientation.signs 32 0x96b898b6967586217621984061a5978382738073a6537692635287a19571973184a092a0213021a784938193a273527380739143904387a1a051503140313270a94043a732a7819391436372a072a37153717031)) = box27686_16_gram1309_run0 := by decide +kernel

private def box27686_16_gram1309_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1309_run0.bind (run row27686Orientation.signs 10 0x96b898b6967586217621984061a5978382738073))).map Grid.toRows)
private def box27686_16_gram1309_run32 : Option (Grid 12) := box27686_16_gram1309_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1309_run32_eq : (box27686_16_gram1309_run0.bind (run row27686Orientation.signs 10 0x96b898b6967586217621984061a5978382738073)) = box27686_16_gram1309_run32 := by decide +kernel

private theorem box27686_16_gram1309_run : box27686_16_gram1307_right.bind (run row27686Orientation.signs 42 0x96b898b6967586217621984061a5978382738073a6537692635287a19571973184a092a0213021a784938193a273527380739143904387a1a051503140313270a94043a732a7819391436372a072a37153717031) = box27686_16_gram1309_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x96b898b6967586217621984061a5978382738073a6537692635287a19571973184a092a0213021a784938193a273527380739143904387a1a051503140313270a94043a732a7819391436372a072a37153717031 box27686_16_gram1309_run0_eq (box27686_16_gram1309_run32_eq)

def box27686_16_gram1309 : Tree 12 := .close 42 0x96b898b6967586217621984061a5978382738073a6537692635287a19571973184a092a0213021a784938193a273527380739143904387a1a051503140313270a94043a732a7819391436372a072a37153717031
private theorem box27686_16_gram1309_checked : box27686_16_gram1309.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1307_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1309_run (by decide +kernel)

def box27686_16_gram1307 : Tree 12 := .split 15 0xa0515031984076a284715371403184a043a7a273a07387a175a1a471a371 3 7 (81584725255150) box27686_16_gram1308 box27686_16_gram1309
private theorem box27686_16_gram1307_checked : box27686_16_gram1307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1303_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1307_run box27686_16_gram1307_left_eq box27686_16_gram1307_right_eq box27686_16_gram1308_checked box27686_16_gram1309_checked

def box27686_16_gram1303 : Tree 12 := .split 26 0x807387a181939840807387a18193984084a0849098408073914384714031327084a743a787a3a073a07287a1a471a37143717031 1 10 (126123127244601) box27686_16_gram1304 box27686_16_gram1307
private theorem box27686_16_gram1303_checked : box27686_16_gram1303.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1297_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1303_run box27686_16_gram1303_left_eq box27686_16_gram1303_right_eq box27686_16_gram1304_checked box27686_16_gram1307_checked

def box27686_16_gram1297 : Tree 12 := .split 6 0xa051923043a75073a3717031 1 7 (-56861732013596) box27686_16_gram1298 box27686_16_gram1303
theorem box27686_16_gram1297_checked : box27686_16_gram1297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1285_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1297_run box27686_16_gram1297_left_eq box27686_16_gram1297_right_eq box27686_16_gram1298_checked box27686_16_gram1303_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
