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
private def box27686_25_gram2072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2050_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_25_gram2072_run0 : Option (Grid 12) := box27686_25_gram2072_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2072_run0_eq : (box27686_25_gram2050_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_25_gram2072_run0 := by decide +kernel

private theorem box27686_25_gram2072_run : box27686_25_gram2050_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_25_gram2072_run0 :=
  box27686_25_gram2072_run0_eq

private def box27686_25_gram2072_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2072_run0 0 0 3 7 (78717578518465) false).map Grid.toRows)
private def box27686_25_gram2072_left : Option (Grid 12) := box27686_25_gram2072_leftRows.map Grid.ofRows
private theorem box27686_25_gram2072_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2072_run0 0 0 3 7 (78717578518465) false = box27686_25_gram2072_left := by decide +kernel

private def box27686_25_gram2072_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2072_run0 0 0 3 7 (78717578518465) true).map Grid.toRows)
private def box27686_25_gram2072_right : Option (Grid 12) := box27686_25_gram2072_rightRows.map Grid.ofRows
private theorem box27686_25_gram2072_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2072_run0 0 0 3 7 (78717578518465) true = box27686_25_gram2072_right := by decide +kernel

private theorem box27686_25_gram2073_run : box27686_25_gram2072_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram2072_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram2072_left

private def box27686_25_gram2073_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2072_left 0 0 1 7 (-83839848594067) false).map Grid.toRows)
private def box27686_25_gram2073_left : Option (Grid 12) := box27686_25_gram2073_leftRows.map Grid.ofRows
private theorem box27686_25_gram2073_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2072_left 0 0 1 7 (-83839848594067) false = box27686_25_gram2073_left := by decide +kernel

private def box27686_25_gram2073_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2072_left 0 0 1 7 (-83839848594067) true).map Grid.toRows)
private def box27686_25_gram2073_right : Option (Grid 12) := box27686_25_gram2073_rightRows.map Grid.ofRows
private theorem box27686_25_gram2073_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2072_left 0 0 1 7 (-83839848594067) true = box27686_25_gram2073_right := by decide +kernel

private def box27686_25_gram2074_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2073_left.bind (run row27686Orientation.signs 32 0x409898b696718621762184a082a086b996b861a5967581939873a273a07380739543914375a19671a471a3514351a6218621762182a09740213061a587a381939873a27380734031a6213270213043a761a5a375a17587a3a273a65376539143635275a182a1957154715371a3514351a051705132709840974084a743a7a375a17587a352739143637275a1a47154715371a3514351705140313270a375a17575a154715371a45170515431a17591738073507375a14371327175317031))).map Grid.toRows)
private def box27686_25_gram2074_run0 : Option (Grid 12) := box27686_25_gram2074_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2074_run0_eq : (box27686_25_gram2073_left.bind (run row27686Orientation.signs 32 0x409898b696718621762184a082a086b996b861a5967581939873a273a07380739543914375a19671a471a3514351a6218621762182a09740213061a587a381939873a27380734031a6213270213043a761a5a375a17587a3a273a65376539143635275a182a1957154715371a3514351a051705132709840974084a743a7a375a17587a352739143637275a1a47154715371a3514351705140313270a375a17575a154715371a45170515431a17591738073507375a14371327175317031)) = box27686_25_gram2074_run0 := by decide +kernel

private def box27686_25_gram2074_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2074_run0.bind (run row27686Orientation.signs 32 0x409898b696718621762184a082a086b996b861a5967581939873a273a07380739543914375a19671a471a3514351a6218621762182a09740213061a587a381939873a27380734031a6213270213043a761a5a375a17587a3a273a65376539143635275a182a1957154715371a3514351a051705132709840974084a743a7))).map Grid.toRows)
private def box27686_25_gram2074_run32 : Option (Grid 12) := box27686_25_gram2074_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2074_run32_eq : (box27686_25_gram2074_run0.bind (run row27686Orientation.signs 32 0x409898b696718621762184a082a086b996b861a5967581939873a273a07380739543914375a19671a471a3514351a6218621762182a09740213061a587a381939873a27380734031a6213270213043a761a5a375a17587a3a273a65376539143635275a182a1957154715371a3514351a051705132709840974084a743a7)) = box27686_25_gram2074_run32 := by decide +kernel

private def box27686_25_gram2074_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2074_run32.bind (run row27686Orientation.signs 31 0x409898b696718621762184a082a086b996b861a5967581939873a273a07380739543914375a19671a471a3514351a6218621762182a09740213061a587a3))).map Grid.toRows)
private def box27686_25_gram2074_run64 : Option (Grid 12) := box27686_25_gram2074_run64Rows.map Grid.ofRows
private theorem box27686_25_gram2074_run64_eq : (box27686_25_gram2074_run32.bind (run row27686Orientation.signs 31 0x409898b696718621762184a082a086b996b861a5967581939873a273a07380739543914375a19671a471a3514351a6218621762182a09740213061a587a3)) = box27686_25_gram2074_run64 := by decide +kernel

private theorem box27686_25_gram2074_run : box27686_25_gram2073_left.bind (run row27686Orientation.signs 95 0x409898b696718621762184a082a086b996b861a5967581939873a273a07380739543914375a19671a471a3514351a6218621762182a09740213061a587a381939873a27380734031a6213270213043a761a5a375a17587a3a273a65376539143635275a182a1957154715371a3514351a051705132709840974084a743a7a375a17587a352739143637275a1a47154715371a3514351705140313270a375a17575a154715371a45170515431a17591738073507375a14371327175317031) = box27686_25_gram2074_run64 :=
  run_from_eq row27686Orientation.signs 32 63 0x409898b696718621762184a082a086b996b861a5967581939873a273a07380739543914375a19671a471a3514351a6218621762182a09740213061a587a381939873a27380734031a6213270213043a761a5a375a17587a3a273a65376539143635275a182a1957154715371a3514351a051705132709840974084a743a7a375a17587a352739143637275a1a47154715371a3514351705140313270a375a17575a154715371a45170515431a17591738073507375a14371327175317031 box27686_25_gram2074_run0_eq (run_from_eq row27686Orientation.signs 32 31 0x409898b696718621762184a082a086b996b861a5967581939873a273a07380739543914375a19671a471a3514351a6218621762182a09740213061a587a381939873a27380734031a6213270213043a761a5a375a17587a3a273a65376539143635275a182a1957154715371a3514351a051705132709840974084a743a7 box27686_25_gram2074_run32_eq (box27686_25_gram2074_run64_eq))

def box27686_25_gram2074 : Tree 12 := .close 95 0x409898b696718621762184a082a086b996b861a5967581939873a273a07380739543914375a19671a471a3514351a6218621762182a09740213061a587a381939873a27380734031a6213270213043a761a5a375a17587a3a273a65376539143635275a182a1957154715371a3514351a051705132709840974084a743a7a375a17587a352739143637275a1a47154715371a3514351705140313270a375a17575a154715371a45170515431a17591738073507375a14371327175317031
private theorem box27686_25_gram2074_checked : box27686_25_gram2074.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2073_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2074_run (by decide +kernel)

private def box27686_25_gram2075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2073_right.bind (run row27686Orientation.signs 4 0x507375a153717031))).map Grid.toRows)
private def box27686_25_gram2075_run0 : Option (Grid 12) := box27686_25_gram2075_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2075_run0_eq : (box27686_25_gram2073_right.bind (run row27686Orientation.signs 4 0x507375a153717031)) = box27686_25_gram2075_run0 := by decide +kernel

private theorem box27686_25_gram2075_run : box27686_25_gram2073_right.bind (run row27686Orientation.signs 4 0x507375a153717031) = box27686_25_gram2075_run0 :=
  box27686_25_gram2075_run0_eq

private def box27686_25_gram2075_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2075_run0 0 0 1 10 (151885685685651) false).map Grid.toRows)
private def box27686_25_gram2075_left : Option (Grid 12) := box27686_25_gram2075_leftRows.map Grid.ofRows
private theorem box27686_25_gram2075_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2075_run0 0 0 1 10 (151885685685651) false = box27686_25_gram2075_left := by decide +kernel

private def box27686_25_gram2075_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2075_run0 0 0 1 10 (151885685685651) true).map Grid.toRows)
private def box27686_25_gram2075_right : Option (Grid 12) := box27686_25_gram2075_rightRows.map Grid.ofRows
private theorem box27686_25_gram2075_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2075_run0 0 0 1 10 (151885685685651) true = box27686_25_gram2075_right := by decide +kernel

private def box27686_25_gram2076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2075_left.bind (run row27686Orientation.signs 3 0x705175a1a471))).map Grid.toRows)
private def box27686_25_gram2076_run0 : Option (Grid 12) := box27686_25_gram2076_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2076_run0_eq : (box27686_25_gram2075_left.bind (run row27686Orientation.signs 3 0x705175a1a471)) = box27686_25_gram2076_run0 := by decide +kernel

private theorem box27686_25_gram2076_run : box27686_25_gram2075_left.bind (run row27686Orientation.signs 3 0x705175a1a471) = box27686_25_gram2076_run0 :=
  box27686_25_gram2076_run0_eq

private def box27686_25_gram2076_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2076_run0 0 0 3 7 (72814261636184) false).map Grid.toRows)
private def box27686_25_gram2076_left : Option (Grid 12) := box27686_25_gram2076_leftRows.map Grid.ofRows
private theorem box27686_25_gram2076_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2076_run0 0 0 3 7 (72814261636184) false = box27686_25_gram2076_left := by decide +kernel

private def box27686_25_gram2076_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2076_run0 0 0 3 7 (72814261636184) true).map Grid.toRows)
private def box27686_25_gram2076_right : Option (Grid 12) := box27686_25_gram2076_rightRows.map Grid.ofRows
private theorem box27686_25_gram2076_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2076_run0 0 0 3 7 (72814261636184) true = box27686_25_gram2076_right := by decide +kernel

private def box27686_25_gram2077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2076_left.bind (run row27686Orientation.signs 32 0x8162869186b996b898b661a596718261a621862186b996b898b661a59671a6218621762186b961a59671a621762161a5a62161a581939873a621984084a761a58793a6536352984097408493a273827352732173807391439043637240313270984084a743a787a3807376536372a371537170313270))).map Grid.toRows)
private def box27686_25_gram2077_run0 : Option (Grid 12) := box27686_25_gram2077_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2077_run0_eq : (box27686_25_gram2076_left.bind (run row27686Orientation.signs 32 0x8162869186b996b898b661a596718261a621862186b996b898b661a59671a6218621762186b961a59671a621762161a5a62161a581939873a621984084a761a58793a6536352984097408493a273827352732173807391439043637240313270984084a743a787a3807376536372a371537170313270)) = box27686_25_gram2077_run0 := by decide +kernel

private def box27686_25_gram2077_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2077_run0.bind (run row27686Orientation.signs 27 0x8162869186b996b898b661a596718261a621862186b996b898b661a59671a6218621762186b961a59671a621762161a5a62161a58193))).map Grid.toRows)
private def box27686_25_gram2077_run32 : Option (Grid 12) := box27686_25_gram2077_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2077_run32_eq : (box27686_25_gram2077_run0.bind (run row27686Orientation.signs 27 0x8162869186b996b898b661a596718261a621862186b996b898b661a59671a6218621762186b961a59671a621762161a5a62161a58193)) = box27686_25_gram2077_run32 := by decide +kernel

private theorem box27686_25_gram2077_run : box27686_25_gram2076_left.bind (run row27686Orientation.signs 59 0x8162869186b996b898b661a596718261a621862186b996b898b661a59671a6218621762186b961a59671a621762161a5a62161a581939873a621984084a761a58793a6536352984097408493a273827352732173807391439043637240313270984084a743a787a3807376536372a371537170313270) = box27686_25_gram2077_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x8162869186b996b898b661a596718261a621862186b996b898b661a59671a6218621762186b961a59671a621762161a5a62161a581939873a621984084a761a58793a6536352984097408493a273827352732173807391439043637240313270984084a743a787a3807376536372a371537170313270 box27686_25_gram2077_run0_eq (box27686_25_gram2077_run32_eq)

def box27686_25_gram2077 : Tree 12 := .close 59 0x8162869186b996b898b661a596718261a621862186b996b898b661a59671a6218621762186b961a59671a621762161a5a62161a581939873a621984084a761a58793a6536352984097408493a273827352732173807391439043637240313270984084a743a787a3807376536372a371537170313270
private theorem box27686_25_gram2077_checked : box27686_25_gram2077.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2076_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2077_run (by decide +kernel)

private def box27686_25_gram2078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2076_right.bind (run row27686Orientation.signs 32 0x8162869186b996b898b661a5819396718261a6218621762186b996b898b661a598739671a62186217621974086b961a596758193987395439143904395714031a62176219840974043a761a58493827391439043a45154314031a62184a0984043a761a587a3a27321738073a65376536352a451a351a051543150314031327084a743a787a3527363725471a371537132717051753170313270))).map Grid.toRows)
private def box27686_25_gram2078_run0 : Option (Grid 12) := box27686_25_gram2078_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2078_run0_eq : (box27686_25_gram2076_right.bind (run row27686Orientation.signs 32 0x8162869186b996b898b661a5819396718261a6218621762186b996b898b661a598739671a62186217621974086b961a596758193987395439143904395714031a62176219840974043a761a58493827391439043a45154314031a62184a0984043a761a587a3a27321738073a65376536352a451a351a051543150314031327084a743a787a3527363725471a371537132717051753170313270)) = box27686_25_gram2078_run0 := by decide +kernel

private def box27686_25_gram2078_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2078_run0.bind (run row27686Orientation.signs 32 0x8162869186b996b898b661a5819396718261a6218621762186b996b898b661a598739671a62186217621974086b961a596758193987395439143904395714031a62176219840974043a761a58493827391439043a45154314031))).map Grid.toRows)
private def box27686_25_gram2078_run32 : Option (Grid 12) := box27686_25_gram2078_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2078_run32_eq : (box27686_25_gram2078_run0.bind (run row27686Orientation.signs 32 0x8162869186b996b898b661a5819396718261a6218621762186b996b898b661a598739671a62186217621974086b961a596758193987395439143904395714031a62176219840974043a761a58493827391439043a45154314031)) = box27686_25_gram2078_run32 := by decide +kernel

private def box27686_25_gram2078_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2078_run32.bind (run row27686Orientation.signs 13 0x8162869186b996b898b661a5819396718261a6218621762186b9))).map Grid.toRows)
private def box27686_25_gram2078_run64 : Option (Grid 12) := box27686_25_gram2078_run64Rows.map Grid.ofRows
private theorem box27686_25_gram2078_run64_eq : (box27686_25_gram2078_run32.bind (run row27686Orientation.signs 13 0x8162869186b996b898b661a5819396718261a6218621762186b9)) = box27686_25_gram2078_run64 := by decide +kernel

private theorem box27686_25_gram2078_run : box27686_25_gram2076_right.bind (run row27686Orientation.signs 77 0x8162869186b996b898b661a5819396718261a6218621762186b996b898b661a598739671a62186217621974086b961a596758193987395439143904395714031a62176219840974043a761a58493827391439043a45154314031a62184a0984043a761a587a3a27321738073a65376536352a451a351a051543150314031327084a743a787a3527363725471a371537132717051753170313270) = box27686_25_gram2078_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x8162869186b996b898b661a5819396718261a6218621762186b996b898b661a598739671a62186217621974086b961a596758193987395439143904395714031a62176219840974043a761a58493827391439043a45154314031a62184a0984043a761a587a3a27321738073a65376536352a451a351a051543150314031327084a743a787a3527363725471a371537132717051753170313270 box27686_25_gram2078_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x8162869186b996b898b661a5819396718261a6218621762186b996b898b661a598739671a62186217621974086b961a596758193987395439143904395714031a62176219840974043a761a58493827391439043a45154314031 box27686_25_gram2078_run32_eq (box27686_25_gram2078_run64_eq))

def box27686_25_gram2078 : Tree 12 := .close 77 0x8162869186b996b898b661a5819396718261a6218621762186b996b898b661a598739671a62186217621974086b961a596758193987395439143904395714031a62176219840974043a761a58493827391439043a45154314031a62184a0984043a761a587a3a27321738073a65376536352a451a351a051543150314031327084a743a787a3527363725471a371537132717051753170313270
private theorem box27686_25_gram2078_checked : box27686_25_gram2078.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2076_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2078_run (by decide +kernel)

def box27686_25_gram2076 : Tree 12 := .split 3 0x705175a1a471 3 7 (72814261636184) box27686_25_gram2077 box27686_25_gram2078
private theorem box27686_25_gram2076_checked : box27686_25_gram2076.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2075_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2076_run box27686_25_gram2076_left_eq box27686_25_gram2076_right_eq box27686_25_gram2077_checked box27686_25_gram2078_checked

private def box27686_25_gram2079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2075_right.bind (run row27686Orientation.signs 32 0x61a5a2732173a62132a061a5a2732173a62161a5a62161a5a62132a061a5a273a653635252732173637232a032a7a273765391436372a351a0515031403132705371a4517051543143a7a67575a1a471a371))).map Grid.toRows)
private def box27686_25_gram2079_run0 : Option (Grid 12) := box27686_25_gram2079_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2079_run0_eq : (box27686_25_gram2075_right.bind (run row27686Orientation.signs 32 0x61a5a2732173a62132a061a5a2732173a62161a5a62161a5a62132a061a5a273a653635252732173637232a032a7a273765391436372a351a0515031403132705371a4517051543143a7a67575a1a471a371)) = box27686_25_gram2079_run0 := by decide +kernel

private def box27686_25_gram2079_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2079_run0.bind (run row27686Orientation.signs 9 0x61a5a2732173a62132a061a5a2732173a621))).map Grid.toRows)
private def box27686_25_gram2079_run32 : Option (Grid 12) := box27686_25_gram2079_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2079_run32_eq : (box27686_25_gram2079_run0.bind (run row27686Orientation.signs 9 0x61a5a2732173a62132a061a5a2732173a621)) = box27686_25_gram2079_run32 := by decide +kernel

private theorem box27686_25_gram2079_run : box27686_25_gram2075_right.bind (run row27686Orientation.signs 41 0x61a5a2732173a62132a061a5a2732173a62161a5a62161a5a62132a061a5a273a653635252732173637232a032a7a273765391436372a351a0515031403132705371a4517051543143a7a67575a1a471a371) = box27686_25_gram2079_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x61a5a2732173a62132a061a5a2732173a62161a5a62161a5a62132a061a5a273a653635252732173637232a032a7a273765391436372a351a0515031403132705371a4517051543143a7a67575a1a471a371 box27686_25_gram2079_run0_eq (box27686_25_gram2079_run32_eq)

private def box27686_25_gram2079_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2079_run32 0 0 3 7 (72814261636184) false).map Grid.toRows)
private def box27686_25_gram2079_left : Option (Grid 12) := box27686_25_gram2079_leftRows.map Grid.ofRows
private theorem box27686_25_gram2079_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2079_run32 0 0 3 7 (72814261636184) false = box27686_25_gram2079_left := by decide +kernel

private def box27686_25_gram2079_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2079_run32 0 0 3 7 (72814261636184) true).map Grid.toRows)
private def box27686_25_gram2079_right : Option (Grid 12) := box27686_25_gram2079_rightRows.map Grid.ofRows
private theorem box27686_25_gram2079_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2079_run32 0 0 3 7 (72814261636184) true = box27686_25_gram2079_right := by decide +kernel

private def box27686_25_gram2080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2079_left.bind (run row27686Orientation.signs 32 0x862186b996b898b661a5819398738273914396718261a62186217621974086b943a732a761a587a381939873a27382732173914390439671a451a34154314031a621762132709840974084a743a761a587a3a273217380739143904387a143717031a6213270))).map Grid.toRows)
private def box27686_25_gram2080_run0 : Option (Grid 12) := box27686_25_gram2080_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2080_run0_eq : (box27686_25_gram2079_left.bind (run row27686Orientation.signs 32 0x862186b996b898b661a5819398738273914396718261a62186217621974086b943a732a761a587a381939873a27382732173914390439671a451a34154314031a621762132709840974084a743a761a587a3a273217380739143904387a143717031a6213270)) = box27686_25_gram2080_run0 := by decide +kernel

private def box27686_25_gram2080_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2080_run0.bind (run row27686Orientation.signs 19 0x862186b996b898b661a5819398738273914396718261a62186217621974086b943a732a761a5))).map Grid.toRows)
private def box27686_25_gram2080_run32 : Option (Grid 12) := box27686_25_gram2080_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2080_run32_eq : (box27686_25_gram2080_run0.bind (run row27686Orientation.signs 19 0x862186b996b898b661a5819398738273914396718261a62186217621974086b943a732a761a5)) = box27686_25_gram2080_run32 := by decide +kernel

private theorem box27686_25_gram2080_run : box27686_25_gram2079_left.bind (run row27686Orientation.signs 51 0x862186b996b898b661a5819398738273914396718261a62186217621974086b943a732a761a587a381939873a27382732173914390439671a451a34154314031a621762132709840974084a743a761a587a3a273217380739143904387a143717031a6213270) = box27686_25_gram2080_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x862186b996b898b661a5819398738273914396718261a62186217621974086b943a732a761a587a381939873a27382732173914390439671a451a34154314031a621762132709840974084a743a761a587a3a273217380739143904387a143717031a6213270 box27686_25_gram2080_run0_eq (box27686_25_gram2080_run32_eq)

def box27686_25_gram2080 : Tree 12 := .close 51 0x862186b996b898b661a5819398738273914396718261a62186217621974086b943a732a761a587a381939873a27382732173914390439671a451a34154314031a621762132709840974084a743a761a587a3a273217380739143904387a143717031a6213270
private theorem box27686_25_gram2080_checked : box27686_25_gram2080.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2079_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2080_run (by decide +kernel)

private def box27686_25_gram2081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2079_right.bind (run row27686Orientation.signs 32 0x96b898b698739671862176219740213086b932a761a596758193987382739543914390439571a3514031a6217621327098409740213084a743a732a787a3807354715371705175317031))).map Grid.toRows)
private def box27686_25_gram2081_run0 : Option (Grid 12) := box27686_25_gram2081_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2081_run0_eq : (box27686_25_gram2079_right.bind (run row27686Orientation.signs 32 0x96b898b698739671862176219740213086b932a761a596758193987382739543914390439571a3514031a6217621327098409740213084a743a732a787a3807354715371705175317031)) = box27686_25_gram2081_run0 := by decide +kernel

private def box27686_25_gram2081_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2081_run0.bind (run row27686Orientation.signs 5 0x96b898b6987396718621))).map Grid.toRows)
private def box27686_25_gram2081_run32 : Option (Grid 12) := box27686_25_gram2081_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2081_run32_eq : (box27686_25_gram2081_run0.bind (run row27686Orientation.signs 5 0x96b898b6987396718621)) = box27686_25_gram2081_run32 := by decide +kernel

private theorem box27686_25_gram2081_run : box27686_25_gram2079_right.bind (run row27686Orientation.signs 37 0x96b898b698739671862176219740213086b932a761a596758193987382739543914390439571a3514031a6217621327098409740213084a743a732a787a3807354715371705175317031) = box27686_25_gram2081_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x96b898b698739671862176219740213086b932a761a596758193987382739543914390439571a3514031a6217621327098409740213084a743a732a787a3807354715371705175317031 box27686_25_gram2081_run0_eq (box27686_25_gram2081_run32_eq)

def box27686_25_gram2081 : Tree 12 := .close 37 0x96b898b698739671862176219740213086b932a761a596758193987382739543914390439571a3514031a6217621327098409740213084a743a732a787a3807354715371705175317031
private theorem box27686_25_gram2081_checked : box27686_25_gram2081.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2079_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2081_run (by decide +kernel)

def box27686_25_gram2079 : Tree 12 := .split 41 0x61a5a2732173a62132a061a5a2732173a62161a5a62161a5a62132a061a5a273a653635252732173637232a032a7a273765391436372a351a0515031403132705371a4517051543143a7a67575a1a471a371 3 7 (72814261636184) box27686_25_gram2080 box27686_25_gram2081
private theorem box27686_25_gram2079_checked : box27686_25_gram2079.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2075_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2079_run box27686_25_gram2079_left_eq box27686_25_gram2079_right_eq box27686_25_gram2080_checked box27686_25_gram2081_checked

def box27686_25_gram2075 : Tree 12 := .split 4 0x507375a153717031 1 10 (151885685685651) box27686_25_gram2076 box27686_25_gram2079
private theorem box27686_25_gram2075_checked : box27686_25_gram2075.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2073_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2075_run box27686_25_gram2075_left_eq box27686_25_gram2075_right_eq box27686_25_gram2076_checked box27686_25_gram2079_checked

def box27686_25_gram2073 : Tree 12 := .split 0 0x0 1 7 (-83839848594067) box27686_25_gram2074 box27686_25_gram2075
private theorem box27686_25_gram2073_checked : box27686_25_gram2073.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2072_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2073_run box27686_25_gram2073_left_eq box27686_25_gram2073_right_eq box27686_25_gram2074_checked box27686_25_gram2075_checked

private def box27686_25_gram2082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2072_right.bind (run row27686Orientation.signs 4 0x5073327170517531))).map Grid.toRows)
private def box27686_25_gram2082_run0 : Option (Grid 12) := box27686_25_gram2082_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2082_run0_eq : (box27686_25_gram2072_right.bind (run row27686Orientation.signs 4 0x5073327170517531)) = box27686_25_gram2082_run0 := by decide +kernel

private theorem box27686_25_gram2082_run : box27686_25_gram2072_right.bind (run row27686Orientation.signs 4 0x5073327170517531) = box27686_25_gram2082_run0 :=
  box27686_25_gram2082_run0_eq

private def box27686_25_gram2082_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2082_run0 0 0 1 7 (-83839848594067) false).map Grid.toRows)
private def box27686_25_gram2082_left : Option (Grid 12) := box27686_25_gram2082_leftRows.map Grid.ofRows
private theorem box27686_25_gram2082_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2082_run0 0 0 1 7 (-83839848594067) false = box27686_25_gram2082_left := by decide +kernel

private def box27686_25_gram2082_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2082_run0 0 0 1 7 (-83839848594067) true).map Grid.toRows)
private def box27686_25_gram2082_right : Option (Grid 12) := box27686_25_gram2082_rightRows.map Grid.ofRows
private theorem box27686_25_gram2082_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2082_run0 0 0 1 7 (-83839848594067) true = box27686_25_gram2082_right := by decide +kernel

private def box27686_25_gram2083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2082_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_25_gram2083_run0 : Option (Grid 12) := box27686_25_gram2083_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2083_run0_eq : (box27686_25_gram2082_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_25_gram2083_run0 := by decide +kernel

private theorem box27686_25_gram2083_run : box27686_25_gram2082_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_25_gram2083_run0 :=
  box27686_25_gram2083_run0_eq

def box27686_25_gram2083 : Tree 12 := .close 2 0xa7517531
private theorem box27686_25_gram2083_checked : box27686_25_gram2083.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2082_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2083_run (by decide +kernel)

private def box27686_25_gram2084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2082_right.bind (run row27686Orientation.signs 16 0x637232702130765363725371a451705154315031327075a15371437170517031))).map Grid.toRows)
private def box27686_25_gram2084_run0 : Option (Grid 12) := box27686_25_gram2084_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2084_run0_eq : (box27686_25_gram2082_right.bind (run row27686Orientation.signs 16 0x637232702130765363725371a451705154315031327075a15371437170517031)) = box27686_25_gram2084_run0 := by decide +kernel

private theorem box27686_25_gram2084_run : box27686_25_gram2082_right.bind (run row27686Orientation.signs 16 0x637232702130765363725371a451705154315031327075a15371437170517031) = box27686_25_gram2084_run0 :=
  box27686_25_gram2084_run0_eq

private def box27686_25_gram2084_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2084_run0 0 0 1 10 (151885685685651) false).map Grid.toRows)
private def box27686_25_gram2084_left : Option (Grid 12) := box27686_25_gram2084_leftRows.map Grid.ofRows
private theorem box27686_25_gram2084_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2084_run0 0 0 1 10 (151885685685651) false = box27686_25_gram2084_left := by decide +kernel

private def box27686_25_gram2084_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2084_run0 0 0 1 10 (151885685685651) true).map Grid.toRows)
private def box27686_25_gram2084_right : Option (Grid 12) := box27686_25_gram2084_rightRows.map Grid.ofRows
private theorem box27686_25_gram2084_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2084_run0 0 0 1 10 (151885685685651) true = box27686_25_gram2084_right := by decide +kernel

private def box27686_25_gram2085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2084_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675975498439543957154318621762184a082a098409740213086b943a7967561758193a27380739543914390439571a451a3514351a051543150314031762132709840974084a743a761a587a380a3a073a65376539143635254715371a45170515431403143a7a375527375a182a1a471a351a051))).map Grid.toRows)
private def box27686_25_gram2085_run0 : Option (Grid 12) := box27686_25_gram2085_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2085_run0_eq : (box27686_25_gram2084_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675975498439543957154318621762184a082a098409740213086b943a7967561758193a27380739543914390439571a451a3514351a051543150314031762132709840974084a743a761a587a380a3a073a65376539143635254715371a45170515431403143a7a375527375a182a1a471a351a051)) = box27686_25_gram2085_run0 := by decide +kernel

private def box27686_25_gram2085_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2085_run0.bind (run row27686Orientation.signs 30 0x86b996b898b69675975498439543957154318621762184a082a098409740213086b943a7967561758193a27380739543914390439571a451a3514351))).map Grid.toRows)
private def box27686_25_gram2085_run32 : Option (Grid 12) := box27686_25_gram2085_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2085_run32_eq : (box27686_25_gram2085_run0.bind (run row27686Orientation.signs 30 0x86b996b898b69675975498439543957154318621762184a082a098409740213086b943a7967561758193a27380739543914390439571a451a3514351)) = box27686_25_gram2085_run32 := by decide +kernel

private theorem box27686_25_gram2085_run : box27686_25_gram2084_left.bind (run row27686Orientation.signs 62 0x86b996b898b69675975498439543957154318621762184a082a098409740213086b943a7967561758193a27380739543914390439571a451a3514351a051543150314031762132709840974084a743a761a587a380a3a073a65376539143635254715371a45170515431403143a7a375527375a182a1a471a351a051) = box27686_25_gram2085_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x86b996b898b69675975498439543957154318621762184a082a098409740213086b943a7967561758193a27380739543914390439571a451a3514351a051543150314031762132709840974084a743a761a587a380a3a073a65376539143635254715371a45170515431403143a7a375527375a182a1a471a351a051 box27686_25_gram2085_run0_eq (box27686_25_gram2085_run32_eq)

def box27686_25_gram2085 : Tree 12 := .close 62 0x86b996b898b69675975498439543957154318621762184a082a098409740213086b943a7967561758193a27380739543914390439571a451a3514351a051543150314031762132709840974084a743a761a587a380a3a073a65376539143635254715371a45170515431403143a7a375527375a182a1a471a351a051
private theorem box27686_25_gram2085_checked : box27686_25_gram2085.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2084_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2085_run (by decide +kernel)

private def box27686_25_gram2086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2084_right.bind (run row27686Orientation.signs 3 0x753171a575a1))).map Grid.toRows)
private def box27686_25_gram2086_run0 : Option (Grid 12) := box27686_25_gram2086_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2086_run0_eq : (box27686_25_gram2084_right.bind (run row27686Orientation.signs 3 0x753171a575a1)) = box27686_25_gram2086_run0 := by decide +kernel

private theorem box27686_25_gram2086_run : box27686_25_gram2084_right.bind (run row27686Orientation.signs 3 0x753171a575a1) = box27686_25_gram2086_run0 :=
  box27686_25_gram2086_run0_eq

def box27686_25_gram2086 : Tree 12 := .close 3 0x753171a575a1
private theorem box27686_25_gram2086_checked : box27686_25_gram2086.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2084_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2086_run (by decide +kernel)

def box27686_25_gram2084 : Tree 12 := .split 16 0x637232702130765363725371a451705154315031327075a15371437170517031 1 10 (151885685685651) box27686_25_gram2085 box27686_25_gram2086
private theorem box27686_25_gram2084_checked : box27686_25_gram2084.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2082_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2084_run box27686_25_gram2084_left_eq box27686_25_gram2084_right_eq box27686_25_gram2085_checked box27686_25_gram2086_checked

def box27686_25_gram2082 : Tree 12 := .split 4 0x5073327170517531 1 7 (-83839848594067) box27686_25_gram2083 box27686_25_gram2084
private theorem box27686_25_gram2082_checked : box27686_25_gram2082.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2072_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2082_run box27686_25_gram2082_left_eq box27686_25_gram2082_right_eq box27686_25_gram2083_checked box27686_25_gram2084_checked

def box27686_25_gram2072 : Tree 12 := .split 1 0x75a1 3 7 (78717578518465) box27686_25_gram2073 box27686_25_gram2082
theorem box27686_25_gram2072_checked : box27686_25_gram2072.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2050_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2072_run box27686_25_gram2072_left_eq box27686_25_gram2072_right_eq box27686_25_gram2073_checked box27686_25_gram2082_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
