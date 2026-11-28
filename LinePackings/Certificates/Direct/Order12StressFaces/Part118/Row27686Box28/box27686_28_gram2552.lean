module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_28_gram2552_run : box27686_28_gram2526_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2526_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2526_right

private def box27686_28_gram2552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2526_right 0 0 1 7 (-95430533265393) false).map Grid.toRows)
private def box27686_28_gram2552_left : Option (Grid 12) := box27686_28_gram2552_leftRows.map Grid.ofRows
private theorem box27686_28_gram2552_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2526_right 0 0 1 7 (-95430533265393) false = box27686_28_gram2552_left := by decide +kernel

private def box27686_28_gram2552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2526_right 0 0 1 7 (-95430533265393) true).map Grid.toRows)
private def box27686_28_gram2552_right : Option (Grid 12) := box27686_28_gram2552_rightRows.map Grid.ofRows
private theorem box27686_28_gram2552_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2526_right 0 0 1 7 (-95430533265393) true = box27686_28_gram2552_right := by decide +kernel

private def box27686_28_gram2553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2552_left.bind (run row27686Orientation.signs 3 0xa17575a17531))).map Grid.toRows)
private def box27686_28_gram2553_run0 : Option (Grid 12) := box27686_28_gram2553_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2553_run0_eq : (box27686_28_gram2552_left.bind (run row27686Orientation.signs 3 0xa17575a17531)) = box27686_28_gram2553_run0 := by decide +kernel

private theorem box27686_28_gram2553_run : box27686_28_gram2552_left.bind (run row27686Orientation.signs 3 0xa17575a17531) = box27686_28_gram2553_run0 :=
  box27686_28_gram2553_run0_eq

def box27686_28_gram2553 : Tree 12 := .close 3 0xa17575a17531
private theorem box27686_28_gram2553_checked : box27686_28_gram2553.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2552_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2553_run (by decide +kernel)

private def box27686_28_gram2554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2552_right.bind (run row27686Orientation.signs 2 0x75a19731))).map Grid.toRows)
private def box27686_28_gram2554_run0 : Option (Grid 12) := box27686_28_gram2554_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2554_run0_eq : (box27686_28_gram2552_right.bind (run row27686Orientation.signs 2 0x75a19731)) = box27686_28_gram2554_run0 := by decide +kernel

private theorem box27686_28_gram2554_run : box27686_28_gram2552_right.bind (run row27686Orientation.signs 2 0x75a19731) = box27686_28_gram2554_run0 :=
  box27686_28_gram2554_run0_eq

private def box27686_28_gram2554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2554_run0 0 0 3 7 (79764736570182) false).map Grid.toRows)
private def box27686_28_gram2554_left : Option (Grid 12) := box27686_28_gram2554_leftRows.map Grid.ofRows
private theorem box27686_28_gram2554_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2554_run0 0 0 3 7 (79764736570182) false = box27686_28_gram2554_left := by decide +kernel

private def box27686_28_gram2554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2554_run0 0 0 3 7 (79764736570182) true).map Grid.toRows)
private def box27686_28_gram2554_right : Option (Grid 12) := box27686_28_gram2554_rightRows.map Grid.ofRows
private theorem box27686_28_gram2554_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2554_run0 0 0 3 7 (79764736570182) true = box27686_28_gram2554_right := by decide +kernel

private theorem box27686_28_gram2555_run : box27686_28_gram2554_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2554_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2554_left

private def box27686_28_gram2555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2554_left 0 0 1 10 (152780222060810) false).map Grid.toRows)
private def box27686_28_gram2555_left : Option (Grid 12) := box27686_28_gram2555_leftRows.map Grid.ofRows
private theorem box27686_28_gram2555_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2554_left 0 0 1 10 (152780222060810) false = box27686_28_gram2555_left := by decide +kernel

private def box27686_28_gram2555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2554_left 0 0 1 10 (152780222060810) true).map Grid.toRows)
private def box27686_28_gram2555_right : Option (Grid 12) := box27686_28_gram2555_rightRows.map Grid.ofRows
private theorem box27686_28_gram2555_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2554_left 0 0 1 10 (152780222060810) true = box27686_28_gram2555_right := by decide +kernel

private def box27686_28_gram2556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2555_left.bind (run row27686Orientation.signs 2 0x50737051))).map Grid.toRows)
private def box27686_28_gram2556_run0 : Option (Grid 12) := box27686_28_gram2556_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2556_run0_eq : (box27686_28_gram2555_left.bind (run row27686Orientation.signs 2 0x50737051)) = box27686_28_gram2556_run0 := by decide +kernel

private theorem box27686_28_gram2556_run : box27686_28_gram2555_left.bind (run row27686Orientation.signs 2 0x50737051) = box27686_28_gram2556_run0 :=
  box27686_28_gram2556_run0_eq

private def box27686_28_gram2556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2556_run0 0 0 1 7 (-84321838097613) false).map Grid.toRows)
private def box27686_28_gram2556_left : Option (Grid 12) := box27686_28_gram2556_leftRows.map Grid.ofRows
private theorem box27686_28_gram2556_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2556_run0 0 0 1 7 (-84321838097613) false = box27686_28_gram2556_left := by decide +kernel

private def box27686_28_gram2556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2556_run0 0 0 1 7 (-84321838097613) true).map Grid.toRows)
private def box27686_28_gram2556_right : Option (Grid 12) := box27686_28_gram2556_rightRows.map Grid.ofRows
private theorem box27686_28_gram2556_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2556_run0 0 0 1 7 (-84321838097613) true = box27686_28_gram2556_right := by decide +kernel

private def box27686_28_gram2557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2556_left.bind (run row27686Orientation.signs 6 0xa751753171a5753171a57531))).map Grid.toRows)
private def box27686_28_gram2557_run0 : Option (Grid 12) := box27686_28_gram2557_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2557_run0_eq : (box27686_28_gram2556_left.bind (run row27686Orientation.signs 6 0xa751753171a5753171a57531)) = box27686_28_gram2557_run0 := by decide +kernel

private theorem box27686_28_gram2557_run : box27686_28_gram2556_left.bind (run row27686Orientation.signs 6 0xa751753171a5753171a57531) = box27686_28_gram2557_run0 :=
  box27686_28_gram2557_run0_eq

def box27686_28_gram2557 : Tree 12 := .close 6 0xa751753171a5753171a57531
private theorem box27686_28_gram2557_checked : box27686_28_gram2557.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2556_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2557_run (by decide +kernel)

private def box27686_28_gram2558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2556_right.bind (run row27686Orientation.signs 9 0x7653637270515031327075a1a47153717031))).map Grid.toRows)
private def box27686_28_gram2558_run0 : Option (Grid 12) := box27686_28_gram2558_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2558_run0_eq : (box27686_28_gram2556_right.bind (run row27686Orientation.signs 9 0x7653637270515031327075a1a47153717031)) = box27686_28_gram2558_run0 := by decide +kernel

private theorem box27686_28_gram2558_run : box27686_28_gram2556_right.bind (run row27686Orientation.signs 9 0x7653637270515031327075a1a47153717031) = box27686_28_gram2558_run0 :=
  box27686_28_gram2558_run0_eq

private def box27686_28_gram2558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2558_run0 0 0 3 7 (73883828969325) false).map Grid.toRows)
private def box27686_28_gram2558_left : Option (Grid 12) := box27686_28_gram2558_leftRows.map Grid.ofRows
private theorem box27686_28_gram2558_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2558_run0 0 0 3 7 (73883828969325) false = box27686_28_gram2558_left := by decide +kernel

private def box27686_28_gram2558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2558_run0 0 0 3 7 (73883828969325) true).map Grid.toRows)
private def box27686_28_gram2558_right : Option (Grid 12) := box27686_28_gram2558_rightRows.map Grid.ofRows
private theorem box27686_28_gram2558_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2558_run0 0 0 3 7 (73883828969325) true = box27686_28_gram2558_right := by decide +kernel

private def box27686_28_gram2559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2558_left.bind (run row27686Orientation.signs 8 0x63525273217332706372537170313270))).map Grid.toRows)
private def box27686_28_gram2559_run0 : Option (Grid 12) := box27686_28_gram2559_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2559_run0_eq : (box27686_28_gram2558_left.bind (run row27686Orientation.signs 8 0x63525273217332706372537170313270)) = box27686_28_gram2559_run0 := by decide +kernel

private theorem box27686_28_gram2559_run : box27686_28_gram2558_left.bind (run row27686Orientation.signs 8 0x63525273217332706372537170313270) = box27686_28_gram2559_run0 :=
  box27686_28_gram2559_run0_eq

private def box27686_28_gram2559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2559_run0 0 0 1 10 (147143773887987) false).map Grid.toRows)
private def box27686_28_gram2559_left : Option (Grid 12) := box27686_28_gram2559_leftRows.map Grid.ofRows
private theorem box27686_28_gram2559_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2559_run0 0 0 1 10 (147143773887987) false = box27686_28_gram2559_left := by decide +kernel

private def box27686_28_gram2559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2559_run0 0 0 1 10 (147143773887987) true).map Grid.toRows)
private def box27686_28_gram2559_right : Option (Grid 12) := box27686_28_gram2559_rightRows.map Grid.ofRows
private theorem box27686_28_gram2559_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2559_run0 0 0 1 10 (147143773887987) true = box27686_28_gram2559_right := by decide +kernel

private def box27686_28_gram2560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2559_left.bind (run row27686Orientation.signs 32 0x96b898b6987396718621762121a0974086b961a5967587a381939873a273827395439143904396719571a051a34154315031a621762132709840974084a743a761a587a376539143904353717051a3414031a62143a761a5a2738073a65375a154a182a1a471a371))).map Grid.toRows)
private def box27686_28_gram2560_run0 : Option (Grid 12) := box27686_28_gram2560_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2560_run0_eq : (box27686_28_gram2559_left.bind (run row27686Orientation.signs 32 0x96b898b6987396718621762121a0974086b961a5967587a381939873a273827395439143904396719571a051a34154315031a621762132709840974084a743a761a587a376539143904353717051a3414031a62143a761a5a2738073a65375a154a182a1a471a371)) = box27686_28_gram2560_run0 := by decide +kernel

private def box27686_28_gram2560_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2560_run0.bind (run row27686Orientation.signs 20 0x96b898b6987396718621762121a0974086b961a5967587a381939873a27382739543914390439671))).map Grid.toRows)
private def box27686_28_gram2560_run32 : Option (Grid 12) := box27686_28_gram2560_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2560_run32_eq : (box27686_28_gram2560_run0.bind (run row27686Orientation.signs 20 0x96b898b6987396718621762121a0974086b961a5967587a381939873a27382739543914390439671)) = box27686_28_gram2560_run32 := by decide +kernel

private theorem box27686_28_gram2560_run : box27686_28_gram2559_left.bind (run row27686Orientation.signs 52 0x96b898b6987396718621762121a0974086b961a5967587a381939873a273827395439143904396719571a051a34154315031a621762132709840974084a743a761a587a376539143904353717051a3414031a62143a761a5a2738073a65375a154a182a1a471a371) = box27686_28_gram2560_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x96b898b6987396718621762121a0974086b961a5967587a381939873a273827395439143904396719571a051a34154315031a621762132709840974084a743a761a587a376539143904353717051a3414031a62143a761a5a2738073a65375a154a182a1a471a371 box27686_28_gram2560_run0_eq (box27686_28_gram2560_run32_eq)

def box27686_28_gram2560 : Tree 12 := .close 52 0x96b898b6987396718621762121a0974086b961a5967587a381939873a273827395439143904396719571a051a34154315031a621762132709840974084a743a761a587a376539143904353717051a3414031a62143a761a5a2738073a65375a154a182a1a471a371
private theorem box27686_28_gram2560_checked : box27686_28_gram2560.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2559_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2560_run (by decide +kernel)

private def box27686_28_gram2561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2559_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b898b696756175819398738273954391438621762132a021a0974086b943a796756175975487a381939873a27382739543914390439571a451a051a341543150314031762121a032709840974084a743a761a587a3a0738073765391435371a4517051a34154314031a62143a761a5a273a65375a154a1a471a371a051))).map Grid.toRows)
private def box27686_28_gram2561_run0 : Option (Grid 12) := box27686_28_gram2561_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2561_run0_eq : (box27686_28_gram2559_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b898b696756175819398738273954391438621762132a021a0974086b943a796756175975487a381939873a27382739543914390439571a451a051a341543150314031762121a032709840974084a743a761a587a3a0738073765391435371a4517051a34154314031a62143a761a5a273a65375a154a1a471a371a051)) = box27686_28_gram2561_run0 := by decide +kernel

private def box27686_28_gram2561_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2561_run0.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b898b696756175819398738273954391438621762132a021a0974086b943a796756175975487a381939873a27382739543914390439571a451a051a341))).map Grid.toRows)
private def box27686_28_gram2561_run32 : Option (Grid 12) := box27686_28_gram2561_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2561_run32_eq : (box27686_28_gram2561_run0.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b898b696756175819398738273954391438621762132a021a0974086b943a796756175975487a381939873a27382739543914390439571a451a051a341)) = box27686_28_gram2561_run32 := by decide +kernel

private def box27686_28_gram2561_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2561_run32.bind (run row27686Orientation.signs 4 0x98b6967186217621))).map Grid.toRows)
private def box27686_28_gram2561_run64 : Option (Grid 12) := box27686_28_gram2561_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2561_run64_eq : (box27686_28_gram2561_run32.bind (run row27686Orientation.signs 4 0x98b6967186217621)) = box27686_28_gram2561_run64 := by decide +kernel

private theorem box27686_28_gram2561_run : box27686_28_gram2559_right.bind (run row27686Orientation.signs 68 0x98b696718621762186b996b898b696756175819398738273954391438621762132a021a0974086b943a796756175975487a381939873a27382739543914390439571a451a051a341543150314031762121a032709840974084a743a761a587a3a0738073765391435371a4517051a34154314031a62143a761a5a273a65375a154a1a471a371a051) = box27686_28_gram2561_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x98b696718621762186b996b898b696756175819398738273954391438621762132a021a0974086b943a796756175975487a381939873a27382739543914390439571a451a051a341543150314031762121a032709840974084a743a761a587a3a0738073765391435371a4517051a34154314031a62143a761a5a273a65375a154a1a471a371a051 box27686_28_gram2561_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x98b696718621762186b996b898b696756175819398738273954391438621762132a021a0974086b943a796756175975487a381939873a27382739543914390439571a451a051a341 box27686_28_gram2561_run32_eq (box27686_28_gram2561_run64_eq))

def box27686_28_gram2561 : Tree 12 := .close 68 0x98b696718621762186b996b898b696756175819398738273954391438621762132a021a0974086b943a796756175975487a381939873a27382739543914390439571a451a051a341543150314031762121a032709840974084a743a761a587a3a0738073765391435371a4517051a34154314031a62143a761a5a273a65375a154a1a471a371a051
private theorem box27686_28_gram2561_checked : box27686_28_gram2561.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2559_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2561_run (by decide +kernel)

def box27686_28_gram2559 : Tree 12 := .split 8 0x63525273217332706372537170313270 1 10 (147143773887987) box27686_28_gram2560 box27686_28_gram2561
private theorem box27686_28_gram2559_checked : box27686_28_gram2559.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2558_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2559_run box27686_28_gram2559_left_eq box27686_28_gram2559_right_eq box27686_28_gram2560_checked box27686_28_gram2561_checked

private def box27686_28_gram2562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2558_right.bind (run row27686Orientation.signs 32 0x61b8b19898b6b19381939843862186b996b8b39884a798b68193873296718261862186b996b898b661a581939873873296718261a62186217621974086b998b661a58193914390439671a621862176219840974086b943a761a59671a45154314031a62176219840974084a743a761a5819391439043a45154314031a621984043a761758493827380739043a4515431403176219840213084a743a761a587a3a2738073a65376536352a451a3515431327043a752736372a371537132717051753170313270))).map Grid.toRows)
private def box27686_28_gram2562_run0 : Option (Grid 12) := box27686_28_gram2562_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2562_run0_eq : (box27686_28_gram2558_right.bind (run row27686Orientation.signs 32 0x61b8b19898b6b19381939843862186b996b8b39884a798b68193873296718261862186b996b898b661a581939873873296718261a62186217621974086b998b661a58193914390439671a621862176219840974086b943a761a59671a45154314031a62176219840974084a743a761a5819391439043a45154314031a621984043a761758493827380739043a4515431403176219840213084a743a761a587a3a2738073a65376536352a451a3515431327043a752736372a371537132717051753170313270)) = box27686_28_gram2562_run0 := by decide +kernel

private def box27686_28_gram2562_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2562_run0.bind (run row27686Orientation.signs 32 0x61b8b19898b6b19381939843862186b996b8b39884a798b68193873296718261862186b996b898b661a581939873873296718261a62186217621974086b998b661a58193914390439671a621862176219840974086b943a761a59671a45154314031a62176219840974084a743a761a5819391439043a45154314031a621984043a761758493))).map Grid.toRows)
private def box27686_28_gram2562_run32 : Option (Grid 12) := box27686_28_gram2562_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2562_run32_eq : (box27686_28_gram2562_run0.bind (run row27686Orientation.signs 32 0x61b8b19898b6b19381939843862186b996b8b39884a798b68193873296718261862186b996b898b661a581939873873296718261a62186217621974086b998b661a58193914390439671a621862176219840974086b943a761a59671a45154314031a62176219840974084a743a761a5819391439043a45154314031a621984043a761758493)) = box27686_28_gram2562_run32 := by decide +kernel

private def box27686_28_gram2562_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2562_run32.bind (run row27686Orientation.signs 32 0x61b8b19898b6b19381939843862186b996b8b39884a798b68193873296718261862186b996b898b661a581939873873296718261a62186217621974086b998b661a581939143))).map Grid.toRows)
private def box27686_28_gram2562_run64 : Option (Grid 12) := box27686_28_gram2562_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2562_run64_eq : (box27686_28_gram2562_run32.bind (run row27686Orientation.signs 32 0x61b8b19898b6b19381939843862186b996b8b39884a798b68193873296718261862186b996b898b661a581939873873296718261a62186217621974086b998b661a581939143)) = box27686_28_gram2562_run64 := by decide +kernel

private def box27686_28_gram2562_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2562_run64.bind (run row27686Orientation.signs 3 0x61b8b19898b6))).map Grid.toRows)
private def box27686_28_gram2562_run96 : Option (Grid 12) := box27686_28_gram2562_run96Rows.map Grid.ofRows
private theorem box27686_28_gram2562_run96_eq : (box27686_28_gram2562_run64.bind (run row27686Orientation.signs 3 0x61b8b19898b6)) = box27686_28_gram2562_run96 := by decide +kernel

private theorem box27686_28_gram2562_run : box27686_28_gram2558_right.bind (run row27686Orientation.signs 99 0x61b8b19898b6b19381939843862186b996b8b39884a798b68193873296718261862186b996b898b661a581939873873296718261a62186217621974086b998b661a58193914390439671a621862176219840974086b943a761a59671a45154314031a62176219840974084a743a761a5819391439043a45154314031a621984043a761758493827380739043a4515431403176219840213084a743a761a587a3a2738073a65376536352a451a3515431327043a752736372a371537132717051753170313270) = box27686_28_gram2562_run96 :=
  run_from_eq row27686Orientation.signs 32 67 0x61b8b19898b6b19381939843862186b996b8b39884a798b68193873296718261862186b996b898b661a581939873873296718261a62186217621974086b998b661a58193914390439671a621862176219840974086b943a761a59671a45154314031a62176219840974084a743a761a5819391439043a45154314031a621984043a761758493827380739043a4515431403176219840213084a743a761a587a3a2738073a65376536352a451a3515431327043a752736372a371537132717051753170313270 box27686_28_gram2562_run0_eq (run_from_eq row27686Orientation.signs 32 35 0x61b8b19898b6b19381939843862186b996b8b39884a798b68193873296718261862186b996b898b661a581939873873296718261a62186217621974086b998b661a58193914390439671a621862176219840974086b943a761a59671a45154314031a62176219840974084a743a761a5819391439043a45154314031a621984043a761758493 box27686_28_gram2562_run32_eq (run_from_eq row27686Orientation.signs 32 3 0x61b8b19898b6b19381939843862186b996b8b39884a798b68193873296718261862186b996b898b661a581939873873296718261a62186217621974086b998b661a581939143 box27686_28_gram2562_run64_eq (box27686_28_gram2562_run96_eq)))

def box27686_28_gram2562 : Tree 12 := .close 99 0x61b8b19898b6b19381939843862186b996b8b39884a798b68193873296718261862186b996b898b661a581939873873296718261a62186217621974086b998b661a58193914390439671a621862176219840974086b943a761a59671a45154314031a62176219840974084a743a761a5819391439043a45154314031a621984043a761758493827380739043a4515431403176219840213084a743a761a587a3a2738073a65376536352a451a3515431327043a752736372a371537132717051753170313270
private theorem box27686_28_gram2562_checked : box27686_28_gram2562.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2558_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2562_run (by decide +kernel)

def box27686_28_gram2558 : Tree 12 := .split 9 0x7653637270515031327075a1a47153717031 3 7 (73883828969325) box27686_28_gram2559 box27686_28_gram2562
private theorem box27686_28_gram2558_checked : box27686_28_gram2558.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2556_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2558_run box27686_28_gram2558_left_eq box27686_28_gram2558_right_eq box27686_28_gram2559_checked box27686_28_gram2562_checked

def box27686_28_gram2556 : Tree 12 := .split 2 0x50737051 1 7 (-84321838097613) box27686_28_gram2557 box27686_28_gram2558
private theorem box27686_28_gram2556_checked : box27686_28_gram2556.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2555_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2556_run box27686_28_gram2556_left_eq box27686_28_gram2556_right_eq box27686_28_gram2557_checked box27686_28_gram2558_checked

private def box27686_28_gram2563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2555_right.bind (run row27686Orientation.signs 11 0xa27332a0a27332a0a273a351a05150735371705175a1))).map Grid.toRows)
private def box27686_28_gram2563_run0 : Option (Grid 12) := box27686_28_gram2563_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2563_run0_eq : (box27686_28_gram2555_right.bind (run row27686Orientation.signs 11 0xa27332a0a27332a0a273a351a05150735371705175a1)) = box27686_28_gram2563_run0 := by decide +kernel

private theorem box27686_28_gram2563_run : box27686_28_gram2555_right.bind (run row27686Orientation.signs 11 0xa27332a0a27332a0a273a351a05150735371705175a1) = box27686_28_gram2563_run0 :=
  box27686_28_gram2563_run0_eq

private def box27686_28_gram2563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2563_run0 0 0 1 7 (-84321838097613) false).map Grid.toRows)
private def box27686_28_gram2563_left : Option (Grid 12) := box27686_28_gram2563_leftRows.map Grid.ofRows
private theorem box27686_28_gram2563_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2563_run0 0 0 1 7 (-84321838097613) false = box27686_28_gram2563_left := by decide +kernel

private def box27686_28_gram2563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2563_run0 0 0 1 7 (-84321838097613) true).map Grid.toRows)
private def box27686_28_gram2563_right : Option (Grid 12) := box27686_28_gram2563_rightRows.map Grid.ofRows
private theorem box27686_28_gram2563_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2563_run0 0 0 1 7 (-84321838097613) true = box27686_28_gram2563_right := by decide +kernel

private def box27686_28_gram2564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2563_left.bind (run row27686Orientation.signs 3 0xa17575a17531))).map Grid.toRows)
private def box27686_28_gram2564_run0 : Option (Grid 12) := box27686_28_gram2564_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2564_run0_eq : (box27686_28_gram2563_left.bind (run row27686Orientation.signs 3 0xa17575a17531)) = box27686_28_gram2564_run0 := by decide +kernel

private theorem box27686_28_gram2564_run : box27686_28_gram2563_left.bind (run row27686Orientation.signs 3 0xa17575a17531) = box27686_28_gram2564_run0 :=
  box27686_28_gram2564_run0_eq

def box27686_28_gram2564 : Tree 12 := .close 3 0xa17575a17531
private theorem box27686_28_gram2564_checked : box27686_28_gram2564.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2563_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2564_run (by decide +kernel)

private def box27686_28_gram2565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2563_right.bind (run row27686Orientation.signs 32 0x61a5a62161a52173a62132a0984084a761a590a3a273a62132a0a94061a5a273217332a0a273a653635232a032a787a3a273527380736372a351a051503140313270765363725371a451705154315031327043a7a67587a37653637275a1a4717051703132a0))).map Grid.toRows)
private def box27686_28_gram2565_run0 : Option (Grid 12) := box27686_28_gram2565_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2565_run0_eq : (box27686_28_gram2563_right.bind (run row27686Orientation.signs 32 0x61a5a62161a52173a62132a0984084a761a590a3a273a62132a0a94061a5a273217332a0a273a653635232a032a787a3a273527380736372a351a051503140313270765363725371a451705154315031327043a7a67587a37653637275a1a4717051703132a0)) = box27686_28_gram2565_run0 := by decide +kernel

private def box27686_28_gram2565_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2565_run0.bind (run row27686Orientation.signs 19 0x61a5a62161a52173a62132a0984084a761a590a3a273a62132a0a94061a5a273217332a0a273))).map Grid.toRows)
private def box27686_28_gram2565_run32 : Option (Grid 12) := box27686_28_gram2565_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2565_run32_eq : (box27686_28_gram2565_run0.bind (run row27686Orientation.signs 19 0x61a5a62161a52173a62132a0984084a761a590a3a273a62132a0a94061a5a273217332a0a273)) = box27686_28_gram2565_run32 := by decide +kernel

private theorem box27686_28_gram2565_run : box27686_28_gram2563_right.bind (run row27686Orientation.signs 51 0x61a5a62161a52173a62132a0984084a761a590a3a273a62132a0a94061a5a273217332a0a273a653635232a032a787a3a273527380736372a351a051503140313270765363725371a451705154315031327043a7a67587a37653637275a1a4717051703132a0) = box27686_28_gram2565_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x61a5a62161a52173a62132a0984084a761a590a3a273a62132a0a94061a5a273217332a0a273a653635232a032a787a3a273527380736372a351a051503140313270765363725371a451705154315031327043a7a67587a37653637275a1a4717051703132a0 box27686_28_gram2565_run0_eq (box27686_28_gram2565_run32_eq)

private def box27686_28_gram2565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2565_run32 0 0 3 7 (73883828969325) false).map Grid.toRows)
private def box27686_28_gram2565_left : Option (Grid 12) := box27686_28_gram2565_leftRows.map Grid.ofRows
private theorem box27686_28_gram2565_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2565_run32 0 0 3 7 (73883828969325) false = box27686_28_gram2565_left := by decide +kernel

private def box27686_28_gram2565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2565_run32 0 0 3 7 (73883828969325) true).map Grid.toRows)
private def box27686_28_gram2565_right : Option (Grid 12) := box27686_28_gram2565_rightRows.map Grid.ofRows
private theorem box27686_28_gram2565_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2565_run32 0 0 3 7 (73883828969325) true = box27686_28_gram2565_right := by decide +kernel

private def box27686_28_gram2566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2565_left.bind (run row27686Orientation.signs 32 0x98b69873967186217621974086b996b898b661a58193987382732173914396714031a6218621762132a0974086b943a732a761a587a381939873a27382732173914390439671a451a35154314031a62176213270974043a761a587a3a273217391439043537143717031a6213270))).map Grid.toRows)
private def box27686_28_gram2566_run0 : Option (Grid 12) := box27686_28_gram2566_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2566_run0_eq : (box27686_28_gram2565_left.bind (run row27686Orientation.signs 32 0x98b69873967186217621974086b996b898b661a58193987382732173914396714031a6218621762132a0974086b943a732a761a587a381939873a27382732173914390439671a451a35154314031a62176213270974043a761a587a3a273217391439043537143717031a6213270)) = box27686_28_gram2566_run0 := by decide +kernel

private def box27686_28_gram2566_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2566_run0.bind (run row27686Orientation.signs 23 0x98b69873967186217621974086b996b898b661a58193987382732173914396714031a6218621762132a0974086b9))).map Grid.toRows)
private def box27686_28_gram2566_run32 : Option (Grid 12) := box27686_28_gram2566_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2566_run32_eq : (box27686_28_gram2566_run0.bind (run row27686Orientation.signs 23 0x98b69873967186217621974086b996b898b661a58193987382732173914396714031a6218621762132a0974086b9)) = box27686_28_gram2566_run32 := by decide +kernel

private theorem box27686_28_gram2566_run : box27686_28_gram2565_left.bind (run row27686Orientation.signs 55 0x98b69873967186217621974086b996b898b661a58193987382732173914396714031a6218621762132a0974086b943a732a761a587a381939873a27382732173914390439671a451a35154314031a62176213270974043a761a587a3a273217391439043537143717031a6213270) = box27686_28_gram2566_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x98b69873967186217621974086b996b898b661a58193987382732173914396714031a6218621762132a0974086b943a732a761a587a381939873a27382732173914390439671a451a35154314031a62176213270974043a761a587a3a273217391439043537143717031a6213270 box27686_28_gram2566_run0_eq (box27686_28_gram2566_run32_eq)

def box27686_28_gram2566 : Tree 12 := .close 55 0x98b69873967186217621974086b996b898b661a58193987382732173914396714031a6218621762132a0974086b943a732a761a587a381939873a27382732173914390439671a451a35154314031a62176213270974043a761a587a3a273217391439043537143717031a6213270
private theorem box27686_28_gram2566_checked : box27686_28_gram2566.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2565_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2566_run (by decide +kernel)

private def box27686_28_gram2567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2565_right.bind (run row27686Orientation.signs 32 0x86b996b898b698739671862176219740213086b932a761a59675819398738273954391439571a3514031a6217621327098409740213084a743a732a787a3a2739143547153713271705175317031))).map Grid.toRows)
private def box27686_28_gram2567_run0 : Option (Grid 12) := box27686_28_gram2567_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2567_run0_eq : (box27686_28_gram2565_right.bind (run row27686Orientation.signs 32 0x86b996b898b698739671862176219740213086b932a761a59675819398738273954391439571a3514031a6217621327098409740213084a743a732a787a3a2739143547153713271705175317031)) = box27686_28_gram2567_run0 := by decide +kernel

private def box27686_28_gram2567_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2567_run0.bind (run row27686Orientation.signs 7 0x86b996b898b69873967186217621))).map Grid.toRows)
private def box27686_28_gram2567_run32 : Option (Grid 12) := box27686_28_gram2567_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2567_run32_eq : (box27686_28_gram2567_run0.bind (run row27686Orientation.signs 7 0x86b996b898b69873967186217621)) = box27686_28_gram2567_run32 := by decide +kernel

private theorem box27686_28_gram2567_run : box27686_28_gram2565_right.bind (run row27686Orientation.signs 39 0x86b996b898b698739671862176219740213086b932a761a59675819398738273954391439571a3514031a6217621327098409740213084a743a732a787a3a2739143547153713271705175317031) = box27686_28_gram2567_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x86b996b898b698739671862176219740213086b932a761a59675819398738273954391439571a3514031a6217621327098409740213084a743a732a787a3a2739143547153713271705175317031 box27686_28_gram2567_run0_eq (box27686_28_gram2567_run32_eq)

def box27686_28_gram2567 : Tree 12 := .close 39 0x86b996b898b698739671862176219740213086b932a761a59675819398738273954391439571a3514031a6217621327098409740213084a743a732a787a3a2739143547153713271705175317031
private theorem box27686_28_gram2567_checked : box27686_28_gram2567.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2565_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2567_run (by decide +kernel)

def box27686_28_gram2565 : Tree 12 := .split 51 0x61a5a62161a52173a62132a0984084a761a590a3a273a62132a0a94061a5a273217332a0a273a653635232a032a787a3a273527380736372a351a051503140313270765363725371a451705154315031327043a7a67587a37653637275a1a4717051703132a0 3 7 (73883828969325) box27686_28_gram2566 box27686_28_gram2567
private theorem box27686_28_gram2565_checked : box27686_28_gram2565.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2563_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2565_run box27686_28_gram2565_left_eq box27686_28_gram2565_right_eq box27686_28_gram2566_checked box27686_28_gram2567_checked

def box27686_28_gram2563 : Tree 12 := .split 11 0xa27332a0a27332a0a273a351a05150735371705175a1 1 7 (-84321838097613) box27686_28_gram2564 box27686_28_gram2565
private theorem box27686_28_gram2563_checked : box27686_28_gram2563.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2555_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2563_run box27686_28_gram2563_left_eq box27686_28_gram2563_right_eq box27686_28_gram2564_checked box27686_28_gram2565_checked

def box27686_28_gram2555 : Tree 12 := .split 0 0x0 1 10 (152780222060810) box27686_28_gram2556 box27686_28_gram2563
private theorem box27686_28_gram2555_checked : box27686_28_gram2555.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2554_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2555_run box27686_28_gram2555_left_eq box27686_28_gram2555_right_eq box27686_28_gram2556_checked box27686_28_gram2563_checked

private def box27686_28_gram2568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2554_right.bind (run row27686Orientation.signs 4 0x5073327170517531))).map Grid.toRows)
private def box27686_28_gram2568_run0 : Option (Grid 12) := box27686_28_gram2568_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2568_run0_eq : (box27686_28_gram2554_right.bind (run row27686Orientation.signs 4 0x5073327170517531)) = box27686_28_gram2568_run0 := by decide +kernel

private theorem box27686_28_gram2568_run : box27686_28_gram2554_right.bind (run row27686Orientation.signs 4 0x5073327170517531) = box27686_28_gram2568_run0 :=
  box27686_28_gram2568_run0_eq

private def box27686_28_gram2568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2568_run0 0 0 1 10 (152780222060810) false).map Grid.toRows)
private def box27686_28_gram2568_left : Option (Grid 12) := box27686_28_gram2568_leftRows.map Grid.ofRows
private theorem box27686_28_gram2568_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2568_run0 0 0 1 10 (152780222060810) false = box27686_28_gram2568_left := by decide +kernel

private def box27686_28_gram2568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2568_run0 0 0 1 10 (152780222060810) true).map Grid.toRows)
private def box27686_28_gram2568_right : Option (Grid 12) := box27686_28_gram2568_rightRows.map Grid.ofRows
private theorem box27686_28_gram2568_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2568_run0 0 0 1 10 (152780222060810) true = box27686_28_gram2568_right := by decide +kernel

private def box27686_28_gram2569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2568_left.bind (run row27686Orientation.signs 19 0xa273637232a0a2737653637232a0a27332a0a27332a0a273a351a3755371a07375a1a351a051))).map Grid.toRows)
private def box27686_28_gram2569_run0 : Option (Grid 12) := box27686_28_gram2569_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2569_run0_eq : (box27686_28_gram2568_left.bind (run row27686Orientation.signs 19 0xa273637232a0a2737653637232a0a27332a0a27332a0a273a351a3755371a07375a1a351a051)) = box27686_28_gram2569_run0 := by decide +kernel

private theorem box27686_28_gram2569_run : box27686_28_gram2568_left.bind (run row27686Orientation.signs 19 0xa273637232a0a2737653637232a0a27332a0a27332a0a273a351a3755371a07375a1a351a051) = box27686_28_gram2569_run0 :=
  box27686_28_gram2569_run0_eq

private def box27686_28_gram2569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2569_run0 0 0 1 7 (-84321838097613) false).map Grid.toRows)
private def box27686_28_gram2569_left : Option (Grid 12) := box27686_28_gram2569_leftRows.map Grid.ofRows
private theorem box27686_28_gram2569_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2569_run0 0 0 1 7 (-84321838097613) false = box27686_28_gram2569_left := by decide +kernel

private def box27686_28_gram2569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2569_run0 0 0 1 7 (-84321838097613) true).map Grid.toRows)
private def box27686_28_gram2569_right : Option (Grid 12) := box27686_28_gram2569_rightRows.map Grid.ofRows
private theorem box27686_28_gram2569_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2569_run0 0 0 1 7 (-84321838097613) true = box27686_28_gram2569_right := by decide +kernel

private def box27686_28_gram2570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2569_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_28_gram2570_run0 : Option (Grid 12) := box27686_28_gram2570_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2570_run0_eq : (box27686_28_gram2569_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_28_gram2570_run0 := by decide +kernel

private theorem box27686_28_gram2570_run : box27686_28_gram2569_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_28_gram2570_run0 :=
  box27686_28_gram2570_run0_eq

def box27686_28_gram2570 : Tree 12 := .close 2 0xa7517531
private theorem box27686_28_gram2570_checked : box27686_28_gram2570.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2569_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2570_run (by decide +kernel)

private def box27686_28_gram2571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2569_right.bind (run row27686Orientation.signs 32 0x98b69675984395718621762184a09740213086b996756175975482a38193a27382738073984395439143957140317621327098409740213084a743a761a5a37587a380a3a073a65376539143635254715371a451a351705154315031403143a7a375527375a1a4715371703132a0))).map Grid.toRows)
private def box27686_28_gram2571_run0 : Option (Grid 12) := box27686_28_gram2571_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2571_run0_eq : (box27686_28_gram2569_right.bind (run row27686Orientation.signs 32 0x98b69675984395718621762184a09740213086b996756175975482a38193a27382738073984395439143957140317621327098409740213084a743a761a5a37587a380a3a073a65376539143635254715371a451a351705154315031403143a7a375527375a1a4715371703132a0)) = box27686_28_gram2571_run0 := by decide +kernel

private def box27686_28_gram2571_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2571_run0.bind (run row27686Orientation.signs 23 0x98b69675984395718621762184a09740213086b996756175975482a38193a2738273807398439543914395714031))).map Grid.toRows)
private def box27686_28_gram2571_run32 : Option (Grid 12) := box27686_28_gram2571_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2571_run32_eq : (box27686_28_gram2571_run0.bind (run row27686Orientation.signs 23 0x98b69675984395718621762184a09740213086b996756175975482a38193a2738273807398439543914395714031)) = box27686_28_gram2571_run32 := by decide +kernel

private theorem box27686_28_gram2571_run : box27686_28_gram2569_right.bind (run row27686Orientation.signs 55 0x98b69675984395718621762184a09740213086b996756175975482a38193a27382738073984395439143957140317621327098409740213084a743a761a5a37587a380a3a073a65376539143635254715371a451a351705154315031403143a7a375527375a1a4715371703132a0) = box27686_28_gram2571_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x98b69675984395718621762184a09740213086b996756175975482a38193a27382738073984395439143957140317621327098409740213084a743a761a5a37587a380a3a073a65376539143635254715371a451a351705154315031403143a7a375527375a1a4715371703132a0 box27686_28_gram2571_run0_eq (box27686_28_gram2571_run32_eq)

def box27686_28_gram2571 : Tree 12 := .close 55 0x98b69675984395718621762184a09740213086b996756175975482a38193a27382738073984395439143957140317621327098409740213084a743a761a5a37587a380a3a073a65376539143635254715371a451a351705154315031403143a7a375527375a1a4715371703132a0
private theorem box27686_28_gram2571_checked : box27686_28_gram2571.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2569_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2571_run (by decide +kernel)

def box27686_28_gram2569 : Tree 12 := .split 19 0xa273637232a0a2737653637232a0a27332a0a27332a0a273a351a3755371a07375a1a351a051 1 7 (-84321838097613) box27686_28_gram2570 box27686_28_gram2571
private theorem box27686_28_gram2569_checked : box27686_28_gram2569.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2568_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2569_run box27686_28_gram2569_left_eq box27686_28_gram2569_right_eq box27686_28_gram2570_checked box27686_28_gram2571_checked

private def box27686_28_gram2572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2568_right.bind (run row27686Orientation.signs 3 0x753171a575a1))).map Grid.toRows)
private def box27686_28_gram2572_run0 : Option (Grid 12) := box27686_28_gram2572_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2572_run0_eq : (box27686_28_gram2568_right.bind (run row27686Orientation.signs 3 0x753171a575a1)) = box27686_28_gram2572_run0 := by decide +kernel

private theorem box27686_28_gram2572_run : box27686_28_gram2568_right.bind (run row27686Orientation.signs 3 0x753171a575a1) = box27686_28_gram2572_run0 :=
  box27686_28_gram2572_run0_eq

def box27686_28_gram2572 : Tree 12 := .close 3 0x753171a575a1
private theorem box27686_28_gram2572_checked : box27686_28_gram2572.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2568_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2572_run (by decide +kernel)

def box27686_28_gram2568 : Tree 12 := .split 4 0x5073327170517531 1 10 (152780222060810) box27686_28_gram2569 box27686_28_gram2572
private theorem box27686_28_gram2568_checked : box27686_28_gram2568.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2554_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2568_run box27686_28_gram2568_left_eq box27686_28_gram2568_right_eq box27686_28_gram2569_checked box27686_28_gram2572_checked

def box27686_28_gram2554 : Tree 12 := .split 2 0x75a19731 3 7 (79764736570182) box27686_28_gram2555 box27686_28_gram2568
private theorem box27686_28_gram2554_checked : box27686_28_gram2554.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2552_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2554_run box27686_28_gram2554_left_eq box27686_28_gram2554_right_eq box27686_28_gram2555_checked box27686_28_gram2568_checked

def box27686_28_gram2552 : Tree 12 := .split 0 0x0 1 7 (-95430533265393) box27686_28_gram2553 box27686_28_gram2554
theorem box27686_28_gram2552_checked : box27686_28_gram2552.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2526_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2552_run box27686_28_gram2552_left_eq box27686_28_gram2552_right_eq box27686_28_gram2553_checked box27686_28_gram2554_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
