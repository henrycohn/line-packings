module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram2277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2276_left.bind (run row27686Orientation.signs 4 0x50739753537175a1))).map Grid.toRows)
private def box27686_29_gram2277_run0 : Option (Grid 12) := box27686_29_gram2277_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2277_run0_eq : (box27686_29_gram2276_left.bind (run row27686Orientation.signs 4 0x50739753537175a1)) = box27686_29_gram2277_run0 := by decide +kernel

private theorem box27686_29_gram2277_run : box27686_29_gram2276_left.bind (run row27686Orientation.signs 4 0x50739753537175a1) = box27686_29_gram2277_run0 :=
  box27686_29_gram2277_run0_eq

private def box27686_29_gram2277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2277_run0 0 0 1 7 (-84480856542188) false).map Grid.toRows)
private def box27686_29_gram2277_left : Option (Grid 12) := box27686_29_gram2277_leftRows.map Grid.ofRows
private theorem box27686_29_gram2277_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2277_run0 0 0 1 7 (-84480856542188) false = box27686_29_gram2277_left := by decide +kernel

private def box27686_29_gram2277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2277_run0 0 0 1 7 (-84480856542188) true).map Grid.toRows)
private def box27686_29_gram2277_right : Option (Grid 12) := box27686_29_gram2277_rightRows.map Grid.ofRows
private theorem box27686_29_gram2277_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2277_run0 0 0 1 7 (-84480856542188) true = box27686_29_gram2277_right := by decide +kernel

private def box27686_29_gram2278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2277_left.bind (run row27686Orientation.signs 13 0x87a3a0517051a3415031403175a1a47163714371327175317031))).map Grid.toRows)
private def box27686_29_gram2278_run0 : Option (Grid 12) := box27686_29_gram2278_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2278_run0_eq : (box27686_29_gram2277_left.bind (run row27686Orientation.signs 13 0x87a3a0517051a3415031403175a1a47163714371327175317031)) = box27686_29_gram2278_run0 := by decide +kernel

private theorem box27686_29_gram2278_run : box27686_29_gram2277_left.bind (run row27686Orientation.signs 13 0x87a3a0517051a3415031403175a1a47163714371327175317031) = box27686_29_gram2278_run0 :=
  box27686_29_gram2278_run0_eq

private def box27686_29_gram2278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2278_run0 0 0 3 7 (62495161038212) false).map Grid.toRows)
private def box27686_29_gram2278_left : Option (Grid 12) := box27686_29_gram2278_leftRows.map Grid.ofRows
private theorem box27686_29_gram2278_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2278_run0 0 0 3 7 (62495161038212) false = box27686_29_gram2278_left := by decide +kernel

private def box27686_29_gram2278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2278_run0 0 0 3 7 (62495161038212) true).map Grid.toRows)
private def box27686_29_gram2278_right : Option (Grid 12) := box27686_29_gram2278_rightRows.map Grid.ofRows
private theorem box27686_29_gram2278_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2278_run0 0 0 3 7 (62495161038212) true = box27686_29_gram2278_right := by decide +kernel

private def box27686_29_gram2279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2278_left.bind (run row27686Orientation.signs 19 0x4031a94043a72173a07390736372a3415031403132709840974084a787a38073537143717031))).map Grid.toRows)
private def box27686_29_gram2279_run0 : Option (Grid 12) := box27686_29_gram2279_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2279_run0_eq : (box27686_29_gram2278_left.bind (run row27686Orientation.signs 19 0x4031a94043a72173a07390736372a3415031403132709840974084a787a38073537143717031)) = box27686_29_gram2279_run0 := by decide +kernel

private theorem box27686_29_gram2279_run : box27686_29_gram2278_left.bind (run row27686Orientation.signs 19 0x4031a94043a72173a07390736372a3415031403132709840974084a787a38073537143717031) = box27686_29_gram2279_run0 :=
  box27686_29_gram2279_run0_eq

private def box27686_29_gram2279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2279_run0 0 0 1 10 (147453632121714) false).map Grid.toRows)
private def box27686_29_gram2279_left : Option (Grid 12) := box27686_29_gram2279_leftRows.map Grid.ofRows
private theorem box27686_29_gram2279_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2279_run0 0 0 1 10 (147453632121714) false = box27686_29_gram2279_left := by decide +kernel

private def box27686_29_gram2279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2279_run0 0 0 1 10 (147453632121714) true).map Grid.toRows)
private def box27686_29_gram2279_right : Option (Grid 12) := box27686_29_gram2279_rightRows.map Grid.ofRows
private theorem box27686_29_gram2279_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2279_run0 0 0 1 10 (147453632121714) true = box27686_29_gram2279_right := by decide +kernel

private def box27686_29_gram2280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2279_left.bind (run row27686Orientation.signs 32 0x80728762763276818261862182a021a086b963a996b861a5967587a38193978398739573a27380739143a0517051a3415031a6218621762182a032a021a09740954086b943a761a587a396a390a38193a9839873a273a0738073a65376539143635253717051a3415431403132a0a940974043a7a67587a390a3a983a2735273a07375a182a1a471a051a341))).map Grid.toRows)
private def box27686_29_gram2280_run0 : Option (Grid 12) := box27686_29_gram2280_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2280_run0_eq : (box27686_29_gram2279_left.bind (run row27686Orientation.signs 32 0x80728762763276818261862182a021a086b963a996b861a5967587a38193978398739573a27380739143a0517051a3415031a6218621762182a032a021a09740954086b943a761a587a396a390a38193a9839873a273a0738073a65376539143635253717051a3415431403132a0a940974043a7a67587a390a3a983a2735273a07375a182a1a471a051a341)) = box27686_29_gram2280_run0 := by decide +kernel

private def box27686_29_gram2280_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2280_run0.bind (run row27686Orientation.signs 32 0x80728762763276818261862182a021a086b963a996b861a5967587a38193978398739573a27380739143a0517051a3415031a6218621762182a032a021a09740954086b943a761a587a396a3))).map Grid.toRows)
private def box27686_29_gram2280_run32 : Option (Grid 12) := box27686_29_gram2280_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2280_run32_eq : (box27686_29_gram2280_run0.bind (run row27686Orientation.signs 32 0x80728762763276818261862182a021a086b963a996b861a5967587a38193978398739573a27380739143a0517051a3415031a6218621762182a032a021a09740954086b943a761a587a396a3)) = box27686_29_gram2280_run32 := by decide +kernel

private def box27686_29_gram2280_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2280_run32.bind (run row27686Orientation.signs 6 0x807287627632768182618621))).map Grid.toRows)
private def box27686_29_gram2280_run64 : Option (Grid 12) := box27686_29_gram2280_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2280_run64_eq : (box27686_29_gram2280_run32.bind (run row27686Orientation.signs 6 0x807287627632768182618621)) = box27686_29_gram2280_run64 := by decide +kernel

private theorem box27686_29_gram2280_run : box27686_29_gram2279_left.bind (run row27686Orientation.signs 70 0x80728762763276818261862182a021a086b963a996b861a5967587a38193978398739573a27380739143a0517051a3415031a6218621762182a032a021a09740954086b943a761a587a396a390a38193a9839873a273a0738073a65376539143635253717051a3415431403132a0a940974043a7a67587a390a3a983a2735273a07375a182a1a471a051a341) = box27686_29_gram2280_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x80728762763276818261862182a021a086b963a996b861a5967587a38193978398739573a27380739143a0517051a3415031a6218621762182a032a021a09740954086b943a761a587a396a390a38193a9839873a273a0738073a65376539143635253717051a3415431403132a0a940974043a7a67587a390a3a983a2735273a07375a182a1a471a051a341 box27686_29_gram2280_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x80728762763276818261862182a021a086b963a996b861a5967587a38193978398739573a27380739143a0517051a3415031a6218621762182a032a021a09740954086b943a761a587a396a3 box27686_29_gram2280_run32_eq (box27686_29_gram2280_run64_eq))

def box27686_29_gram2280 : Tree 12 := .close 70 0x80728762763276818261862182a021a086b963a996b861a5967587a38193978398739573a27380739143a0517051a3415031a6218621762182a032a021a09740954086b943a761a587a396a390a38193a9839873a273a0738073a65376539143635253717051a3415431403132a0a940974043a7a67587a390a3a983a2735273a07375a182a1a471a051a341
private theorem box27686_29_gram2280_checked : box27686_29_gram2280.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2279_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2280_run (by decide +kernel)

private def box27686_29_gram2281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2279_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b961a596758193987395738273a621762132a021a09740954061a587a396a390a3a273a073a65376539143635253717051a3415431403132a0a94043a7a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_29_gram2281_run0 : Option (Grid 12) := box27686_29_gram2281_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2281_run0_eq : (box27686_29_gram2279_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b961a596758193987395738273a621762132a021a09740954061a587a396a390a3a273a073a65376539143635253717051a3415431403132a0a94043a7a2735273a07375a1a471a051a341)) = box27686_29_gram2281_run0 := by decide +kernel

private def box27686_29_gram2281_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2281_run0.bind (run row27686Orientation.signs 11 0x96b898b696718621762186b961a59675819398739573))).map Grid.toRows)
private def box27686_29_gram2281_run32 : Option (Grid 12) := box27686_29_gram2281_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2281_run32_eq : (box27686_29_gram2281_run0.bind (run row27686Orientation.signs 11 0x96b898b696718621762186b961a59675819398739573)) = box27686_29_gram2281_run32 := by decide +kernel

private theorem box27686_29_gram2281_run : box27686_29_gram2279_right.bind (run row27686Orientation.signs 43 0x96b898b696718621762186b961a596758193987395738273a621762132a021a09740954061a587a396a390a3a273a073a65376539143635253717051a3415431403132a0a94043a7a2735273a07375a1a471a051a341) = box27686_29_gram2281_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x96b898b696718621762186b961a596758193987395738273a621762132a021a09740954061a587a396a390a3a273a073a65376539143635253717051a3415431403132a0a94043a7a2735273a07375a1a471a051a341 box27686_29_gram2281_run0_eq (box27686_29_gram2281_run32_eq)

def box27686_29_gram2281 : Tree 12 := .close 43 0x96b898b696718621762186b961a596758193987395738273a621762132a021a09740954061a587a396a390a3a273a073a65376539143635253717051a3415431403132a0a94043a7a2735273a07375a1a471a051a341
private theorem box27686_29_gram2281_checked : box27686_29_gram2281.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2279_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2281_run (by decide +kernel)

def box27686_29_gram2279 : Tree 12 := .split 19 0x4031a94043a72173a07390736372a3415031403132709840974084a787a38073537143717031 1 10 (147453632121714) box27686_29_gram2280 box27686_29_gram2281
private theorem box27686_29_gram2279_checked : box27686_29_gram2279.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2278_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2279_run box27686_29_gram2279_left_eq box27686_29_gram2279_right_eq box27686_29_gram2280_checked box27686_29_gram2281_checked

private def box27686_29_gram2282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2278_right.bind (run row27686Orientation.signs 32 0x623163b996b8b39898b696718621762186b996b898b661a5819398739671a6218621762186b996b898b661a59671a62186217621974086b961a58193987390739671a621762182a0974061a590738073a621974061a587a3879390739143a3414031a6219740213043a761a5a273a65390436352a351a34140313270984084a743a787a35273807376536372537132717051753170313270))).map Grid.toRows)
private def box27686_29_gram2282_run0 : Option (Grid 12) := box27686_29_gram2282_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2282_run0_eq : (box27686_29_gram2278_right.bind (run row27686Orientation.signs 32 0x623163b996b8b39898b696718621762186b996b898b661a5819398739671a6218621762186b996b898b661a59671a62186217621974086b961a58193987390739671a621762182a0974061a590738073a621974061a587a3879390739143a3414031a6219740213043a761a5a273a65390436352a351a34140313270984084a743a787a35273807376536372537132717051753170313270)) = box27686_29_gram2282_run0 := by decide +kernel

private def box27686_29_gram2282_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2282_run0.bind (run row27686Orientation.signs 32 0x623163b996b8b39898b696718621762186b996b898b661a5819398739671a6218621762186b996b898b661a59671a62186217621974086b961a58193987390739671a621762182a0974061a590738073a621974061a587a3))).map Grid.toRows)
private def box27686_29_gram2282_run32 : Option (Grid 12) := box27686_29_gram2282_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2282_run32_eq : (box27686_29_gram2282_run0.bind (run row27686Orientation.signs 32 0x623163b996b8b39898b696718621762186b996b898b661a5819398739671a6218621762186b996b898b661a59671a62186217621974086b961a58193987390739671a621762182a0974061a590738073a621974061a587a3)) = box27686_29_gram2282_run32 := by decide +kernel

private def box27686_29_gram2282_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2282_run32.bind (run row27686Orientation.signs 12 0x623163b996b8b39898b696718621762186b996b898b661a5))).map Grid.toRows)
private def box27686_29_gram2282_run64 : Option (Grid 12) := box27686_29_gram2282_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2282_run64_eq : (box27686_29_gram2282_run32.bind (run row27686Orientation.signs 12 0x623163b996b8b39898b696718621762186b996b898b661a5)) = box27686_29_gram2282_run64 := by decide +kernel

private theorem box27686_29_gram2282_run : box27686_29_gram2278_right.bind (run row27686Orientation.signs 76 0x623163b996b8b39898b696718621762186b996b898b661a5819398739671a6218621762186b996b898b661a59671a62186217621974086b961a58193987390739671a621762182a0974061a590738073a621974061a587a3879390739143a3414031a6219740213043a761a5a273a65390436352a351a34140313270984084a743a787a35273807376536372537132717051753170313270) = box27686_29_gram2282_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x623163b996b8b39898b696718621762186b996b898b661a5819398739671a6218621762186b996b898b661a59671a62186217621974086b961a58193987390739671a621762182a0974061a590738073a621974061a587a3879390739143a3414031a6219740213043a761a5a273a65390436352a351a34140313270984084a743a787a35273807376536372537132717051753170313270 box27686_29_gram2282_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x623163b996b8b39898b696718621762186b996b898b661a5819398739671a6218621762186b996b898b661a59671a62186217621974086b961a58193987390739671a621762182a0974061a590738073a621974061a587a3 box27686_29_gram2282_run32_eq (box27686_29_gram2282_run64_eq))

def box27686_29_gram2282 : Tree 12 := .close 76 0x623163b996b8b39898b696718621762186b996b898b661a5819398739671a6218621762186b996b898b661a59671a62186217621974086b961a58193987390739671a621762182a0974061a590738073a621974061a587a3879390739143a3414031a6219740213043a761a5a273a65390436352a351a34140313270984084a743a787a35273807376536372537132717051753170313270
private theorem box27686_29_gram2282_checked : box27686_29_gram2282.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2278_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2282_run (by decide +kernel)

def box27686_29_gram2278 : Tree 12 := .split 13 0x87a3a0517051a3415031403175a1a47163714371327175317031 3 7 (62495161038212) box27686_29_gram2279 box27686_29_gram2282
private theorem box27686_29_gram2278_checked : box27686_29_gram2278.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2277_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2278_run box27686_29_gram2278_left_eq box27686_29_gram2278_right_eq box27686_29_gram2279_checked box27686_29_gram2282_checked

private def box27686_29_gram2283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2277_right.bind (run row27686Orientation.signs 4 0xa67575a1a4716371))).map Grid.toRows)
private def box27686_29_gram2283_run0 : Option (Grid 12) := box27686_29_gram2283_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2283_run0_eq : (box27686_29_gram2277_right.bind (run row27686Orientation.signs 4 0xa67575a1a4716371)) = box27686_29_gram2283_run0 := by decide +kernel

private theorem box27686_29_gram2283_run : box27686_29_gram2277_right.bind (run row27686Orientation.signs 4 0xa67575a1a4716371) = box27686_29_gram2283_run0 :=
  box27686_29_gram2283_run0_eq

private def box27686_29_gram2283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2283_run0 0 0 3 7 (62495161038212) false).map Grid.toRows)
private def box27686_29_gram2283_left : Option (Grid 12) := box27686_29_gram2283_leftRows.map Grid.ofRows
private theorem box27686_29_gram2283_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2283_run0 0 0 3 7 (62495161038212) false = box27686_29_gram2283_left := by decide +kernel

private def box27686_29_gram2283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2283_run0 0 0 3 7 (62495161038212) true).map Grid.toRows)
private def box27686_29_gram2283_right : Option (Grid 12) := box27686_29_gram2283_rightRows.map Grid.ofRows
private theorem box27686_29_gram2283_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2283_run0 0 0 3 7 (62495161038212) true = box27686_29_gram2283_right := by decide +kernel

private def box27686_29_gram2284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2283_left.bind (run row27686Orientation.signs 18 0x635232a0a94097405273217390436372a05150314031327043a776536372a37153717031))).map Grid.toRows)
private def box27686_29_gram2284_run0 : Option (Grid 12) := box27686_29_gram2284_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2284_run0_eq : (box27686_29_gram2283_left.bind (run row27686Orientation.signs 18 0x635232a0a94097405273217390436372a05150314031327043a776536372a37153717031)) = box27686_29_gram2284_run0 := by decide +kernel

private theorem box27686_29_gram2284_run : box27686_29_gram2283_left.bind (run row27686Orientation.signs 18 0x635232a0a94097405273217390436372a05150314031327043a776536372a37153717031) = box27686_29_gram2284_run0 :=
  box27686_29_gram2284_run0_eq

private def box27686_29_gram2284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2284_run0 0 0 1 10 (147453632121714) false).map Grid.toRows)
private def box27686_29_gram2284_left : Option (Grid 12) := box27686_29_gram2284_leftRows.map Grid.ofRows
private theorem box27686_29_gram2284_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2284_run0 0 0 1 10 (147453632121714) false = box27686_29_gram2284_left := by decide +kernel

private def box27686_29_gram2284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2284_run0 0 0 1 10 (147453632121714) true).map Grid.toRows)
private def box27686_29_gram2284_right : Option (Grid 12) := box27686_29_gram2284_rightRows.map Grid.ofRows
private theorem box27686_29_gram2284_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2284_run0 0 0 1 10 (147453632121714) true = box27686_29_gram2284_right := by decide +kernel

private def box27686_29_gram2285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2284_left.bind (run row27686Orientation.signs 32 0x409898b69671847186217621974086b961a59675819398738273807391439043967195714031a62176219840974084a743a761a587a3a273807376539143904363525371a3414031a62143a761a5a2735273a65375a182a1a471a341))).map Grid.toRows)
private def box27686_29_gram2285_run0 : Option (Grid 12) := box27686_29_gram2285_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2285_run0_eq : (box27686_29_gram2284_left.bind (run row27686Orientation.signs 32 0x409898b69671847186217621974086b961a59675819398738273807391439043967195714031a62176219840974084a743a761a587a3a273807376539143904363525371a3414031a62143a761a5a2735273a65375a182a1a471a341)) = box27686_29_gram2285_run0 := by decide +kernel

private def box27686_29_gram2285_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2285_run0.bind (run row27686Orientation.signs 14 0x409898b69671847186217621974086b961a596758193987382738073))).map Grid.toRows)
private def box27686_29_gram2285_run32 : Option (Grid 12) := box27686_29_gram2285_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2285_run32_eq : (box27686_29_gram2285_run0.bind (run row27686Orientation.signs 14 0x409898b69671847186217621974086b961a596758193987382738073)) = box27686_29_gram2285_run32 := by decide +kernel

private theorem box27686_29_gram2285_run : box27686_29_gram2284_left.bind (run row27686Orientation.signs 46 0x409898b69671847186217621974086b961a59675819398738273807391439043967195714031a62176219840974084a743a761a587a3a273807376539143904363525371a3414031a62143a761a5a2735273a65375a182a1a471a341) = box27686_29_gram2285_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x409898b69671847186217621974086b961a59675819398738273807391439043967195714031a62176219840974084a743a761a587a3a273807376539143904363525371a3414031a62143a761a5a2735273a65375a182a1a471a341 box27686_29_gram2285_run0_eq (box27686_29_gram2285_run32_eq)

def box27686_29_gram2285 : Tree 12 := .close 46 0x409898b69671847186217621974086b961a59675819398738273807391439043967195714031a62176219840974084a743a761a587a3a273807376539143904363525371a3414031a62143a761a5a2735273a65375a182a1a471a341
private theorem box27686_29_gram2285_checked : box27686_29_gram2285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2284_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2285_run (by decide +kernel)

private def box27686_29_gram2286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2284_right.bind (run row27686Orientation.signs 32 0x9762769196719761762196b898b661a598739671a6218621762121a0974086b961a5967592a381939873a273827391439571a051a34150314031a6217621974043a761a587a3a2739143904376925371a3414031a62192a032a0a940984084a743a761a587a396a392a3a2738073a65387a175a1a471a051a341))).map Grid.toRows)
private def box27686_29_gram2286_run0 : Option (Grid 12) := box27686_29_gram2286_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2286_run0_eq : (box27686_29_gram2284_right.bind (run row27686Orientation.signs 32 0x9762769196719761762196b898b661a598739671a6218621762121a0974086b961a5967592a381939873a273827391439571a051a34150314031a6217621974043a761a587a3a2739143904376925371a3414031a62192a032a0a940984084a743a761a587a396a392a3a2738073a65387a175a1a471a051a341)) = box27686_29_gram2286_run0 := by decide +kernel

private def box27686_29_gram2286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2286_run0.bind (run row27686Orientation.signs 29 0x9762769196719761762196b898b661a598739671a6218621762121a0974086b961a5967592a381939873a273827391439571a051a34150314031))).map Grid.toRows)
private def box27686_29_gram2286_run32 : Option (Grid 12) := box27686_29_gram2286_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2286_run32_eq : (box27686_29_gram2286_run0.bind (run row27686Orientation.signs 29 0x9762769196719761762196b898b661a598739671a6218621762121a0974086b961a5967592a381939873a273827391439571a051a34150314031)) = box27686_29_gram2286_run32 := by decide +kernel

private theorem box27686_29_gram2286_run : box27686_29_gram2284_right.bind (run row27686Orientation.signs 61 0x9762769196719761762196b898b661a598739671a6218621762121a0974086b961a5967592a381939873a273827391439571a051a34150314031a6217621974043a761a587a3a2739143904376925371a3414031a62192a032a0a940984084a743a761a587a396a392a3a2738073a65387a175a1a471a051a341) = box27686_29_gram2286_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x9762769196719761762196b898b661a598739671a6218621762121a0974086b961a5967592a381939873a273827391439571a051a34150314031a6217621974043a761a587a3a2739143904376925371a3414031a62192a032a0a940984084a743a761a587a396a392a3a2738073a65387a175a1a471a051a341 box27686_29_gram2286_run0_eq (box27686_29_gram2286_run32_eq)

def box27686_29_gram2286 : Tree 12 := .close 61 0x9762769196719761762196b898b661a598739671a6218621762121a0974086b961a5967592a381939873a273827391439571a051a34150314031a6217621974043a761a587a3a2739143904376925371a3414031a62192a032a0a940984084a743a761a587a396a392a3a2738073a65387a175a1a471a051a341
private theorem box27686_29_gram2286_checked : box27686_29_gram2286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2284_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2286_run (by decide +kernel)

def box27686_29_gram2284 : Tree 12 := .split 18 0x635232a0a94097405273217390436372a05150314031327043a776536372a37153717031 1 10 (147453632121714) box27686_29_gram2285 box27686_29_gram2286
private theorem box27686_29_gram2284_checked : box27686_29_gram2284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2283_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2284_run box27686_29_gram2284_left_eq box27686_29_gram2284_right_eq box27686_29_gram2285_checked box27686_29_gram2286_checked

private def box27686_29_gram2287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2283_right.bind (run row27686Orientation.signs 14 0x635252732173904363724031327043a776536372a371537132717031))).map Grid.toRows)
private def box27686_29_gram2287_run0 : Option (Grid 12) := box27686_29_gram2287_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2287_run0_eq : (box27686_29_gram2283_right.bind (run row27686Orientation.signs 14 0x635252732173904363724031327043a776536372a371537132717031)) = box27686_29_gram2287_run0 := by decide +kernel

private theorem box27686_29_gram2287_run : box27686_29_gram2283_right.bind (run row27686Orientation.signs 14 0x635252732173904363724031327043a776536372a371537132717031) = box27686_29_gram2287_run0 :=
  box27686_29_gram2287_run0_eq

private def box27686_29_gram2287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2287_run0 0 0 1 10 (147453632121714) false).map Grid.toRows)
private def box27686_29_gram2287_left : Option (Grid 12) := box27686_29_gram2287_leftRows.map Grid.ofRows
private theorem box27686_29_gram2287_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2287_run0 0 0 1 10 (147453632121714) false = box27686_29_gram2287_left := by decide +kernel

private def box27686_29_gram2287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2287_run0 0 0 1 10 (147453632121714) true).map Grid.toRows)
private def box27686_29_gram2287_right : Option (Grid 12) := box27686_29_gram2287_rightRows.map Grid.ofRows
private theorem box27686_29_gram2287_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2287_run0 0 0 1 10 (147453632121714) true = box27686_29_gram2287_right := by decide +kernel

private def box27686_29_gram2288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2287_left.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b861a58193987382739671a6218621762121a0974061a587a3827391439043a051a34150314031a62143a761a587a35371a341a621984084a743a761a587a3a2738073a653765375a182a1a471a371))).map Grid.toRows)
private def box27686_29_gram2288_run0 : Option (Grid 12) := box27686_29_gram2288_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2288_run0_eq : (box27686_29_gram2287_left.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b861a58193987382739671a6218621762121a0974061a587a3827391439043a051a34150314031a62143a761a587a35371a341a621984084a743a761a587a3a2738073a653765375a182a1a471a371)) = box27686_29_gram2288_run0 := by decide +kernel

private def box27686_29_gram2288_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2288_run0.bind (run row27686Orientation.signs 13 0x98b696718621762186b996b861a58193987382739671a6218621))).map Grid.toRows)
private def box27686_29_gram2288_run32 : Option (Grid 12) := box27686_29_gram2288_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2288_run32_eq : (box27686_29_gram2288_run0.bind (run row27686Orientation.signs 13 0x98b696718621762186b996b861a58193987382739671a6218621)) = box27686_29_gram2288_run32 := by decide +kernel

private theorem box27686_29_gram2288_run : box27686_29_gram2287_left.bind (run row27686Orientation.signs 45 0x98b696718621762186b996b861a58193987382739671a6218621762121a0974061a587a3827391439043a051a34150314031a62143a761a587a35371a341a621984084a743a761a587a3a2738073a653765375a182a1a471a371) = box27686_29_gram2288_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x98b696718621762186b996b861a58193987382739671a6218621762121a0974061a587a3827391439043a051a34150314031a62143a761a587a35371a341a621984084a743a761a587a3a2738073a653765375a182a1a471a371 box27686_29_gram2288_run0_eq (box27686_29_gram2288_run32_eq)

def box27686_29_gram2288 : Tree 12 := .close 45 0x98b696718621762186b996b861a58193987382739671a6218621762121a0974061a587a3827391439043a051a34150314031a62143a761a587a35371a341a621984084a743a761a587a3a2738073a653765375a182a1a471a371
private theorem box27686_29_gram2288_checked : box27686_29_gram2288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2287_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2288_run (by decide +kernel)

private def box27686_29_gram2289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2287_right.bind (run row27686Orientation.signs 32 0x86b996b898b69873967186217621974086b961a587a3819398738273914390439671a3414031a621762132a021a0974043a761a5a05150314031a62161a587a3a273a65376539143904363525371a341984084a743a787a35273807387a175a1a471a341))).map Grid.toRows)
private def box27686_29_gram2289_run0 : Option (Grid 12) := box27686_29_gram2289_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2289_run0_eq : (box27686_29_gram2287_right.bind (run row27686Orientation.signs 32 0x86b996b898b69873967186217621974086b961a587a3819398738273914390439671a3414031a621762132a021a0974043a761a5a05150314031a62161a587a3a273a65376539143904363525371a341984084a743a787a35273807387a175a1a471a341)) = box27686_29_gram2289_run0 := by decide +kernel

private def box27686_29_gram2289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2289_run0.bind (run row27686Orientation.signs 18 0x86b996b898b69873967186217621974086b961a587a3819398738273914390439671a341))).map Grid.toRows)
private def box27686_29_gram2289_run32 : Option (Grid 12) := box27686_29_gram2289_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2289_run32_eq : (box27686_29_gram2289_run0.bind (run row27686Orientation.signs 18 0x86b996b898b69873967186217621974086b961a587a3819398738273914390439671a341)) = box27686_29_gram2289_run32 := by decide +kernel

private theorem box27686_29_gram2289_run : box27686_29_gram2287_right.bind (run row27686Orientation.signs 50 0x86b996b898b69873967186217621974086b961a587a3819398738273914390439671a3414031a621762132a021a0974043a761a5a05150314031a62161a587a3a273a65376539143904363525371a341984084a743a787a35273807387a175a1a471a341) = box27686_29_gram2289_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x86b996b898b69873967186217621974086b961a587a3819398738273914390439671a3414031a621762132a021a0974043a761a5a05150314031a62161a587a3a273a65376539143904363525371a341984084a743a787a35273807387a175a1a471a341 box27686_29_gram2289_run0_eq (box27686_29_gram2289_run32_eq)

def box27686_29_gram2289 : Tree 12 := .close 50 0x86b996b898b69873967186217621974086b961a587a3819398738273914390439671a3414031a621762132a021a0974043a761a5a05150314031a62161a587a3a273a65376539143904363525371a341984084a743a787a35273807387a175a1a471a341
private theorem box27686_29_gram2289_checked : box27686_29_gram2289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2287_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2289_run (by decide +kernel)

def box27686_29_gram2287 : Tree 12 := .split 14 0x635252732173904363724031327043a776536372a371537132717031 1 10 (147453632121714) box27686_29_gram2288 box27686_29_gram2289
private theorem box27686_29_gram2287_checked : box27686_29_gram2287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2283_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2287_run box27686_29_gram2287_left_eq box27686_29_gram2287_right_eq box27686_29_gram2288_checked box27686_29_gram2289_checked

def box27686_29_gram2283 : Tree 12 := .split 4 0xa67575a1a4716371 3 7 (62495161038212) box27686_29_gram2284 box27686_29_gram2287
private theorem box27686_29_gram2283_checked : box27686_29_gram2283.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2277_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2283_run box27686_29_gram2283_left_eq box27686_29_gram2283_right_eq box27686_29_gram2284_checked box27686_29_gram2287_checked

def box27686_29_gram2277 : Tree 12 := .split 4 0x50739753537175a1 1 7 (-84480856542188) box27686_29_gram2278 box27686_29_gram2283
theorem box27686_29_gram2277_checked : box27686_29_gram2277.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2276_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2277_run box27686_29_gram2277_left_eq box27686_29_gram2277_right_eq box27686_29_gram2278_checked box27686_29_gram2283_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
