module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram2432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2418_right.bind (run row27686Orientation.signs 13 0x5031403143a787a3507353717051a34143a787a175a1a471a341))).map Grid.toRows)
private def box27686_30_gram2432_run0 : Option (Grid 12) := box27686_30_gram2432_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2432_run0_eq : (box27686_30_gram2418_right.bind (run row27686Orientation.signs 13 0x5031403143a787a3507353717051a34143a787a175a1a471a341)) = box27686_30_gram2432_run0 := by decide +kernel

private theorem box27686_30_gram2432_run : box27686_30_gram2418_right.bind (run row27686Orientation.signs 13 0x5031403143a787a3507353717051a34143a787a175a1a471a341) = box27686_30_gram2432_run0 :=
  box27686_30_gram2432_run0_eq

private def box27686_30_gram2432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2432_run0 0 0 1 7 (-84639442869885) false).map Grid.toRows)
private def box27686_30_gram2432_left : Option (Grid 12) := box27686_30_gram2432_leftRows.map Grid.ofRows
private theorem box27686_30_gram2432_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2432_run0 0 0 1 7 (-84639442869885) false = box27686_30_gram2432_left := by decide +kernel

private def box27686_30_gram2432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2432_run0 0 0 1 7 (-84639442869885) true).map Grid.toRows)
private def box27686_30_gram2432_right : Option (Grid 12) := box27686_30_gram2432_rightRows.map Grid.ofRows
private theorem box27686_30_gram2432_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2432_run0 0 0 1 7 (-84639442869885) true = box27686_30_gram2432_right := by decide +kernel

private def box27686_30_gram2433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2432_left.bind (run row27686Orientation.signs 32 0x61a5a273217391434031a62132a043a761a587a390a3a2732173a341a62132a0a94043a761a590a3a273a451a34154314031a62132a043a761a5a2732173a65376536352a451a341543132a0a94043a790a3a2735273a4515431403132a043a7a2736372a451a351a05170515431503132a043a7a2735371a051a3413270a940984084a743a7a675a073807375a1a4713271705175317031))).map Grid.toRows)
private def box27686_30_gram2433_run0 : Option (Grid 12) := box27686_30_gram2433_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2433_run0_eq : (box27686_30_gram2432_left.bind (run row27686Orientation.signs 32 0x61a5a273217391434031a62132a043a761a587a390a3a2732173a341a62132a0a94043a761a590a3a273a451a34154314031a62132a043a761a5a2732173a65376536352a451a341543132a0a94043a790a3a2735273a4515431403132a043a7a2736372a451a351a05170515431503132a043a7a2735371a051a3413270a940984084a743a7a675a073807375a1a4713271705175317031)) = box27686_30_gram2433_run0 := by decide +kernel

private def box27686_30_gram2433_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2433_run0.bind (run row27686Orientation.signs 32 0x61a5a273217391434031a62132a043a761a587a390a3a2732173a341a62132a0a94043a761a590a3a273a451a34154314031a62132a043a761a5a2732173a65376536352a451a341543132a0a94043a790a3a2735273a451))).map Grid.toRows)
private def box27686_30_gram2433_run32 : Option (Grid 12) := box27686_30_gram2433_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2433_run32_eq : (box27686_30_gram2433_run0.bind (run row27686Orientation.signs 32 0x61a5a273217391434031a62132a043a761a587a390a3a2732173a341a62132a0a94043a761a590a3a273a451a34154314031a62132a043a761a5a2732173a65376536352a451a341543132a0a94043a790a3a2735273a451)) = box27686_30_gram2433_run32 := by decide +kernel

private def box27686_30_gram2433_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2433_run32.bind (run row27686Orientation.signs 12 0x61a5a273217391434031a62132a043a761a587a390a3a273))).map Grid.toRows)
private def box27686_30_gram2433_run64 : Option (Grid 12) := box27686_30_gram2433_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2433_run64_eq : (box27686_30_gram2433_run32.bind (run row27686Orientation.signs 12 0x61a5a273217391434031a62132a043a761a587a390a3a273)) = box27686_30_gram2433_run64 := by decide +kernel

private theorem box27686_30_gram2433_run : box27686_30_gram2432_left.bind (run row27686Orientation.signs 76 0x61a5a273217391434031a62132a043a761a587a390a3a2732173a341a62132a0a94043a761a590a3a273a451a34154314031a62132a043a761a5a2732173a65376536352a451a341543132a0a94043a790a3a2735273a4515431403132a043a7a2736372a451a351a05170515431503132a043a7a2735371a051a3413270a940984084a743a7a675a073807375a1a4713271705175317031) = box27686_30_gram2433_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x61a5a273217391434031a62132a043a761a587a390a3a2732173a341a62132a0a94043a761a590a3a273a451a34154314031a62132a043a761a5a2732173a65376536352a451a341543132a0a94043a790a3a2735273a4515431403132a043a7a2736372a451a351a05170515431503132a043a7a2735371a051a3413270a940984084a743a7a675a073807375a1a4713271705175317031 box27686_30_gram2433_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x61a5a273217391434031a62132a043a761a587a390a3a2732173a341a62132a0a94043a761a590a3a273a451a34154314031a62132a043a761a5a2732173a65376536352a451a341543132a0a94043a790a3a2735273a451 box27686_30_gram2433_run32_eq (box27686_30_gram2433_run64_eq))

private def box27686_30_gram2433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2433_run64 0 0 3 7 (62869152204140) false).map Grid.toRows)
private def box27686_30_gram2433_left : Option (Grid 12) := box27686_30_gram2433_leftRows.map Grid.ofRows
private theorem box27686_30_gram2433_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2433_run64 0 0 3 7 (62869152204140) false = box27686_30_gram2433_left := by decide +kernel

private def box27686_30_gram2433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2433_run64 0 0 3 7 (62869152204140) true).map Grid.toRows)
private def box27686_30_gram2433_right : Option (Grid 12) := box27686_30_gram2433_rightRows.map Grid.ofRows
private theorem box27686_30_gram2433_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2433_run64 0 0 3 7 (62869152204140) true = box27686_30_gram2433_right := by decide +kernel

private def box27686_30_gram2434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2433_left.bind (run row27686Orientation.signs 32 0x98b69873967186217621974086b996b898b661a587a38193987382732173914390439671a3414031a6218621762132a0974086b943a761a587a390a381939873a27382732173a073914396714371a451a34154317031a621762132a0a9409740))).map Grid.toRows)
private def box27686_30_gram2434_run0 : Option (Grid 12) := box27686_30_gram2434_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2434_run0_eq : (box27686_30_gram2433_left.bind (run row27686Orientation.signs 32 0x98b69873967186217621974086b996b898b661a587a38193987382732173914390439671a3414031a6218621762132a0974086b943a761a587a390a381939873a27382732173a073914396714371a451a34154317031a621762132a0a9409740)) = box27686_30_gram2434_run0 := by decide +kernel

private def box27686_30_gram2434_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2434_run0.bind (run row27686Orientation.signs 16 0x98b69873967186217621974086b996b898b661a587a381939873827321739143))).map Grid.toRows)
private def box27686_30_gram2434_run32 : Option (Grid 12) := box27686_30_gram2434_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2434_run32_eq : (box27686_30_gram2434_run0.bind (run row27686Orientation.signs 16 0x98b69873967186217621974086b996b898b661a587a381939873827321739143)) = box27686_30_gram2434_run32 := by decide +kernel

private theorem box27686_30_gram2434_run : box27686_30_gram2433_left.bind (run row27686Orientation.signs 48 0x98b69873967186217621974086b996b898b661a587a38193987382732173914390439671a3414031a6218621762132a0974086b943a761a587a390a381939873a27382732173a073914396714371a451a34154317031a621762132a0a9409740) = box27686_30_gram2434_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x98b69873967186217621974086b996b898b661a587a38193987382732173914390439671a3414031a6218621762132a0974086b943a761a587a390a381939873a27382732173a073914396714371a451a34154317031a621762132a0a9409740 box27686_30_gram2434_run0_eq (box27686_30_gram2434_run32_eq)

def box27686_30_gram2434 : Tree 12 := .close 48 0x98b69873967186217621974086b996b898b661a587a38193987382732173914390439671a3414031a6218621762132a0974086b943a761a587a390a381939873a27382732173a073914396714371a451a34154317031a621762132a0a9409740
private theorem box27686_30_gram2434_checked : box27686_30_gram2434.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2433_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2434_run (by decide +kernel)

private def box27686_30_gram2435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2433_right.bind (run row27686Orientation.signs 32 0x927197619261963176216321213063a996b898b661a592a3987391439671a341a62186217621632132a0a9409740213086b943a761a587a381939873a2738273967132717031a62176219740))).map Grid.toRows)
private def box27686_30_gram2435_run0 : Option (Grid 12) := box27686_30_gram2435_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2435_run0_eq : (box27686_30_gram2433_right.bind (run row27686Orientation.signs 32 0x927197619261963176216321213063a996b898b661a592a3987391439671a341a62186217621632132a0a9409740213086b943a761a587a381939873a2738273967132717031a62176219740)) = box27686_30_gram2435_run0 := by decide +kernel

private def box27686_30_gram2435_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2435_run0.bind (run row27686Orientation.signs 6 0x927197619261963176216321))).map Grid.toRows)
private def box27686_30_gram2435_run32 : Option (Grid 12) := box27686_30_gram2435_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2435_run32_eq : (box27686_30_gram2435_run0.bind (run row27686Orientation.signs 6 0x927197619261963176216321)) = box27686_30_gram2435_run32 := by decide +kernel

private theorem box27686_30_gram2435_run : box27686_30_gram2433_right.bind (run row27686Orientation.signs 38 0x927197619261963176216321213063a996b898b661a592a3987391439671a341a62186217621632132a0a9409740213086b943a761a587a381939873a2738273967132717031a62176219740) = box27686_30_gram2435_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x927197619261963176216321213063a996b898b661a592a3987391439671a341a62186217621632132a0a9409740213086b943a761a587a381939873a2738273967132717031a62176219740 box27686_30_gram2435_run0_eq (box27686_30_gram2435_run32_eq)

def box27686_30_gram2435 : Tree 12 := .close 38 0x927197619261963176216321213063a996b898b661a592a3987391439671a341a62186217621632132a0a9409740213086b943a761a587a381939873a2738273967132717031a62176219740
private theorem box27686_30_gram2435_checked : box27686_30_gram2435.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2433_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2435_run (by decide +kernel)

def box27686_30_gram2433 : Tree 12 := .split 76 0x61a5a273217391434031a62132a043a761a587a390a3a2732173a341a62132a0a94043a761a590a3a273a451a34154314031a62132a043a761a5a2732173a65376536352a451a341543132a0a94043a790a3a2735273a4515431403132a043a7a2736372a451a351a05170515431503132a043a7a2735371a051a3413270a940984084a743a7a675a073807375a1a4713271705175317031 3 7 (62869152204140) box27686_30_gram2434 box27686_30_gram2435
private theorem box27686_30_gram2433_checked : box27686_30_gram2433.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2432_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2433_run box27686_30_gram2433_left_eq box27686_30_gram2433_right_eq box27686_30_gram2434_checked box27686_30_gram2435_checked

private def box27686_30_gram2436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2432_right.bind (run row27686Orientation.signs 18 0x32a0984084a787a1a0515031807376536372537170513270a67587a375a1a471a3717031))).map Grid.toRows)
private def box27686_30_gram2436_run0 : Option (Grid 12) := box27686_30_gram2436_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2436_run0_eq : (box27686_30_gram2432_right.bind (run row27686Orientation.signs 18 0x32a0984084a787a1a0515031807376536372537170513270a67587a375a1a471a3717031)) = box27686_30_gram2436_run0 := by decide +kernel

private theorem box27686_30_gram2436_run : box27686_30_gram2432_right.bind (run row27686Orientation.signs 18 0x32a0984084a787a1a0515031807376536372537170513270a67587a375a1a471a3717031) = box27686_30_gram2436_run0 :=
  box27686_30_gram2436_run0_eq

private def box27686_30_gram2436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2436_run0 0 0 3 7 (62869152204140) false).map Grid.toRows)
private def box27686_30_gram2436_left : Option (Grid 12) := box27686_30_gram2436_leftRows.map Grid.ofRows
private theorem box27686_30_gram2436_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2436_run0 0 0 3 7 (62869152204140) false = box27686_30_gram2436_left := by decide +kernel

private def box27686_30_gram2436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2436_run0 0 0 3 7 (62869152204140) true).map Grid.toRows)
private def box27686_30_gram2436_right : Option (Grid 12) := box27686_30_gram2436_rightRows.map Grid.ofRows
private theorem box27686_30_gram2436_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2436_run0 0 0 3 7 (62869152204140) true = box27686_30_gram2436_right := by decide +kernel

private def box27686_30_gram2437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2436_left.bind (run row27686Orientation.signs 32 0x60828072607276916081826186b996b898b661a59671a6218621762186b961a59671a621762161a58193987382738073a621974061a587a3a2732173a6537653914390436352a3414031327043a752736372a37170313270))).map Grid.toRows)
private def box27686_30_gram2437_run0 : Option (Grid 12) := box27686_30_gram2437_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2437_run0_eq : (box27686_30_gram2436_left.bind (run row27686Orientation.signs 32 0x60828072607276916081826186b996b898b661a59671a6218621762186b961a59671a621762161a58193987382738073a621974061a587a3a2732173a6537653914390436352a3414031327043a752736372a37170313270)) = box27686_30_gram2437_run0 := by decide +kernel

private def box27686_30_gram2437_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2437_run0.bind (run row27686Orientation.signs 12 0x60828072607276916081826186b996b898b661a59671a621))).map Grid.toRows)
private def box27686_30_gram2437_run32 : Option (Grid 12) := box27686_30_gram2437_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2437_run32_eq : (box27686_30_gram2437_run0.bind (run row27686Orientation.signs 12 0x60828072607276916081826186b996b898b661a59671a621)) = box27686_30_gram2437_run32 := by decide +kernel

private theorem box27686_30_gram2437_run : box27686_30_gram2436_left.bind (run row27686Orientation.signs 44 0x60828072607276916081826186b996b898b661a59671a6218621762186b961a59671a621762161a58193987382738073a621974061a587a3a2732173a6537653914390436352a3414031327043a752736372a37170313270) = box27686_30_gram2437_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x60828072607276916081826186b996b898b661a59671a6218621762186b961a59671a621762161a58193987382738073a621974061a587a3a2732173a6537653914390436352a3414031327043a752736372a37170313270 box27686_30_gram2437_run0_eq (box27686_30_gram2437_run32_eq)

def box27686_30_gram2437 : Tree 12 := .close 44 0x60828072607276916081826186b996b898b661a59671a6218621762186b961a59671a621762161a58193987382738073a621974061a587a3a2732173a6537653914390436352a3414031327043a752736372a37170313270
private theorem box27686_30_gram2437_checked : box27686_30_gram2437.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2436_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2437_run (by decide +kernel)

private def box27686_30_gram2438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2436_right.bind (run row27686Orientation.signs 32 0x81628691826186b996b898b69671862186b996b898b661a59671a6218621762186b961a596759671a621762161a581939873a27382739571a621974032a761a587a3a2732173a6537653914390436352a3414031327043a7527363725371327170313270))).map Grid.toRows)
private def box27686_30_gram2438_run0 : Option (Grid 12) := box27686_30_gram2438_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2438_run0_eq : (box27686_30_gram2436_right.bind (run row27686Orientation.signs 32 0x81628691826186b996b898b69671862186b996b898b661a59671a6218621762186b961a596759671a621762161a581939873a27382739571a621974032a761a587a3a2732173a6537653914390436352a3414031327043a7527363725371327170313270)) = box27686_30_gram2438_run0 := by decide +kernel

private def box27686_30_gram2438_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2438_run0.bind (run row27686Orientation.signs 18 0x81628691826186b996b898b69671862186b996b898b661a59671a6218621762186b961a5))).map Grid.toRows)
private def box27686_30_gram2438_run32 : Option (Grid 12) := box27686_30_gram2438_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2438_run32_eq : (box27686_30_gram2438_run0.bind (run row27686Orientation.signs 18 0x81628691826186b996b898b69671862186b996b898b661a59671a6218621762186b961a5)) = box27686_30_gram2438_run32 := by decide +kernel

private theorem box27686_30_gram2438_run : box27686_30_gram2436_right.bind (run row27686Orientation.signs 50 0x81628691826186b996b898b69671862186b996b898b661a59671a6218621762186b961a596759671a621762161a581939873a27382739571a621974032a761a587a3a2732173a6537653914390436352a3414031327043a7527363725371327170313270) = box27686_30_gram2438_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x81628691826186b996b898b69671862186b996b898b661a59671a6218621762186b961a596759671a621762161a581939873a27382739571a621974032a761a587a3a2732173a6537653914390436352a3414031327043a7527363725371327170313270 box27686_30_gram2438_run0_eq (box27686_30_gram2438_run32_eq)

def box27686_30_gram2438 : Tree 12 := .close 50 0x81628691826186b996b898b69671862186b996b898b661a59671a6218621762186b961a596759671a621762161a581939873a27382739571a621974032a761a587a3a2732173a6537653914390436352a3414031327043a7527363725371327170313270
private theorem box27686_30_gram2438_checked : box27686_30_gram2438.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2436_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2438_run (by decide +kernel)

def box27686_30_gram2436 : Tree 12 := .split 18 0x32a0984084a787a1a0515031807376536372537170513270a67587a375a1a471a3717031 3 7 (62869152204140) box27686_30_gram2437 box27686_30_gram2438
private theorem box27686_30_gram2436_checked : box27686_30_gram2436.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2432_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2436_run box27686_30_gram2436_left_eq box27686_30_gram2436_right_eq box27686_30_gram2437_checked box27686_30_gram2438_checked

def box27686_30_gram2432 : Tree 12 := .split 13 0x5031403143a787a3507353717051a34143a787a175a1a471a341 1 7 (-84639442869885) box27686_30_gram2433 box27686_30_gram2436
theorem box27686_30_gram2432_checked : box27686_30_gram2432.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2418_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2432_run box27686_30_gram2432_left_eq box27686_30_gram2432_right_eq box27686_30_gram2433_checked box27686_30_gram2436_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
