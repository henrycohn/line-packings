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
private def box27686_29_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram773_left.bind (run row27686Orientation.signs 5 0x40313270537143717031))).map Grid.toRows)
private def box27686_29_gram774_run0 : Option (Grid 12) := box27686_29_gram774_run0Rows.map Grid.ofRows
private theorem box27686_29_gram774_run0_eq : (box27686_29_gram773_left.bind (run row27686Orientation.signs 5 0x40313270537143717031)) = box27686_29_gram774_run0 := by decide +kernel

private theorem box27686_29_gram774_run : box27686_29_gram773_left.bind (run row27686Orientation.signs 5 0x40313270537143717031) = box27686_29_gram774_run0 :=
  box27686_29_gram774_run0_eq

private def box27686_29_gram774_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram774_run0 0 0 1 10 (130234901195555) false).map Grid.toRows)
private def box27686_29_gram774_left : Option (Grid 12) := box27686_29_gram774_leftRows.map Grid.ofRows
private theorem box27686_29_gram774_left_eq : splitChild? row27686Orientation.signs box27686_29_gram774_run0 0 0 1 10 (130234901195555) false = box27686_29_gram774_left := by decide +kernel

private def box27686_29_gram774_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram774_run0 0 0 1 10 (130234901195555) true).map Grid.toRows)
private def box27686_29_gram774_right : Option (Grid 12) := box27686_29_gram774_rightRows.map Grid.ofRows
private theorem box27686_29_gram774_right_eq : splitChild? row27686Orientation.signs box27686_29_gram774_run0 0 0 1 10 (130234901195555) true = box27686_29_gram774_right := by decide +kernel

private def box27686_29_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram774_left.bind (run row27686Orientation.signs 27 0xa940984063208493807360528471a051984087a384935273807350739853857184715371a34184a787a3954387a175a154a1a471a371))).map Grid.toRows)
private def box27686_29_gram775_run0 : Option (Grid 12) := box27686_29_gram775_run0Rows.map Grid.ofRows
private theorem box27686_29_gram775_run0_eq : (box27686_29_gram774_left.bind (run row27686Orientation.signs 27 0xa940984063208493807360528471a051984087a384935273807350739853857184715371a34184a787a3954387a175a154a1a471a371)) = box27686_29_gram775_run0 := by decide +kernel

private theorem box27686_29_gram775_run : box27686_29_gram774_left.bind (run row27686Orientation.signs 27 0xa940984063208493807360528471a051984087a384935273807350739853857184715371a34184a787a3954387a175a154a1a471a371) = box27686_29_gram775_run0 :=
  box27686_29_gram775_run0_eq

private def box27686_29_gram775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram775_run0 0 0 3 7 (-7985284099849) false).map Grid.toRows)
private def box27686_29_gram775_left : Option (Grid 12) := box27686_29_gram775_leftRows.map Grid.ofRows
private theorem box27686_29_gram775_left_eq : splitChild? row27686Orientation.signs box27686_29_gram775_run0 0 0 3 7 (-7985284099849) false = box27686_29_gram775_left := by decide +kernel

private def box27686_29_gram775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram775_run0 0 0 3 7 (-7985284099849) true).map Grid.toRows)
private def box27686_29_gram775_right : Option (Grid 12) := box27686_29_gram775_rightRows.map Grid.ofRows
private theorem box27686_29_gram775_right_eq : splitChild? row27686Orientation.signs box27686_29_gram775_run0 0 0 3 7 (-7985284099849) true = box27686_29_gram775_right := by decide +kernel

private def box27686_29_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram775_left.bind (run row27686Orientation.signs 32 0xa67581737653763296a184716371874161a5a67598738173a65363528741a940974052738173874197314031327097a387a390a38493a983a0739143a371537143717031))).map Grid.toRows)
private def box27686_29_gram776_run0 : Option (Grid 12) := box27686_29_gram776_run0Rows.map Grid.ofRows
private theorem box27686_29_gram776_run0_eq : (box27686_29_gram775_left.bind (run row27686Orientation.signs 32 0xa67581737653763296a184716371874161a5a67598738173a65363528741a940974052738173874197314031327097a387a390a38493a983a0739143a371537143717031)) = box27686_29_gram776_run0 := by decide +kernel

private def box27686_29_gram776_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram776_run0.bind (run row27686Orientation.signs 2 0xa6758173))).map Grid.toRows)
private def box27686_29_gram776_run32 : Option (Grid 12) := box27686_29_gram776_run32Rows.map Grid.ofRows
private theorem box27686_29_gram776_run32_eq : (box27686_29_gram776_run0.bind (run row27686Orientation.signs 2 0xa6758173)) = box27686_29_gram776_run32 := by decide +kernel

private theorem box27686_29_gram776_run : box27686_29_gram775_left.bind (run row27686Orientation.signs 34 0xa67581737653763296a184716371874161a5a67598738173a65363528741a940974052738173874197314031327097a387a390a38493a983a0739143a371537143717031) = box27686_29_gram776_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xa67581737653763296a184716371874161a5a67598738173a65363528741a940974052738173874197314031327097a387a390a38493a983a0739143a371537143717031 box27686_29_gram776_run0_eq (box27686_29_gram776_run32_eq)

private def box27686_29_gram776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram776_run32 0 0 1 7 (-91202914284632) false).map Grid.toRows)
private def box27686_29_gram776_left : Option (Grid 12) := box27686_29_gram776_leftRows.map Grid.ofRows
private theorem box27686_29_gram776_left_eq : splitChild? row27686Orientation.signs box27686_29_gram776_run32 0 0 1 7 (-91202914284632) false = box27686_29_gram776_left := by decide +kernel

private def box27686_29_gram776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram776_run32 0 0 1 7 (-91202914284632) true).map Grid.toRows)
private def box27686_29_gram776_right : Option (Grid 12) := box27686_29_gram776_rightRows.map Grid.ofRows
private theorem box27686_29_gram776_right_eq : splitChild? row27686Orientation.signs box27686_29_gram776_run32 0 0 1 7 (-91202914284632) true = box27686_29_gram776_right := by decide +kernel

private def box27686_29_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram776_left.bind (run row27686Orientation.signs 32 0x98b696a5a685957498a395a397838573a653635286213270a940984086b987a396a382a380a38493a983a273827381732173a07384715471a37163715371437187417031))).map Grid.toRows)
private def box27686_29_gram777_run0 : Option (Grid 12) := box27686_29_gram777_run0Rows.map Grid.ofRows
private theorem box27686_29_gram777_run0_eq : (box27686_29_gram776_left.bind (run row27686Orientation.signs 32 0x98b696a5a685957498a395a397838573a653635286213270a940984086b987a396a382a380a38493a983a273827381732173a07384715471a37163715371437187417031)) = box27686_29_gram777_run0 := by decide +kernel

private def box27686_29_gram777_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram777_run0.bind (run row27686Orientation.signs 2 0x98b696a5))).map Grid.toRows)
private def box27686_29_gram777_run32 : Option (Grid 12) := box27686_29_gram777_run32Rows.map Grid.ofRows
private theorem box27686_29_gram777_run32_eq : (box27686_29_gram777_run0.bind (run row27686Orientation.signs 2 0x98b696a5)) = box27686_29_gram777_run32 := by decide +kernel

private theorem box27686_29_gram777_run : box27686_29_gram776_left.bind (run row27686Orientation.signs 34 0x98b696a5a685957498a395a397838573a653635286213270a940984086b987a396a382a380a38493a983a273827381732173a07384715471a37163715371437187417031) = box27686_29_gram777_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x98b696a5a685957498a395a397838573a653635286213270a940984086b987a396a382a380a38493a983a273827381732173a07384715471a37163715371437187417031 box27686_29_gram777_run0_eq (box27686_29_gram777_run32_eq)

def box27686_29_gram777 : Tree 12 := .close 34 0x98b696a5a685957498a395a397838573a653635286213270a940984086b987a396a382a380a38493a983a273827381732173a07384715471a37163715371437187417031
private theorem box27686_29_gram777_checked : box27686_29_gram777.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram776_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram777_run (by decide +kernel)

private def box27686_29_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram776_right.bind (run row27686Orientation.signs 32 0x409898b696a5957498a39783987395738073a65363528471547153718041403186213270a94086b961a597a387a396a382a38493a983a2738273527381732173a073a653635275a19671a4718471a37163715371437187417031))).map Grid.toRows)
private def box27686_29_gram778_run0 : Option (Grid 12) := box27686_29_gram778_run0Rows.map Grid.ofRows
private theorem box27686_29_gram778_run0_eq : (box27686_29_gram776_right.bind (run row27686Orientation.signs 32 0x409898b696a5957498a39783987395738073a65363528471547153718041403186213270a94086b961a597a387a396a382a38493a983a2738273527381732173a073a653635275a19671a4718471a37163715371437187417031)) = box27686_29_gram778_run0 := by decide +kernel

private def box27686_29_gram778_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram778_run0.bind (run row27686Orientation.signs 13 0x409898b696a5957498a39783987395738073a653635284715471))).map Grid.toRows)
private def box27686_29_gram778_run32 : Option (Grid 12) := box27686_29_gram778_run32Rows.map Grid.ofRows
private theorem box27686_29_gram778_run32_eq : (box27686_29_gram778_run0.bind (run row27686Orientation.signs 13 0x409898b696a5957498a39783987395738073a653635284715471)) = box27686_29_gram778_run32 := by decide +kernel

private theorem box27686_29_gram778_run : box27686_29_gram776_right.bind (run row27686Orientation.signs 45 0x409898b696a5957498a39783987395738073a65363528471547153718041403186213270a94086b961a597a387a396a382a38493a983a2738273527381732173a073a653635275a19671a4718471a37163715371437187417031) = box27686_29_gram778_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x409898b696a5957498a39783987395738073a65363528471547153718041403186213270a94086b961a597a387a396a382a38493a983a2738273527381732173a073a653635275a19671a4718471a37163715371437187417031 box27686_29_gram778_run0_eq (box27686_29_gram778_run32_eq)

def box27686_29_gram778 : Tree 12 := .close 45 0x409898b696a5957498a39783987395738073a65363528471547153718041403186213270a94086b961a597a387a396a382a38493a983a2738273527381732173a073a653635275a19671a4718471a37163715371437187417031
private theorem box27686_29_gram778_checked : box27686_29_gram778.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram776_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram778_run (by decide +kernel)

def box27686_29_gram776 : Tree 12 := .split 34 0xa67581737653763296a184716371874161a5a67598738173a65363528741a940974052738173874197314031327097a387a390a38493a983a0739143a371537143717031 1 7 (-91202914284632) box27686_29_gram777 box27686_29_gram778
private theorem box27686_29_gram776_checked : box27686_29_gram776.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram775_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram776_run box27686_29_gram776_left_eq box27686_29_gram776_right_eq box27686_29_gram777_checked box27686_29_gram778_checked

private def box27686_29_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram775_right.bind (run row27686Orientation.signs 32 0x529696a5a693956296b8862186b996b8967186b9827381737692967196b8769263718741862196b861a59873957382738173a653635284718741862192a0a940974061a5917492a39783a2738273527381732173a653635287414031327097a387a390a38493a9835273a073a371437170313270))).map Grid.toRows)
private def box27686_29_gram779_run0 : Option (Grid 12) := box27686_29_gram779_run0Rows.map Grid.ofRows
private theorem box27686_29_gram779_run0_eq : (box27686_29_gram775_right.bind (run row27686Orientation.signs 32 0x529696a5a693956296b8862186b996b8967186b9827381737692967196b8769263718741862196b861a59873957382738173a653635284718741862192a0a940974061a5917492a39783a2738273527381732173a653635287414031327097a387a390a38493a9835273a073a371437170313270)) = box27686_29_gram779_run0 := by decide +kernel

private def box27686_29_gram779_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram779_run0.bind (run row27686Orientation.signs 26 0x529696a5a693956296b8862186b996b8967186b9827381737692967196b8769263718741862196b861a59873957382738173a653))).map Grid.toRows)
private def box27686_29_gram779_run32 : Option (Grid 12) := box27686_29_gram779_run32Rows.map Grid.ofRows
private theorem box27686_29_gram779_run32_eq : (box27686_29_gram779_run0.bind (run row27686Orientation.signs 26 0x529696a5a693956296b8862186b996b8967186b9827381737692967196b8769263718741862196b861a59873957382738173a653)) = box27686_29_gram779_run32 := by decide +kernel

private theorem box27686_29_gram779_run : box27686_29_gram775_right.bind (run row27686Orientation.signs 58 0x529696a5a693956296b8862186b996b8967186b9827381737692967196b8769263718741862196b861a59873957382738173a653635284718741862192a0a940974061a5917492a39783a2738273527381732173a653635287414031327097a387a390a38493a9835273a073a371437170313270) = box27686_29_gram779_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x529696a5a693956296b8862186b996b8967186b9827381737692967196b8769263718741862196b861a59873957382738173a653635284718741862192a0a940974061a5917492a39783a2738273527381732173a653635287414031327097a387a390a38493a9835273a073a371437170313270 box27686_29_gram779_run0_eq (box27686_29_gram779_run32_eq)

def box27686_29_gram779 : Tree 12 := .close 58 0x529696a5a693956296b8862186b996b8967186b9827381737692967196b8769263718741862196b861a59873957382738173a653635284718741862192a0a940974061a5917492a39783a2738273527381732173a653635287414031327097a387a390a38493a9835273a073a371437170313270
private theorem box27686_29_gram779_checked : box27686_29_gram779.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram775_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram779_run (by decide +kernel)

def box27686_29_gram775 : Tree 12 := .split 27 0xa940984063208493807360528471a051984087a384935273807350739853857184715371a34184a787a3954387a175a154a1a471a371 3 7 (-7985284099849) box27686_29_gram776 box27686_29_gram779
private theorem box27686_29_gram775_checked : box27686_29_gram775.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram774_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram775_run box27686_29_gram775_left_eq box27686_29_gram775_right_eq box27686_29_gram776_checked box27686_29_gram779_checked

private def box27686_29_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram774_right.bind (run row27686Orientation.signs 13 0x6320605284a787a3527350739853954387a175a154a1a471a371))).map Grid.toRows)
private def box27686_29_gram780_run0 : Option (Grid 12) := box27686_29_gram780_run0Rows.map Grid.ofRows
private theorem box27686_29_gram780_run0_eq : (box27686_29_gram774_right.bind (run row27686Orientation.signs 13 0x6320605284a787a3527350739853954387a175a154a1a471a371)) = box27686_29_gram780_run0 := by decide +kernel

private theorem box27686_29_gram780_run : box27686_29_gram774_right.bind (run row27686Orientation.signs 13 0x6320605284a787a3527350739853954387a175a154a1a471a371) = box27686_29_gram780_run0 :=
  box27686_29_gram780_run0_eq

private def box27686_29_gram780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram780_run0 0 0 3 7 (-7985284099849) false).map Grid.toRows)
private def box27686_29_gram780_left : Option (Grid 12) := box27686_29_gram780_leftRows.map Grid.ofRows
private theorem box27686_29_gram780_left_eq : splitChild? row27686Orientation.signs box27686_29_gram780_run0 0 0 3 7 (-7985284099849) false = box27686_29_gram780_left := by decide +kernel

private def box27686_29_gram780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram780_run0 0 0 3 7 (-7985284099849) true).map Grid.toRows)
private def box27686_29_gram780_right : Option (Grid 12) := box27686_29_gram780_rightRows.map Grid.ofRows
private theorem box27686_29_gram780_right_eq : splitChild? row27686Orientation.signs box27686_29_gram780_run0 0 0 3 7 (-7985284099849) true = box27686_29_gram780_right := by decide +kernel

private def box27686_29_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram780_left.bind (run row27686Orientation.signs 22 0x984084937632a94098408493807363528471a05140313270984087a375a38493527380735371437170313270))).map Grid.toRows)
private def box27686_29_gram781_run0 : Option (Grid 12) := box27686_29_gram781_run0Rows.map Grid.ofRows
private theorem box27686_29_gram781_run0_eq : (box27686_29_gram780_left.bind (run row27686Orientation.signs 22 0x984084937632a94098408493807363528471a05140313270984087a375a38493527380735371437170313270)) = box27686_29_gram781_run0 := by decide +kernel

private theorem box27686_29_gram781_run : box27686_29_gram780_left.bind (run row27686Orientation.signs 22 0x984084937632a94098408493807363528471a05140313270984087a375a38493527380735371437170313270) = box27686_29_gram781_run0 :=
  box27686_29_gram781_run0_eq

private def box27686_29_gram781_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram781_run0 0 0 1 7 (-91202914284632) false).map Grid.toRows)
private def box27686_29_gram781_left : Option (Grid 12) := box27686_29_gram781_leftRows.map Grid.ofRows
private theorem box27686_29_gram781_left_eq : splitChild? row27686Orientation.signs box27686_29_gram781_run0 0 0 1 7 (-91202914284632) false = box27686_29_gram781_left := by decide +kernel

private def box27686_29_gram781_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram781_run0 0 0 1 7 (-91202914284632) true).map Grid.toRows)
private def box27686_29_gram781_right : Option (Grid 12) := box27686_29_gram781_rightRows.map Grid.ofRows
private theorem box27686_29_gram781_right_eq : splitChild? row27686Orientation.signs box27686_29_gram781_run0 0 0 1 7 (-91202914284632) true = box27686_29_gram781_right := by decide +kernel

private def box27686_29_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram781_left.bind (run row27686Orientation.signs 32 0x63b8b39898b69873967376926352763253718621632192a0a940974086b961a596a375a392a39873a2738273527381732173a653635296715371874140313270a940974061a5a67597a387a375a390a38493a9835273a073a6537653914375a1a4718471a3716371537143717031))).map Grid.toRows)
private def box27686_29_gram782_run0 : Option (Grid 12) := box27686_29_gram782_run0Rows.map Grid.ofRows
private theorem box27686_29_gram782_run0_eq : (box27686_29_gram781_left.bind (run row27686Orientation.signs 32 0x63b8b39898b69873967376926352763253718621632192a0a940974086b961a596a375a392a39873a2738273527381732173a653635296715371874140313270a940974061a5a67597a387a375a390a38493a9835273a073a6537653914375a1a4718471a3716371537143717031)) = box27686_29_gram782_run0 := by decide +kernel

private def box27686_29_gram782_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram782_run0.bind (run row27686Orientation.signs 23 0x63b8b39898b69873967376926352763253718621632192a0a940974086b961a596a375a392a39873a27382735273))).map Grid.toRows)
private def box27686_29_gram782_run32 : Option (Grid 12) := box27686_29_gram782_run32Rows.map Grid.ofRows
private theorem box27686_29_gram782_run32_eq : (box27686_29_gram782_run0.bind (run row27686Orientation.signs 23 0x63b8b39898b69873967376926352763253718621632192a0a940974086b961a596a375a392a39873a27382735273)) = box27686_29_gram782_run32 := by decide +kernel

private theorem box27686_29_gram782_run : box27686_29_gram781_left.bind (run row27686Orientation.signs 55 0x63b8b39898b69873967376926352763253718621632192a0a940974086b961a596a375a392a39873a2738273527381732173a653635296715371874140313270a940974061a5a67597a387a375a390a38493a9835273a073a6537653914375a1a4718471a3716371537143717031) = box27686_29_gram782_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x63b8b39898b69873967376926352763253718621632192a0a940974086b961a596a375a392a39873a2738273527381732173a653635296715371874140313270a940974061a5a67597a387a375a390a38493a9835273a073a6537653914375a1a4718471a3716371537143717031 box27686_29_gram782_run0_eq (box27686_29_gram782_run32_eq)

def box27686_29_gram782 : Tree 12 := .close 55 0x63b8b39898b69873967376926352763253718621632192a0a940974086b961a596a375a392a39873a2738273527381732173a653635296715371874140313270a940974061a5a67597a387a375a390a38493a9835273a073a6537653914375a1a4718471a3716371537143717031
private theorem box27686_29_gram782_checked : box27686_29_gram782.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram781_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram782_run (by decide +kernel)

private def box27686_29_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram781_right.bind (run row27686Orientation.signs 32 0x60546493968363526052862186b996b8529661a592a3987396736352763264a1967195715031a621862176216321a9409740914064a561a590a3a2738273527381732173a073a6537653635253714031327097a387a375a3a9835273914375a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_29_gram783_run0 : Option (Grid 12) := box27686_29_gram783_run0Rows.map Grid.ofRows
private theorem box27686_29_gram783_run0_eq : (box27686_29_gram781_right.bind (run row27686Orientation.signs 32 0x60546493968363526052862186b996b8529661a592a3987396736352763264a1967195715031a621862176216321a9409740914064a561a590a3a2738273527381732173a073a6537653635253714031327097a387a375a3a9835273914375a1a4715471a3716371537143717031)) = box27686_29_gram783_run0 := by decide +kernel

private def box27686_29_gram783_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram783_run0.bind (run row27686Orientation.signs 23 0x60546493968363526052862186b996b8529661a592a3987396736352763264a1967195715031a621862176216321))).map Grid.toRows)
private def box27686_29_gram783_run32 : Option (Grid 12) := box27686_29_gram783_run32Rows.map Grid.ofRows
private theorem box27686_29_gram783_run32_eq : (box27686_29_gram783_run0.bind (run row27686Orientation.signs 23 0x60546493968363526052862186b996b8529661a592a3987396736352763264a1967195715031a621862176216321)) = box27686_29_gram783_run32 := by decide +kernel

private theorem box27686_29_gram783_run : box27686_29_gram781_right.bind (run row27686Orientation.signs 55 0x60546493968363526052862186b996b8529661a592a3987396736352763264a1967195715031a621862176216321a9409740914064a561a590a3a2738273527381732173a073a6537653635253714031327097a387a375a3a9835273914375a1a4715471a3716371537143717031) = box27686_29_gram783_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x60546493968363526052862186b996b8529661a592a3987396736352763264a1967195715031a621862176216321a9409740914064a561a590a3a2738273527381732173a073a6537653635253714031327097a387a375a3a9835273914375a1a4715471a3716371537143717031 box27686_29_gram783_run0_eq (box27686_29_gram783_run32_eq)

def box27686_29_gram783 : Tree 12 := .close 55 0x60546493968363526052862186b996b8529661a592a3987396736352763264a1967195715031a621862176216321a9409740914064a561a590a3a2738273527381732173a073a6537653635253714031327097a387a375a3a9835273914375a1a4715471a3716371537143717031
private theorem box27686_29_gram783_checked : box27686_29_gram783.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram781_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram783_run (by decide +kernel)

def box27686_29_gram781 : Tree 12 := .split 22 0x984084937632a94098408493807363528471a05140313270984087a375a38493527380735371437170313270 1 7 (-91202914284632) box27686_29_gram782 box27686_29_gram783
private theorem box27686_29_gram781_checked : box27686_29_gram781.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram780_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram781_run box27686_29_gram781_left_eq box27686_29_gram781_right_eq box27686_29_gram782_checked box27686_29_gram783_checked

private def box27686_29_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram780_right.bind (run row27686Orientation.signs 13 0xa94098408493527380738471a0514031327087a3a37143717031))).map Grid.toRows)
private def box27686_29_gram784_run0 : Option (Grid 12) := box27686_29_gram784_run0Rows.map Grid.ofRows
private theorem box27686_29_gram784_run0_eq : (box27686_29_gram780_right.bind (run row27686Orientation.signs 13 0xa94098408493527380738471a0514031327087a3a37143717031)) = box27686_29_gram784_run0 := by decide +kernel

private theorem box27686_29_gram784_run : box27686_29_gram780_right.bind (run row27686Orientation.signs 13 0xa94098408493527380738471a0514031327087a3a37143717031) = box27686_29_gram784_run0 :=
  box27686_29_gram784_run0_eq

private def box27686_29_gram784_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram784_run0 0 0 1 7 (-91202914284632) false).map Grid.toRows)
private def box27686_29_gram784_left : Option (Grid 12) := box27686_29_gram784_leftRows.map Grid.ofRows
private theorem box27686_29_gram784_left_eq : splitChild? row27686Orientation.signs box27686_29_gram784_run0 0 0 1 7 (-91202914284632) false = box27686_29_gram784_left := by decide +kernel

private def box27686_29_gram784_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram784_run0 0 0 1 7 (-91202914284632) true).map Grid.toRows)
private def box27686_29_gram784_right : Option (Grid 12) := box27686_29_gram784_rightRows.map Grid.ofRows
private theorem box27686_29_gram784_right_eq : splitChild? row27686Orientation.signs box27686_29_gram784_run0 0 0 1 7 (-91202914284632) true = box27686_29_gram784_right := by decide +kernel

private def box27686_29_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram784_left.bind (run row27686Orientation.signs 32 0x95b6b5869683b5739573b7926352857153718621632192a0974086b9b39861a596a375a392a387939873a2738273527381732173a653635296715371874140313270a940974061a5a675b79497a387a390a38493a9835273a073a65376539143635275a1a3716371537143717031))).map Grid.toRows)
private def box27686_29_gram785_run0 : Option (Grid 12) := box27686_29_gram785_run0Rows.map Grid.ofRows
private theorem box27686_29_gram785_run0_eq : (box27686_29_gram784_left.bind (run row27686Orientation.signs 32 0x95b6b5869683b5739573b7926352857153718621632192a0974086b9b39861a596a375a392a387939873a2738273527381732173a653635296715371874140313270a940974061a5a675b79497a387a390a38493a9835273a073a65376539143635275a1a3716371537143717031)) = box27686_29_gram785_run0 := by decide +kernel

private def box27686_29_gram785_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram785_run0.bind (run row27686Orientation.signs 23 0x95b6b5869683b5739573b7926352857153718621632192a0974086b9b39861a596a375a392a387939873a2738273))).map Grid.toRows)
private def box27686_29_gram785_run32 : Option (Grid 12) := box27686_29_gram785_run32Rows.map Grid.ofRows
private theorem box27686_29_gram785_run32_eq : (box27686_29_gram785_run0.bind (run row27686Orientation.signs 23 0x95b6b5869683b5739573b7926352857153718621632192a0974086b9b39861a596a375a392a387939873a2738273)) = box27686_29_gram785_run32 := by decide +kernel

private theorem box27686_29_gram785_run : box27686_29_gram784_left.bind (run row27686Orientation.signs 55 0x95b6b5869683b5739573b7926352857153718621632192a0974086b9b39861a596a375a392a387939873a2738273527381732173a653635296715371874140313270a940974061a5a675b79497a387a390a38493a9835273a073a65376539143635275a1a3716371537143717031) = box27686_29_gram785_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x95b6b5869683b5739573b7926352857153718621632192a0974086b9b39861a596a375a392a387939873a2738273527381732173a653635296715371874140313270a940974061a5a675b79497a387a390a38493a9835273a073a65376539143635275a1a3716371537143717031 box27686_29_gram785_run0_eq (box27686_29_gram785_run32_eq)

def box27686_29_gram785 : Tree 12 := .close 55 0x95b6b5869683b5739573b7926352857153718621632192a0974086b9b39861a596a375a392a387939873a2738273527381732173a653635296715371874140313270a940974061a5a675b79497a387a390a38493a9835273a073a65376539143635275a1a3716371537143717031
private theorem box27686_29_gram785_checked : box27686_29_gram785.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram784_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram785_run (by decide +kernel)

private def box27686_29_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram784_right.bind (run row27686Orientation.signs 32 0x63b8b39898b69873967363527632862176216321974086b961a596a398738273527381732173a653635282a19671537140313270a940974061a5a67597a387a375a390a3a983a27352732173a073a65376539143635287a175a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_29_gram786_run0 : Option (Grid 12) := box27686_29_gram786_run0Rows.map Grid.ofRows
private theorem box27686_29_gram786_run0_eq : (box27686_29_gram784_right.bind (run row27686Orientation.signs 32 0x63b8b39898b69873967363527632862176216321974086b961a596a398738273527381732173a653635282a19671537140313270a940974061a5a67597a387a375a390a3a983a27352732173a073a65376539143635287a175a1a471a3716371537143717031)) = box27686_29_gram786_run0 := by decide +kernel

private def box27686_29_gram786_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram786_run0.bind (run row27686Orientation.signs 19 0x63b8b39898b69873967363527632862176216321974086b961a596a398738273527381732173))).map Grid.toRows)
private def box27686_29_gram786_run32 : Option (Grid 12) := box27686_29_gram786_run32Rows.map Grid.ofRows
private theorem box27686_29_gram786_run32_eq : (box27686_29_gram786_run0.bind (run row27686Orientation.signs 19 0x63b8b39898b69873967363527632862176216321974086b961a596a398738273527381732173)) = box27686_29_gram786_run32 := by decide +kernel

private theorem box27686_29_gram786_run : box27686_29_gram784_right.bind (run row27686Orientation.signs 51 0x63b8b39898b69873967363527632862176216321974086b961a596a398738273527381732173a653635282a19671537140313270a940974061a5a67597a387a375a390a3a983a27352732173a073a65376539143635287a175a1a471a3716371537143717031) = box27686_29_gram786_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x63b8b39898b69873967363527632862176216321974086b961a596a398738273527381732173a653635282a19671537140313270a940974061a5a67597a387a375a390a3a983a27352732173a073a65376539143635287a175a1a471a3716371537143717031 box27686_29_gram786_run0_eq (box27686_29_gram786_run32_eq)

def box27686_29_gram786 : Tree 12 := .close 51 0x63b8b39898b69873967363527632862176216321974086b961a596a398738273527381732173a653635282a19671537140313270a940974061a5a67597a387a375a390a3a983a27352732173a073a65376539143635287a175a1a471a3716371537143717031
private theorem box27686_29_gram786_checked : box27686_29_gram786.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram784_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram786_run (by decide +kernel)

def box27686_29_gram784 : Tree 12 := .split 13 0xa94098408493527380738471a0514031327087a3a37143717031 1 7 (-91202914284632) box27686_29_gram785 box27686_29_gram786
private theorem box27686_29_gram784_checked : box27686_29_gram784.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram780_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram784_run box27686_29_gram784_left_eq box27686_29_gram784_right_eq box27686_29_gram785_checked box27686_29_gram786_checked

def box27686_29_gram780 : Tree 12 := .split 13 0x6320605284a787a3527350739853954387a175a154a1a471a371 3 7 (-7985284099849) box27686_29_gram781 box27686_29_gram784
private theorem box27686_29_gram780_checked : box27686_29_gram780.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram774_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram780_run box27686_29_gram780_left_eq box27686_29_gram780_right_eq box27686_29_gram781_checked box27686_29_gram784_checked

def box27686_29_gram774 : Tree 12 := .split 5 0x40313270537143717031 1 10 (130234901195555) box27686_29_gram775 box27686_29_gram780
theorem box27686_29_gram774_checked : box27686_29_gram774.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram773_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram774_run box27686_29_gram774_left_eq box27686_29_gram774_right_eq box27686_29_gram775_checked box27686_29_gram780_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
