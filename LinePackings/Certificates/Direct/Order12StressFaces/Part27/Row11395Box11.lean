module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11395 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11395_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11395Pattern row11395Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box11395_11_start : Option (Grid 12) := box11395_11_startRows.map Grid.ofRows
private theorem box11395_11_start_eq : (some (angleStart row11395Pattern row11395Cuts (207851678114774, 208221114021707))) = box11395_11_start := by decide +kernel

private def box11395_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_11_start.bind (run row11395Orientation.signs 7 0x708181434381a184425381436372))).map Grid.toRows)
private def box11395_11_gram0_run0 : Option (Grid 12) := box11395_11_gram0_run0Rows.map Grid.ofRows
private theorem box11395_11_gram0_run0_eq : (box11395_11_start.bind (run row11395Orientation.signs 7 0x708181434381a184425381436372)) = box11395_11_gram0_run0 := by decide +kernel

private theorem box11395_11_gram0_run : box11395_11_start.bind (run row11395Orientation.signs 7 0x708181434381a184425381436372) = box11395_11_gram0_run0 :=
  box11395_11_gram0_run0_eq

private def box11395_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram0_run0 0 0 3 6 (66989040883791) false).map Grid.toRows)
private def box11395_11_gram0_left : Option (Grid 12) := box11395_11_gram0_leftRows.map Grid.ofRows
private theorem box11395_11_gram0_left_eq : splitChild? row11395Orientation.signs box11395_11_gram0_run0 0 0 3 6 (66989040883791) false = box11395_11_gram0_left := by decide +kernel

private def box11395_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram0_run0 0 0 3 6 (66989040883791) true).map Grid.toRows)
private def box11395_11_gram0_right : Option (Grid 12) := box11395_11_gram0_rightRows.map Grid.ofRows
private theorem box11395_11_gram0_right_eq : splitChild? row11395Orientation.signs box11395_11_gram0_run0 0 0 3 6 (66989040883791) true = box11395_11_gram0_right := by decide +kernel

private theorem box11395_11_gram1_run : box11395_11_gram0_left.bind (run row11395Orientation.signs 0 0x0) = box11395_11_gram0_left :=
  run_from_zero row11395Orientation.signs 0 box11395_11_gram0_left

private def box11395_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram0_left 0 0 3 6 (-3626995685167) false).map Grid.toRows)
private def box11395_11_gram1_left : Option (Grid 12) := box11395_11_gram1_leftRows.map Grid.ofRows
private theorem box11395_11_gram1_left_eq : splitChild? row11395Orientation.signs box11395_11_gram0_left 0 0 3 6 (-3626995685167) false = box11395_11_gram1_left := by decide +kernel

private def box11395_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram0_left 0 0 3 6 (-3626995685167) true).map Grid.toRows)
private def box11395_11_gram1_right : Option (Grid 12) := box11395_11_gram1_rightRows.map Grid.ofRows
private theorem box11395_11_gram1_right_eq : splitChild? row11395Orientation.signs box11395_11_gram0_left 0 0 3 6 (-3626995685167) true = box11395_11_gram1_right := by decide +kernel

private def box11395_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_11_gram1_left.bind (run row11395Orientation.signs 3 0x327661737653))).map Grid.toRows)
private def box11395_11_gram2_run0 : Option (Grid 12) := box11395_11_gram2_run0Rows.map Grid.ofRows
private theorem box11395_11_gram2_run0_eq : (box11395_11_gram1_left.bind (run row11395Orientation.signs 3 0x327661737653)) = box11395_11_gram2_run0 := by decide +kernel

private theorem box11395_11_gram2_run : box11395_11_gram1_left.bind (run row11395Orientation.signs 3 0x327661737653) = box11395_11_gram2_run0 :=
  box11395_11_gram2_run0_eq

private def box11395_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram2_run0 0 0 2 3 (61379316150313) false).map Grid.toRows)
private def box11395_11_gram2_left : Option (Grid 12) := box11395_11_gram2_leftRows.map Grid.ofRows
private theorem box11395_11_gram2_left_eq : splitChild? row11395Orientation.signs box11395_11_gram2_run0 0 0 2 3 (61379316150313) false = box11395_11_gram2_left := by decide +kernel

private def box11395_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram2_run0 0 0 2 3 (61379316150313) true).map Grid.toRows)
private def box11395_11_gram2_right : Option (Grid 12) := box11395_11_gram2_rightRows.map Grid.ofRows
private theorem box11395_11_gram2_right_eq : splitChild? row11395Orientation.signs box11395_11_gram2_run0 0 0 2 3 (61379316150313) true = box11395_11_gram2_right := by decide +kernel

private def box11395_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_11_gram2_left.bind (run row11395Orientation.signs 25 0x4031b263b37243818170b2638143a582b372a3726372a1726172703243818170a27672857653825364526532703282712130))).map Grid.toRows)
private def box11395_11_gram3_run0 : Option (Grid 12) := box11395_11_gram3_run0Rows.map Grid.ofRows
private theorem box11395_11_gram3_run0_eq : (box11395_11_gram2_left.bind (run row11395Orientation.signs 25 0x4031b263b37243818170b2638143a582b372a3726372a1726172703243818170a27672857653825364526532703282712130)) = box11395_11_gram3_run0 := by decide +kernel

private theorem box11395_11_gram3_run : box11395_11_gram2_left.bind (run row11395Orientation.signs 25 0x4031b263b37243818170b2638143a582b372a3726372a1726172703243818170a27672857653825364526532703282712130) = box11395_11_gram3_run0 :=
  box11395_11_gram3_run0_eq

private def box11395_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram3_run0 0 0 3 6 (-36373431030873) false).map Grid.toRows)
private def box11395_11_gram3_left : Option (Grid 12) := box11395_11_gram3_leftRows.map Grid.ofRows
private theorem box11395_11_gram3_left_eq : splitChild? row11395Orientation.signs box11395_11_gram3_run0 0 0 3 6 (-36373431030873) false = box11395_11_gram3_left := by decide +kernel

private def box11395_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram3_run0 0 0 3 6 (-36373431030873) true).map Grid.toRows)
private def box11395_11_gram3_right : Option (Grid 12) := box11395_11_gram3_rightRows.map Grid.ofRows
private theorem box11395_11_gram3_right_eq : splitChild? row11395Orientation.signs box11395_11_gram3_run0 0 0 3 6 (-36373431030873) true = box11395_11_gram3_right := by decide +kernel

private def box11395_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_11_gram3_left.bind (run row11395Orientation.signs 23 0x602121602130321061a771a6216376536532613260323261603163212130321061a721a7a276a176765365326132))).map Grid.toRows)
private def box11395_11_gram4_run0 : Option (Grid 12) := box11395_11_gram4_run0Rows.map Grid.ofRows
private theorem box11395_11_gram4_run0_eq : (box11395_11_gram3_left.bind (run row11395Orientation.signs 23 0x602121602130321061a771a6216376536532613260323261603163212130321061a721a7a276a176765365326132)) = box11395_11_gram4_run0 := by decide +kernel

private theorem box11395_11_gram4_run : box11395_11_gram3_left.bind (run row11395Orientation.signs 23 0x602121602130321061a771a6216376536532613260323261603163212130321061a721a7a276a176765365326132) = box11395_11_gram4_run0 :=
  box11395_11_gram4_run0_eq

def box11395_11_gram4 : Tree 12 := .close 23 0x602121602130321061a771a6216376536532613260323261603163212130321061a721a7a276a176765365326132
private theorem box11395_11_gram4_checked : box11395_11_gram4.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box11395_11_gram4_run (by decide +kernel)

private def box11395_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_11_gram3_right.bind (run row11395Orientation.signs 15 0xa365a583a365a583a365a583a365a583a365a583a365a583a27676536532))).map Grid.toRows)
private def box11395_11_gram5_run0 : Option (Grid 12) := box11395_11_gram5_run0Rows.map Grid.ofRows
private theorem box11395_11_gram5_run0_eq : (box11395_11_gram3_right.bind (run row11395Orientation.signs 15 0xa365a583a365a583a365a583a365a583a365a583a365a583a27676536532)) = box11395_11_gram5_run0 := by decide +kernel

private theorem box11395_11_gram5_run : box11395_11_gram3_right.bind (run row11395Orientation.signs 15 0xa365a583a365a583a365a583a365a583a365a583a365a583a27676536532) = box11395_11_gram5_run0 :=
  box11395_11_gram5_run0_eq

private def box11395_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram5_run0 0 0 2 3 (43437643277705) false).map Grid.toRows)
private def box11395_11_gram5_left : Option (Grid 12) := box11395_11_gram5_leftRows.map Grid.ofRows
private theorem box11395_11_gram5_left_eq : splitChild? row11395Orientation.signs box11395_11_gram5_run0 0 0 2 3 (43437643277705) false = box11395_11_gram5_left := by decide +kernel

private def box11395_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram5_run0 0 0 2 3 (43437643277705) true).map Grid.toRows)
private def box11395_11_gram5_right : Option (Grid 12) := box11395_11_gram5_rightRows.map Grid.ofRows
private theorem box11395_11_gram5_right_eq : splitChild? row11395Orientation.signs box11395_11_gram5_run0 0 0 2 3 (43437643277705) true = box11395_11_gram5_right := by decide +kernel

private def box11395_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_11_gram5_left.bind (run row11395Orientation.signs 32 0x64536543436164b9b4a961a7a475a58374536453ba72a172b4327132a27174214321a365a583b26321634253b372a1727132a2714361645096b861a721a7b276a2767285a365a5838653765364538253a1725062653264327132613260325032a27140212130))).map Grid.toRows)
private def box11395_11_gram6_run0 : Option (Grid 12) := box11395_11_gram6_run0Rows.map Grid.ofRows
private theorem box11395_11_gram6_run0_eq : (box11395_11_gram5_left.bind (run row11395Orientation.signs 32 0x64536543436164b9b4a961a7a475a58374536453ba72a172b4327132a27174214321a365a583b26321634253b372a1727132a2714361645096b861a721a7b276a2767285a365a5838653765364538253a1725062653264327132613260325032a27140212130)) = box11395_11_gram6_run0 := by decide +kernel

private def box11395_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_11_gram6_run0.bind (run row11395Orientation.signs 19 0x64536543436164b9b4a961a7a475a58374536453ba72a172b4327132a27174214321a365a583))).map Grid.toRows)
private def box11395_11_gram6_run32 : Option (Grid 12) := box11395_11_gram6_run32Rows.map Grid.ofRows
private theorem box11395_11_gram6_run32_eq : (box11395_11_gram6_run0.bind (run row11395Orientation.signs 19 0x64536543436164b9b4a961a7a475a58374536453ba72a172b4327132a27174214321a365a583)) = box11395_11_gram6_run32 := by decide +kernel

private theorem box11395_11_gram6_run : box11395_11_gram5_left.bind (run row11395Orientation.signs 51 0x64536543436164b9b4a961a7a475a58374536453ba72a172b4327132a27174214321a365a583b26321634253b372a1727132a2714361645096b861a721a7b276a2767285a365a5838653765364538253a1725062653264327132613260325032a27140212130) = box11395_11_gram6_run32 :=
  run_from_eq row11395Orientation.signs 32 19 0x64536543436164b9b4a961a7a475a58374536453ba72a172b4327132a27174214321a365a583b26321634253b372a1727132a2714361645096b861a721a7b276a2767285a365a5838653765364538253a1725062653264327132613260325032a27140212130 box11395_11_gram6_run0_eq (box11395_11_gram6_run32_eq)

def box11395_11_gram6 : Tree 12 := .close 51 0x64536543436164b9b4a961a7a475a58374536453ba72a172b4327132a27174214321a365a583b26321634253b372a1727132a2714361645096b861a721a7b276a2767285a365a5838653765364538253a1725062653264327132613260325032a27140212130
private theorem box11395_11_gram6_checked : box11395_11_gram6.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box11395_11_gram6_run (by decide +kernel)

private def box11395_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_11_gram5_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_11_gram7_run0 : Option (Grid 12) := box11395_11_gram7_run0Rows.map Grid.ofRows
private theorem box11395_11_gram7_run0_eq : (box11395_11_gram5_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_11_gram7_run0 := by decide +kernel

private theorem box11395_11_gram7_run : box11395_11_gram5_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_11_gram7_run0 :=
  box11395_11_gram7_run0_eq

def box11395_11_gram7 : Tree 12 := .close 3 0x304140212130
private theorem box11395_11_gram7_checked : box11395_11_gram7.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box11395_11_gram7_run (by decide +kernel)

def box11395_11_gram5 : Tree 12 := .split 15 0xa365a583a365a583a365a583a365a583a365a583a365a583a27676536532 2 3 (43437643277705) box11395_11_gram6 box11395_11_gram7
private theorem box11395_11_gram5_checked : box11395_11_gram5.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box11395_11_gram5_run box11395_11_gram5_left_eq box11395_11_gram5_right_eq box11395_11_gram6_checked box11395_11_gram7_checked

def box11395_11_gram3 : Tree 12 := .split 25 0x4031b263b37243818170b2638143a582b372a3726372a1726172703243818170a27672857653825364526532703282712130 3 6 (-36373431030873) box11395_11_gram4 box11395_11_gram5
private theorem box11395_11_gram3_checked : box11395_11_gram3.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box11395_11_gram3_run box11395_11_gram3_left_eq box11395_11_gram3_right_eq box11395_11_gram4_checked box11395_11_gram5_checked

private def box11395_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_11_gram2_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_11_gram8_run0 : Option (Grid 12) := box11395_11_gram8_run0Rows.map Grid.ofRows
private theorem box11395_11_gram8_run0_eq : (box11395_11_gram2_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_11_gram8_run0 := by decide +kernel

private theorem box11395_11_gram8_run : box11395_11_gram2_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_11_gram8_run0 :=
  box11395_11_gram8_run0_eq

def box11395_11_gram8 : Tree 12 := .close 3 0x304140212130
private theorem box11395_11_gram8_checked : box11395_11_gram8.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box11395_11_gram8_run (by decide +kernel)

def box11395_11_gram2 : Tree 12 := .split 3 0x327661737653 2 3 (61379316150313) box11395_11_gram3 box11395_11_gram8
private theorem box11395_11_gram2_checked : box11395_11_gram2.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box11395_11_gram2_run box11395_11_gram2_left_eq box11395_11_gram2_right_eq box11395_11_gram3_checked box11395_11_gram8_checked

private def box11395_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_11_gram1_right.bind (run row11395Orientation.signs 1 0x6573))).map Grid.toRows)
private def box11395_11_gram9_run0 : Option (Grid 12) := box11395_11_gram9_run0Rows.map Grid.ofRows
private theorem box11395_11_gram9_run0_eq : (box11395_11_gram1_right.bind (run row11395Orientation.signs 1 0x6573)) = box11395_11_gram9_run0 := by decide +kernel

private theorem box11395_11_gram9_run : box11395_11_gram1_right.bind (run row11395Orientation.signs 1 0x6573) = box11395_11_gram9_run0 :=
  box11395_11_gram9_run0_eq

private def box11395_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram9_run0 0 0 2 3 (81589249051879) false).map Grid.toRows)
private def box11395_11_gram9_left : Option (Grid 12) := box11395_11_gram9_leftRows.map Grid.ofRows
private theorem box11395_11_gram9_left_eq : splitChild? row11395Orientation.signs box11395_11_gram9_run0 0 0 2 3 (81589249051879) false = box11395_11_gram9_left := by decide +kernel

private def box11395_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram9_run0 0 0 2 3 (81589249051879) true).map Grid.toRows)
private def box11395_11_gram9_right : Option (Grid 12) := box11395_11_gram9_rightRows.map Grid.ofRows
private theorem box11395_11_gram9_right_eq : splitChild? row11395Orientation.signs box11395_11_gram9_run0 0 0 2 3 (81589249051879) true = box11395_11_gram9_right := by decide +kernel

private theorem box11395_11_gram10_run : box11395_11_gram9_left.bind (run row11395Orientation.signs 0 0x0) = box11395_11_gram9_left :=
  run_from_zero row11395Orientation.signs 0 box11395_11_gram9_left

private def box11395_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram9_left 0 0 3 6 (31681022599312) false).map Grid.toRows)
private def box11395_11_gram10_left : Option (Grid 12) := box11395_11_gram10_leftRows.map Grid.ofRows
private theorem box11395_11_gram10_left_eq : splitChild? row11395Orientation.signs box11395_11_gram9_left 0 0 3 6 (31681022599312) false = box11395_11_gram10_left := by decide +kernel

private def box11395_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram9_left 0 0 3 6 (31681022599312) true).map Grid.toRows)
private def box11395_11_gram10_right : Option (Grid 12) := box11395_11_gram10_rightRows.map Grid.ofRows
private theorem box11395_11_gram10_right_eq : splitChild? row11395Orientation.signs box11395_11_gram9_left 0 0 3 6 (31681022599312) true = box11395_11_gram10_right := by decide +kernel

private theorem box11395_11_gram11_run : box11395_11_gram10_left.bind (run row11395Orientation.signs 0 0x0) = box11395_11_gram10_left :=
  run_from_zero row11395Orientation.signs 0 box11395_11_gram10_left

private def box11395_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram10_left 0 0 2 3 (53542609728488) false).map Grid.toRows)
private def box11395_11_gram11_left : Option (Grid 12) := box11395_11_gram11_leftRows.map Grid.ofRows
private theorem box11395_11_gram11_left_eq : splitChild? row11395Orientation.signs box11395_11_gram10_left 0 0 2 3 (53542609728488) false = box11395_11_gram11_left := by decide +kernel

private def box11395_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram10_left 0 0 2 3 (53542609728488) true).map Grid.toRows)
private def box11395_11_gram11_right : Option (Grid 12) := box11395_11_gram11_rightRows.map Grid.ofRows
private theorem box11395_11_gram11_right_eq : splitChild? row11395Orientation.signs box11395_11_gram10_left 0 0 2 3 (53542609728488) true = box11395_11_gram11_right := by decide +kernel

private def box11395_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_11_gram11_left.bind (run row11395Orientation.signs 32 0xb263b372b263b372b263b372b263b3724210b263b3724031b263b3724381b263b372b263b3728170b263b3727032b27672857653825364526532827140212130))).map Grid.toRows)
private def box11395_11_gram12_run0 : Option (Grid 12) := box11395_11_gram12_run0Rows.map Grid.ofRows
private theorem box11395_11_gram12_run0_eq : (box11395_11_gram11_left.bind (run row11395Orientation.signs 32 0xb263b372b263b372b263b372b263b3724210b263b3724031b263b3724381b263b372b263b3728170b263b3727032b27672857653825364526532827140212130)) = box11395_11_gram12_run0 := by decide +kernel

private theorem box11395_11_gram12_run : box11395_11_gram11_left.bind (run row11395Orientation.signs 32 0xb263b372b263b372b263b372b263b3724210b263b3724031b263b3724381b263b372b263b3728170b263b3727032b27672857653825364526532827140212130) = box11395_11_gram12_run0 :=
  box11395_11_gram12_run0_eq

private def box11395_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram12_run0 0 0 3 6 (14027013457072) false).map Grid.toRows)
private def box11395_11_gram12_left : Option (Grid 12) := box11395_11_gram12_leftRows.map Grid.ofRows
private theorem box11395_11_gram12_left_eq : splitChild? row11395Orientation.signs box11395_11_gram12_run0 0 0 3 6 (14027013457072) false = box11395_11_gram12_left := by decide +kernel

private def box11395_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram12_run0 0 0 3 6 (14027013457072) true).map Grid.toRows)
private def box11395_11_gram12_right : Option (Grid 12) := box11395_11_gram12_rightRows.map Grid.ofRows
private theorem box11395_11_gram12_right_eq : splitChild? row11395Orientation.signs box11395_11_gram12_run0 0 0 3 6 (14027013457072) true = box11395_11_gram12_right := by decide +kernel

private def box11395_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_11_gram12_left.bind (run row11395Orientation.signs 16 0x403143104365406364a8a4b9ba72a271b480a286b263b0638653653264326032))).map Grid.toRows)
private def box11395_11_gram13_run0 : Option (Grid 12) := box11395_11_gram13_run0Rows.map Grid.ofRows
private theorem box11395_11_gram13_run0_eq : (box11395_11_gram12_left.bind (run row11395Orientation.signs 16 0x403143104365406364a8a4b9ba72a271b480a286b263b0638653653264326032)) = box11395_11_gram13_run0 := by decide +kernel

private theorem box11395_11_gram13_run : box11395_11_gram12_left.bind (run row11395Orientation.signs 16 0x403143104365406364a8a4b9ba72a271b480a286b263b0638653653264326032) = box11395_11_gram13_run0 :=
  box11395_11_gram13_run0_eq

def box11395_11_gram13 : Tree 12 := .close 16 0x403143104365406364a8a4b9ba72a271b480a286b263b0638653653264326032
private theorem box11395_11_gram13_checked : box11395_11_gram13.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box11395_11_gram13_run (by decide +kernel)

private def box11395_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_11_gram12_right.bind (run row11395Orientation.signs 24 0x40314310436540634031431040b864a880b3b063b372a4b9b263ba72b372b480a286b084b263b0638653b37265326032))).map Grid.toRows)
private def box11395_11_gram14_run0 : Option (Grid 12) := box11395_11_gram14_run0Rows.map Grid.ofRows
private theorem box11395_11_gram14_run0_eq : (box11395_11_gram12_right.bind (run row11395Orientation.signs 24 0x40314310436540634031431040b864a880b3b063b372a4b9b263ba72b372b480a286b084b263b0638653b37265326032)) = box11395_11_gram14_run0 := by decide +kernel

private theorem box11395_11_gram14_run : box11395_11_gram12_right.bind (run row11395Orientation.signs 24 0x40314310436540634031431040b864a880b3b063b372a4b9b263ba72b372b480a286b084b263b0638653b37265326032) = box11395_11_gram14_run0 :=
  box11395_11_gram14_run0_eq

def box11395_11_gram14 : Tree 12 := .close 24 0x40314310436540634031431040b864a880b3b063b372a4b9b263ba72b372b480a286b084b263b0638653b37265326032
private theorem box11395_11_gram14_checked : box11395_11_gram14.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box11395_11_gram14_run (by decide +kernel)

def box11395_11_gram12 : Tree 12 := .split 32 0xb263b372b263b372b263b372b263b3724210b263b3724031b263b3724381b263b372b263b3728170b263b3727032b27672857653825364526532827140212130 3 6 (14027013457072) box11395_11_gram13 box11395_11_gram14
private theorem box11395_11_gram12_checked : box11395_11_gram12.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram11_left = true :=
  Tree.checkToFrom_split_eq box11395_11_gram12_run box11395_11_gram12_left_eq box11395_11_gram12_right_eq box11395_11_gram13_checked box11395_11_gram14_checked

private def box11395_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_11_gram11_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_11_gram15_run0 : Option (Grid 12) := box11395_11_gram15_run0Rows.map Grid.ofRows
private theorem box11395_11_gram15_run0_eq : (box11395_11_gram11_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_11_gram15_run0 := by decide +kernel

private theorem box11395_11_gram15_run : box11395_11_gram11_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_11_gram15_run0 :=
  box11395_11_gram15_run0_eq

def box11395_11_gram15 : Tree 12 := .close 3 0x304140212130
private theorem box11395_11_gram15_checked : box11395_11_gram15.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box11395_11_gram15_run (by decide +kernel)

def box11395_11_gram11 : Tree 12 := .split 0 0x0 2 3 (53542609728488) box11395_11_gram12 box11395_11_gram15
private theorem box11395_11_gram11_checked : box11395_11_gram11.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box11395_11_gram11_run box11395_11_gram11_left_eq box11395_11_gram11_right_eq box11395_11_gram12_checked box11395_11_gram15_checked

private def box11395_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_11_gram10_right.bind (run row11395Orientation.signs 2 0x64526532))).map Grid.toRows)
private def box11395_11_gram16_run0 : Option (Grid 12) := box11395_11_gram16_run0Rows.map Grid.ofRows
private theorem box11395_11_gram16_run0_eq : (box11395_11_gram10_right.bind (run row11395Orientation.signs 2 0x64526532)) = box11395_11_gram16_run0 := by decide +kernel

private theorem box11395_11_gram16_run : box11395_11_gram10_right.bind (run row11395Orientation.signs 2 0x64526532) = box11395_11_gram16_run0 :=
  box11395_11_gram16_run0_eq

private def box11395_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram16_run0 0 0 2 3 (53542609728488) false).map Grid.toRows)
private def box11395_11_gram16_left : Option (Grid 12) := box11395_11_gram16_leftRows.map Grid.ofRows
private theorem box11395_11_gram16_left_eq : splitChild? row11395Orientation.signs box11395_11_gram16_run0 0 0 2 3 (53542609728488) false = box11395_11_gram16_left := by decide +kernel

private def box11395_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram16_run0 0 0 2 3 (53542609728488) true).map Grid.toRows)
private def box11395_11_gram16_right : Option (Grid 12) := box11395_11_gram16_rightRows.map Grid.ofRows
private theorem box11395_11_gram16_right_eq : splitChild? row11395Orientation.signs box11395_11_gram16_run0 0 0 2 3 (53542609728488) true = box11395_11_gram16_right := by decide +kernel

private def box11395_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_11_gram16_left.bind (run row11395Orientation.signs 25 0xb084b263b372b072b263b372b263b372b263b372b263b372403143818170b263b3727032b276728576538253653282712130))).map Grid.toRows)
private def box11395_11_gram17_run0 : Option (Grid 12) := box11395_11_gram17_run0Rows.map Grid.ofRows
private theorem box11395_11_gram17_run0_eq : (box11395_11_gram16_left.bind (run row11395Orientation.signs 25 0xb084b263b372b072b263b372b263b372b263b372b263b372403143818170b263b3727032b276728576538253653282712130)) = box11395_11_gram17_run0 := by decide +kernel

private theorem box11395_11_gram17_run : box11395_11_gram16_left.bind (run row11395Orientation.signs 25 0xb084b263b372b072b263b372b263b372b263b372b263b372403143818170b263b3727032b276728576538253653282712130) = box11395_11_gram17_run0 :=
  box11395_11_gram17_run0_eq

private def box11395_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram17_run0 0 0 3 6 (49335031741551) false).map Grid.toRows)
private def box11395_11_gram17_left : Option (Grid 12) := box11395_11_gram17_leftRows.map Grid.ofRows
private theorem box11395_11_gram17_left_eq : splitChild? row11395Orientation.signs box11395_11_gram17_run0 0 0 3 6 (49335031741551) false = box11395_11_gram17_left := by decide +kernel

private def box11395_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram17_run0 0 0 3 6 (49335031741551) true).map Grid.toRows)
private def box11395_11_gram17_right : Option (Grid 12) := box11395_11_gram17_rightRows.map Grid.ofRows
private theorem box11395_11_gram17_right_eq : splitChild? row11395Orientation.signs box11395_11_gram17_run0 0 0 3 6 (49335031741551) true = box11395_11_gram17_right := by decide +kernel

private def box11395_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_11_gram17_left.bind (run row11395Orientation.signs 32 0xb840b4a9a4868475746586a480b3b06374536453ba72b372403174804310a4b940b864a8b08480b3b263b063ba72b3724031b4804310a4b940b8b08480b3b263b063ba72b3724031b480431040b8a28680b3b263b06386537653b37265326032b480))).map Grid.toRows)
private def box11395_11_gram18_run0 : Option (Grid 12) := box11395_11_gram18_run0Rows.map Grid.ofRows
private theorem box11395_11_gram18_run0_eq : (box11395_11_gram17_left.bind (run row11395Orientation.signs 32 0xb840b4a9a4868475746586a480b3b06374536453ba72b372403174804310a4b940b864a8b08480b3b263b063ba72b3724031b4804310a4b940b8b08480b3b263b063ba72b3724031b480431040b8a28680b3b263b06386537653b37265326032b480)) = box11395_11_gram18_run0 := by decide +kernel

private def box11395_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_11_gram18_run0.bind (run row11395Orientation.signs 17 0xb840b4a9a4868475746586a480b3b06374536453ba72b372403174804310a4b940b8))).map Grid.toRows)
private def box11395_11_gram18_run32 : Option (Grid 12) := box11395_11_gram18_run32Rows.map Grid.ofRows
private theorem box11395_11_gram18_run32_eq : (box11395_11_gram18_run0.bind (run row11395Orientation.signs 17 0xb840b4a9a4868475746586a480b3b06374536453ba72b372403174804310a4b940b8)) = box11395_11_gram18_run32 := by decide +kernel

private theorem box11395_11_gram18_run : box11395_11_gram17_left.bind (run row11395Orientation.signs 49 0xb840b4a9a4868475746586a480b3b06374536453ba72b372403174804310a4b940b864a8b08480b3b263b063ba72b3724031b4804310a4b940b8b08480b3b263b063ba72b3724031b480431040b8a28680b3b263b06386537653b37265326032b480) = box11395_11_gram18_run32 :=
  run_from_eq row11395Orientation.signs 32 17 0xb840b4a9a4868475746586a480b3b06374536453ba72b372403174804310a4b940b864a8b08480b3b263b063ba72b3724031b4804310a4b940b8b08480b3b263b063ba72b3724031b480431040b8a28680b3b263b06386537653b37265326032b480 box11395_11_gram18_run0_eq (box11395_11_gram18_run32_eq)

def box11395_11_gram18 : Tree 12 := .close 49 0xb840b4a9a4868475746586a480b3b06374536453ba72b372403174804310a4b940b864a8b08480b3b263b063ba72b3724031b4804310a4b940b8b08480b3b263b063ba72b3724031b480431040b8a28680b3b263b06386537653b37265326032b480
private theorem box11395_11_gram18_checked : box11395_11_gram18.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box11395_11_gram18_run (by decide +kernel)

private def box11395_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_11_gram17_right.bind (run row11395Orientation.signs 32 0xb840b4a9a486847586a474536453ba7240314310a4b940b864a8b4758475a284b084b06374534253ba72b372403174804310a4b940b8ba76b08480b3b563b263b063ba72b3724031b480431040b8b08480b3b263b063b3724031b480431040b8a28680b3b263b0638653765365326032b480))).map Grid.toRows)
private def box11395_11_gram19_run0 : Option (Grid 12) := box11395_11_gram19_run0Rows.map Grid.ofRows
private theorem box11395_11_gram19_run0_eq : (box11395_11_gram17_right.bind (run row11395Orientation.signs 32 0xb840b4a9a486847586a474536453ba7240314310a4b940b864a8b4758475a284b084b06374534253ba72b372403174804310a4b940b8ba76b08480b3b563b263b063ba72b3724031b480431040b8b08480b3b263b063b3724031b480431040b8a28680b3b263b0638653765365326032b480)) = box11395_11_gram19_run0 := by decide +kernel

private def box11395_11_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_11_gram19_run0.bind (run row11395Orientation.signs 25 0xb840b4a9a486847586a474536453ba7240314310a4b940b864a8b4758475a284b084b06374534253ba72b372403174804310))).map Grid.toRows)
private def box11395_11_gram19_run32 : Option (Grid 12) := box11395_11_gram19_run32Rows.map Grid.ofRows
private theorem box11395_11_gram19_run32_eq : (box11395_11_gram19_run0.bind (run row11395Orientation.signs 25 0xb840b4a9a486847586a474536453ba7240314310a4b940b864a8b4758475a284b084b06374534253ba72b372403174804310)) = box11395_11_gram19_run32 := by decide +kernel

private theorem box11395_11_gram19_run : box11395_11_gram17_right.bind (run row11395Orientation.signs 57 0xb840b4a9a486847586a474536453ba7240314310a4b940b864a8b4758475a284b084b06374534253ba72b372403174804310a4b940b8ba76b08480b3b563b263b063ba72b3724031b480431040b8b08480b3b263b063b3724031b480431040b8a28680b3b263b0638653765365326032b480) = box11395_11_gram19_run32 :=
  run_from_eq row11395Orientation.signs 32 25 0xb840b4a9a486847586a474536453ba7240314310a4b940b864a8b4758475a284b084b06374534253ba72b372403174804310a4b940b8ba76b08480b3b563b263b063ba72b3724031b480431040b8b08480b3b263b063b3724031b480431040b8a28680b3b263b0638653765365326032b480 box11395_11_gram19_run0_eq (box11395_11_gram19_run32_eq)

def box11395_11_gram19 : Tree 12 := .close 57 0xb840b4a9a486847586a474536453ba7240314310a4b940b864a8b4758475a284b084b06374534253ba72b372403174804310a4b940b8ba76b08480b3b563b263b063ba72b3724031b480431040b8b08480b3b263b063b3724031b480431040b8a28680b3b263b0638653765365326032b480
private theorem box11395_11_gram19_checked : box11395_11_gram19.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box11395_11_gram19_run (by decide +kernel)

def box11395_11_gram17 : Tree 12 := .split 25 0xb084b263b372b072b263b372b263b372b263b372b263b372403143818170b263b3727032b276728576538253653282712130 3 6 (49335031741551) box11395_11_gram18 box11395_11_gram19
private theorem box11395_11_gram17_checked : box11395_11_gram17.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box11395_11_gram17_run box11395_11_gram17_left_eq box11395_11_gram17_right_eq box11395_11_gram18_checked box11395_11_gram19_checked

private def box11395_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_11_gram16_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_11_gram20_run0 : Option (Grid 12) := box11395_11_gram20_run0Rows.map Grid.ofRows
private theorem box11395_11_gram20_run0_eq : (box11395_11_gram16_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_11_gram20_run0 := by decide +kernel

private theorem box11395_11_gram20_run : box11395_11_gram16_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_11_gram20_run0 :=
  box11395_11_gram20_run0_eq

def box11395_11_gram20 : Tree 12 := .close 3 0x304140212130
private theorem box11395_11_gram20_checked : box11395_11_gram20.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box11395_11_gram20_run (by decide +kernel)

def box11395_11_gram16 : Tree 12 := .split 2 0x64526532 2 3 (53542609728488) box11395_11_gram17 box11395_11_gram20
private theorem box11395_11_gram16_checked : box11395_11_gram16.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box11395_11_gram16_run box11395_11_gram16_left_eq box11395_11_gram16_right_eq box11395_11_gram17_checked box11395_11_gram20_checked

def box11395_11_gram10 : Tree 12 := .split 0 0x0 3 6 (31681022599312) box11395_11_gram11 box11395_11_gram16
private theorem box11395_11_gram10_checked : box11395_11_gram10.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box11395_11_gram10_run box11395_11_gram10_left_eq box11395_11_gram10_right_eq box11395_11_gram11_checked box11395_11_gram16_checked

private def box11395_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_11_gram9_right.bind (run row11395Orientation.signs 1 0x7230))).map Grid.toRows)
private def box11395_11_gram21_run0 : Option (Grid 12) := box11395_11_gram21_run0Rows.map Grid.ofRows
private theorem box11395_11_gram21_run0_eq : (box11395_11_gram9_right.bind (run row11395Orientation.signs 1 0x7230)) = box11395_11_gram21_run0 := by decide +kernel

private theorem box11395_11_gram21_run : box11395_11_gram9_right.bind (run row11395Orientation.signs 1 0x7230) = box11395_11_gram21_run0 :=
  box11395_11_gram21_run0_eq

def box11395_11_gram21 : Tree 12 := .close 1 0x7230
private theorem box11395_11_gram21_checked : box11395_11_gram21.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box11395_11_gram21_run (by decide +kernel)

def box11395_11_gram9 : Tree 12 := .split 1 0x6573 2 3 (81589249051879) box11395_11_gram10 box11395_11_gram21
private theorem box11395_11_gram9_checked : box11395_11_gram9.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box11395_11_gram9_run box11395_11_gram9_left_eq box11395_11_gram9_right_eq box11395_11_gram10_checked box11395_11_gram21_checked

def box11395_11_gram1 : Tree 12 := .split 0 0x0 3 6 (-3626995685167) box11395_11_gram2 box11395_11_gram9
private theorem box11395_11_gram1_checked : box11395_11_gram1.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box11395_11_gram1_run box11395_11_gram1_left_eq box11395_11_gram1_right_eq box11395_11_gram2_checked box11395_11_gram9_checked

private theorem box11395_11_gram22_run : box11395_11_gram0_right.bind (run row11395Orientation.signs 0 0x0) = box11395_11_gram0_right :=
  run_from_zero row11395Orientation.signs 0 box11395_11_gram0_right

private def box11395_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram0_right 0 0 3 6 (137605077452749) false).map Grid.toRows)
private def box11395_11_gram22_left : Option (Grid 12) := box11395_11_gram22_leftRows.map Grid.ofRows
private theorem box11395_11_gram22_left_eq : splitChild? row11395Orientation.signs box11395_11_gram0_right 0 0 3 6 (137605077452749) false = box11395_11_gram22_left := by decide +kernel

private def box11395_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram0_right 0 0 3 6 (137605077452749) true).map Grid.toRows)
private def box11395_11_gram22_right : Option (Grid 12) := box11395_11_gram22_rightRows.map Grid.ofRows
private theorem box11395_11_gram22_right_eq : splitChild? row11395Orientation.signs box11395_11_gram0_right 0 0 3 6 (137605077452749) true = box11395_11_gram22_right := by decide +kernel

private theorem box11395_11_gram23_run : box11395_11_gram22_left.bind (run row11395Orientation.signs 0 0x0) = box11395_11_gram22_left :=
  run_from_zero row11395Orientation.signs 0 box11395_11_gram22_left

private def box11395_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram22_left 0 0 2 3 (81589249051879) false).map Grid.toRows)
private def box11395_11_gram23_left : Option (Grid 12) := box11395_11_gram23_leftRows.map Grid.ofRows
private theorem box11395_11_gram23_left_eq : splitChild? row11395Orientation.signs box11395_11_gram22_left 0 0 2 3 (81589249051879) false = box11395_11_gram23_left := by decide +kernel

private def box11395_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram22_left 0 0 2 3 (81589249051879) true).map Grid.toRows)
private def box11395_11_gram23_right : Option (Grid 12) := box11395_11_gram23_rightRows.map Grid.ofRows
private theorem box11395_11_gram23_right_eq : splitChild? row11395Orientation.signs box11395_11_gram22_left 0 0 2 3 (81589249051879) true = box11395_11_gram23_right := by decide +kernel

private theorem box11395_11_gram24_run : box11395_11_gram23_left.bind (run row11395Orientation.signs 0 0x0) = box11395_11_gram23_left :=
  run_from_zero row11395Orientation.signs 0 box11395_11_gram23_left

private def box11395_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram23_left 0 0 3 6 (102297059168270) false).map Grid.toRows)
private def box11395_11_gram24_left : Option (Grid 12) := box11395_11_gram24_leftRows.map Grid.ofRows
private theorem box11395_11_gram24_left_eq : splitChild? row11395Orientation.signs box11395_11_gram23_left 0 0 3 6 (102297059168270) false = box11395_11_gram24_left := by decide +kernel

private def box11395_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram23_left 0 0 3 6 (102297059168270) true).map Grid.toRows)
private def box11395_11_gram24_right : Option (Grid 12) := box11395_11_gram24_rightRows.map Grid.ofRows
private theorem box11395_11_gram24_right_eq : splitChild? row11395Orientation.signs box11395_11_gram23_left 0 0 3 6 (102297059168270) true = box11395_11_gram24_right := by decide +kernel

private def box11395_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_11_gram24_left.bind (run row11395Orientation.signs 1 0x6573))).map Grid.toRows)
private def box11395_11_gram25_run0 : Option (Grid 12) := box11395_11_gram25_run0Rows.map Grid.ofRows
private theorem box11395_11_gram25_run0_eq : (box11395_11_gram24_left.bind (run row11395Orientation.signs 1 0x6573)) = box11395_11_gram25_run0 := by decide +kernel

private theorem box11395_11_gram25_run : box11395_11_gram24_left.bind (run row11395Orientation.signs 1 0x6573) = box11395_11_gram25_run0 :=
  box11395_11_gram25_run0_eq

private def box11395_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram25_run0 0 0 2 3 (53542609728488) false).map Grid.toRows)
private def box11395_11_gram25_left : Option (Grid 12) := box11395_11_gram25_leftRows.map Grid.ofRows
private theorem box11395_11_gram25_left_eq : splitChild? row11395Orientation.signs box11395_11_gram25_run0 0 0 2 3 (53542609728488) false = box11395_11_gram25_left := by decide +kernel

private def box11395_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram25_run0 0 0 2 3 (53542609728488) true).map Grid.toRows)
private def box11395_11_gram25_right : Option (Grid 12) := box11395_11_gram25_rightRows.map Grid.ofRows
private theorem box11395_11_gram25_right_eq : splitChild? row11395Orientation.signs box11395_11_gram25_run0 0 0 2 3 (53542609728488) true = box11395_11_gram25_right := by decide +kernel

private def box11395_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_11_gram25_left.bind (run row11395Orientation.signs 25 0xb084b263b372b072b263b372b480b263b3724031b263b372b07243818170b26371327032b376728576538253653282712130))).map Grid.toRows)
private def box11395_11_gram26_run0 : Option (Grid 12) := box11395_11_gram26_run0Rows.map Grid.ofRows
private theorem box11395_11_gram26_run0_eq : (box11395_11_gram25_left.bind (run row11395Orientation.signs 25 0xb084b263b372b072b263b372b480b263b3724031b263b372b07243818170b26371327032b376728576538253653282712130)) = box11395_11_gram26_run0 := by decide +kernel

private theorem box11395_11_gram26_run : box11395_11_gram25_left.bind (run row11395Orientation.signs 25 0xb084b263b372b072b263b372b480b263b3724031b263b372b07243818170b26371327032b376728576538253653282712130) = box11395_11_gram26_run0 :=
  box11395_11_gram26_run0_eq

private def box11395_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram26_run0 0 0 3 6 (84643050026030) false).map Grid.toRows)
private def box11395_11_gram26_left : Option (Grid 12) := box11395_11_gram26_leftRows.map Grid.ofRows
private theorem box11395_11_gram26_left_eq : splitChild? row11395Orientation.signs box11395_11_gram26_run0 0 0 3 6 (84643050026030) false = box11395_11_gram26_left := by decide +kernel

private def box11395_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram26_run0 0 0 3 6 (84643050026030) true).map Grid.toRows)
private def box11395_11_gram26_right : Option (Grid 12) := box11395_11_gram26_rightRows.map Grid.ofRows
private theorem box11395_11_gram26_right_eq : splitChild? row11395Orientation.signs box11395_11_gram26_run0 0 0 3 6 (84643050026030) true = box11395_11_gram26_right := by decide +kernel

private def box11395_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_11_gram26_left.bind (run row11395Orientation.signs 32 0xb19421b391b2b19421b391b2917297b2b19492549172b432b132431040b895b4b563425397b2b4324031431040b8b0849254b263b0634253b3724031b480431040b892b695b4b08480b3b563b263b063b3724031b480431040b8b194b08480b3b263b063b3724031b480431040b8b08480b3b263b063b3724031b480431040b8b08480b3b263b063b3724031b480431040b897b680b3b263b06376b2b3724031b480431040b896a780b3b263b0637653b3726032b480))).map Grid.toRows)
private def box11395_11_gram27_run0 : Option (Grid 12) := box11395_11_gram27_run0Rows.map Grid.ofRows
private theorem box11395_11_gram27_run0_eq : (box11395_11_gram26_left.bind (run row11395Orientation.signs 32 0xb19421b391b2b19421b391b2917297b2b19492549172b432b132431040b895b4b563425397b2b4324031431040b8b0849254b263b0634253b3724031b480431040b892b695b4b08480b3b563b263b063b3724031b480431040b8b194b08480b3b263b063b3724031b480431040b8b08480b3b263b063b3724031b480431040b8b08480b3b263b063b3724031b480431040b897b680b3b263b06376b2b3724031b480431040b896a780b3b263b0637653b3726032b480)) = box11395_11_gram27_run0 := by decide +kernel

private def box11395_11_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_11_gram27_run0.bind (run row11395Orientation.signs 32 0xb19421b391b2b19421b391b2917297b2b19492549172b432b132431040b895b4b563425397b2b4324031431040b8b0849254b263b0634253b3724031b480431040b892b695b4b08480b3b563b263b063b3724031b480431040b8b194b08480b3b263b063b3724031b480431040b8b08480b3b263b063))).map Grid.toRows)
private def box11395_11_gram27_run32 : Option (Grid 12) := box11395_11_gram27_run32Rows.map Grid.ofRows
private theorem box11395_11_gram27_run32_eq : (box11395_11_gram27_run0.bind (run row11395Orientation.signs 32 0xb19421b391b2b19421b391b2917297b2b19492549172b432b132431040b895b4b563425397b2b4324031431040b8b0849254b263b0634253b3724031b480431040b892b695b4b08480b3b563b263b063b3724031b480431040b8b194b08480b3b263b063b3724031b480431040b8b08480b3b263b063)) = box11395_11_gram27_run32 := by decide +kernel

private def box11395_11_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_11_gram27_run32.bind (run row11395Orientation.signs 27 0xb19421b391b2b19421b391b2917297b2b19492549172b432b132431040b895b4b563425397b2b4324031431040b8b0849254b263b063))).map Grid.toRows)
private def box11395_11_gram27_run64 : Option (Grid 12) := box11395_11_gram27_run64Rows.map Grid.ofRows
private theorem box11395_11_gram27_run64_eq : (box11395_11_gram27_run32.bind (run row11395Orientation.signs 27 0xb19421b391b2b19421b391b2917297b2b19492549172b432b132431040b895b4b563425397b2b4324031431040b8b0849254b263b063)) = box11395_11_gram27_run64 := by decide +kernel

private theorem box11395_11_gram27_run : box11395_11_gram26_left.bind (run row11395Orientation.signs 91 0xb19421b391b2b19421b391b2917297b2b19492549172b432b132431040b895b4b563425397b2b4324031431040b8b0849254b263b0634253b3724031b480431040b892b695b4b08480b3b563b263b063b3724031b480431040b8b194b08480b3b263b063b3724031b480431040b8b08480b3b263b063b3724031b480431040b8b08480b3b263b063b3724031b480431040b897b680b3b263b06376b2b3724031b480431040b896a780b3b263b0637653b3726032b480) = box11395_11_gram27_run64 :=
  run_from_eq row11395Orientation.signs 32 59 0xb19421b391b2b19421b391b2917297b2b19492549172b432b132431040b895b4b563425397b2b4324031431040b8b0849254b263b0634253b3724031b480431040b892b695b4b08480b3b563b263b063b3724031b480431040b8b194b08480b3b263b063b3724031b480431040b8b08480b3b263b063b3724031b480431040b8b08480b3b263b063b3724031b480431040b897b680b3b263b06376b2b3724031b480431040b896a780b3b263b0637653b3726032b480 box11395_11_gram27_run0_eq (run_from_eq row11395Orientation.signs 32 27 0xb19421b391b2b19421b391b2917297b2b19492549172b432b132431040b895b4b563425397b2b4324031431040b8b0849254b263b0634253b3724031b480431040b892b695b4b08480b3b563b263b063b3724031b480431040b8b194b08480b3b263b063b3724031b480431040b8b08480b3b263b063 box11395_11_gram27_run32_eq (box11395_11_gram27_run64_eq))

private def box11395_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram27_run64 0 0 2 3 (39519290066793) false).map Grid.toRows)
private def box11395_11_gram27_left : Option (Grid 12) := box11395_11_gram27_leftRows.map Grid.ofRows
private theorem box11395_11_gram27_left_eq : splitChild? row11395Orientation.signs box11395_11_gram27_run64 0 0 2 3 (39519290066793) false = box11395_11_gram27_left := by decide +kernel

private def box11395_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram27_run64 0 0 2 3 (39519290066793) true).map Grid.toRows)
private def box11395_11_gram27_right : Option (Grid 12) := box11395_11_gram27_rightRows.map Grid.ofRows
private theorem box11395_11_gram27_right_eq : splitChild? row11395Orientation.signs box11395_11_gram27_run64 0 0 2 3 (39519290066793) true = box11395_11_gram27_right := by decide +kernel

private def box11395_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_11_gram27_left.bind (run row11395Orientation.signs 12 0xb15451b3b563b453b543b372b5326532b132b32143212130))).map Grid.toRows)
private def box11395_11_gram28_run0 : Option (Grid 12) := box11395_11_gram28_run0Rows.map Grid.ofRows
private theorem box11395_11_gram28_run0_eq : (box11395_11_gram27_left.bind (run row11395Orientation.signs 12 0xb15451b3b563b453b543b372b5326532b132b32143212130)) = box11395_11_gram28_run0 := by decide +kernel

private theorem box11395_11_gram28_run : box11395_11_gram27_left.bind (run row11395Orientation.signs 12 0xb15451b3b563b453b543b372b5326532b132b32143212130) = box11395_11_gram28_run0 :=
  box11395_11_gram28_run0_eq

def box11395_11_gram28 : Tree 12 := .close 12 0xb15451b3b563b453b543b372b5326532b132b32143212130
private theorem box11395_11_gram28_checked : box11395_11_gram28.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box11395_11_gram28_run (by decide +kernel)

private def box11395_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_11_gram27_right.bind (run row11395Orientation.signs 1 0x3120))).map Grid.toRows)
private def box11395_11_gram29_run0 : Option (Grid 12) := box11395_11_gram29_run0Rows.map Grid.ofRows
private theorem box11395_11_gram29_run0_eq : (box11395_11_gram27_right.bind (run row11395Orientation.signs 1 0x3120)) = box11395_11_gram29_run0 := by decide +kernel

private theorem box11395_11_gram29_run : box11395_11_gram27_right.bind (run row11395Orientation.signs 1 0x3120) = box11395_11_gram29_run0 :=
  box11395_11_gram29_run0_eq

def box11395_11_gram29 : Tree 12 := .close 1 0x3120
private theorem box11395_11_gram29_checked : box11395_11_gram29.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box11395_11_gram29_run (by decide +kernel)

def box11395_11_gram27 : Tree 12 := .split 91 0xb19421b391b2b19421b391b2917297b2b19492549172b432b132431040b895b4b563425397b2b4324031431040b8b0849254b263b0634253b3724031b480431040b892b695b4b08480b3b563b263b063b3724031b480431040b8b194b08480b3b263b063b3724031b480431040b8b08480b3b263b063b3724031b480431040b8b08480b3b263b063b3724031b480431040b897b680b3b263b06376b2b3724031b480431040b896a780b3b263b0637653b3726032b480 2 3 (39519290066793) box11395_11_gram28 box11395_11_gram29
private theorem box11395_11_gram27_checked : box11395_11_gram27.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram26_left = true :=
  Tree.checkToFrom_split_eq box11395_11_gram27_run box11395_11_gram27_left_eq box11395_11_gram27_right_eq box11395_11_gram28_checked box11395_11_gram29_checked

private def box11395_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_11_gram26_right.bind (run row11395Orientation.signs 32 0xb32032b6b375b08480b3b873b573b563b263b063b372b3626532603232414031b4802130431040b832b6b875b375b08480b3b873b573b563b263b063b372b3626532b480))).map Grid.toRows)
private def box11395_11_gram30_run0 : Option (Grid 12) := box11395_11_gram30_run0Rows.map Grid.ofRows
private theorem box11395_11_gram30_run0_eq : (box11395_11_gram26_right.bind (run row11395Orientation.signs 32 0xb32032b6b375b08480b3b873b573b563b263b063b372b3626532603232414031b4802130431040b832b6b875b375b08480b3b873b573b563b263b063b372b3626532b480)) = box11395_11_gram30_run0 := by decide +kernel

private def box11395_11_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_11_gram30_run0.bind (run row11395Orientation.signs 2 0xb32032b6))).map Grid.toRows)
private def box11395_11_gram30_run32 : Option (Grid 12) := box11395_11_gram30_run32Rows.map Grid.ofRows
private theorem box11395_11_gram30_run32_eq : (box11395_11_gram30_run0.bind (run row11395Orientation.signs 2 0xb32032b6)) = box11395_11_gram30_run32 := by decide +kernel

private theorem box11395_11_gram30_run : box11395_11_gram26_right.bind (run row11395Orientation.signs 34 0xb32032b6b375b08480b3b873b573b563b263b063b372b3626532603232414031b4802130431040b832b6b875b375b08480b3b873b573b563b263b063b372b3626532b480) = box11395_11_gram30_run32 :=
  run_from_eq row11395Orientation.signs 32 2 0xb32032b6b375b08480b3b873b573b563b263b063b372b3626532603232414031b4802130431040b832b6b875b375b08480b3b873b573b563b263b063b372b3626532b480 box11395_11_gram30_run0_eq (box11395_11_gram30_run32_eq)

def box11395_11_gram30 : Tree 12 := .close 34 0xb32032b6b375b08480b3b873b573b563b263b063b372b3626532603232414031b4802130431040b832b6b875b375b08480b3b873b573b563b263b063b372b3626532b480
private theorem box11395_11_gram30_checked : box11395_11_gram30.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram26_right = true :=
  Tree.checkToFrom_close_eq box11395_11_gram30_run (by decide +kernel)

def box11395_11_gram26 : Tree 12 := .split 25 0xb084b263b372b072b263b372b480b263b3724031b263b372b07243818170b26371327032b376728576538253653282712130 3 6 (84643050026030) box11395_11_gram27 box11395_11_gram30
private theorem box11395_11_gram26_checked : box11395_11_gram26.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram25_left = true :=
  Tree.checkToFrom_split_eq box11395_11_gram26_run box11395_11_gram26_left_eq box11395_11_gram26_right_eq box11395_11_gram27_checked box11395_11_gram30_checked

private def box11395_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_11_gram25_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_11_gram31_run0 : Option (Grid 12) := box11395_11_gram31_run0Rows.map Grid.ofRows
private theorem box11395_11_gram31_run0_eq : (box11395_11_gram25_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_11_gram31_run0 := by decide +kernel

private theorem box11395_11_gram31_run : box11395_11_gram25_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_11_gram31_run0 :=
  box11395_11_gram31_run0_eq

def box11395_11_gram31 : Tree 12 := .close 3 0x304140212130
private theorem box11395_11_gram31_checked : box11395_11_gram31.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram25_right = true :=
  Tree.checkToFrom_close_eq box11395_11_gram31_run (by decide +kernel)

def box11395_11_gram25 : Tree 12 := .split 1 0x6573 2 3 (53542609728488) box11395_11_gram26 box11395_11_gram31
private theorem box11395_11_gram25_checked : box11395_11_gram25.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram24_left = true :=
  Tree.checkToFrom_split_eq box11395_11_gram25_run box11395_11_gram25_left_eq box11395_11_gram25_right_eq box11395_11_gram26_checked box11395_11_gram31_checked

private theorem box11395_11_gram32_run : box11395_11_gram24_right.bind (run row11395Orientation.signs 0 0x0) = box11395_11_gram24_right :=
  run_from_zero row11395Orientation.signs 0 box11395_11_gram24_right

private def box11395_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram24_right 0 0 2 3 (53542609728488) false).map Grid.toRows)
private def box11395_11_gram32_left : Option (Grid 12) := box11395_11_gram32_leftRows.map Grid.ofRows
private theorem box11395_11_gram32_left_eq : splitChild? row11395Orientation.signs box11395_11_gram24_right 0 0 2 3 (53542609728488) false = box11395_11_gram32_left := by decide +kernel

private def box11395_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram24_right 0 0 2 3 (53542609728488) true).map Grid.toRows)
private def box11395_11_gram32_right : Option (Grid 12) := box11395_11_gram32_rightRows.map Grid.ofRows
private theorem box11395_11_gram32_right_eq : splitChild? row11395Orientation.signs box11395_11_gram24_right 0 0 2 3 (53542609728488) true = box11395_11_gram32_right := by decide +kernel

private def box11395_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_11_gram32_left.bind (run row11395Orientation.signs 20 0x32b6b285b573b372b362b263b372b362b286b2638653b3726532b276728565738253763282712130))).map Grid.toRows)
private def box11395_11_gram33_run0 : Option (Grid 12) := box11395_11_gram33_run0Rows.map Grid.ofRows
private theorem box11395_11_gram33_run0_eq : (box11395_11_gram32_left.bind (run row11395Orientation.signs 20 0x32b6b285b573b372b362b263b372b362b286b2638653b3726532b276728565738253763282712130)) = box11395_11_gram33_run0 := by decide +kernel

private theorem box11395_11_gram33_run : box11395_11_gram32_left.bind (run row11395Orientation.signs 20 0x32b6b285b573b372b362b263b372b362b286b2638653b3726532b276728565738253763282712130) = box11395_11_gram33_run0 :=
  box11395_11_gram33_run0_eq

def box11395_11_gram33 : Tree 12 := .close 20 0x32b6b285b573b372b362b263b372b362b286b2638653b3726532b276728565738253763282712130
private theorem box11395_11_gram33_checked : box11395_11_gram33.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box11395_11_gram33_run (by decide +kernel)

private def box11395_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_11_gram32_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_11_gram34_run0 : Option (Grid 12) := box11395_11_gram34_run0Rows.map Grid.ofRows
private theorem box11395_11_gram34_run0_eq : (box11395_11_gram32_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_11_gram34_run0 := by decide +kernel

private theorem box11395_11_gram34_run : box11395_11_gram32_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_11_gram34_run0 :=
  box11395_11_gram34_run0_eq

def box11395_11_gram34 : Tree 12 := .close 3 0x304140212130
private theorem box11395_11_gram34_checked : box11395_11_gram34.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box11395_11_gram34_run (by decide +kernel)

def box11395_11_gram32 : Tree 12 := .split 0 0x0 2 3 (53542609728488) box11395_11_gram33 box11395_11_gram34
private theorem box11395_11_gram32_checked : box11395_11_gram32.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram24_right = true :=
  Tree.checkToFrom_split_eq box11395_11_gram32_run box11395_11_gram32_left_eq box11395_11_gram32_right_eq box11395_11_gram33_checked box11395_11_gram34_checked

def box11395_11_gram24 : Tree 12 := .split 0 0x0 3 6 (102297059168270) box11395_11_gram25 box11395_11_gram32
private theorem box11395_11_gram24_checked : box11395_11_gram24.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram23_left = true :=
  Tree.checkToFrom_split_eq box11395_11_gram24_run box11395_11_gram24_left_eq box11395_11_gram24_right_eq box11395_11_gram25_checked box11395_11_gram32_checked

private def box11395_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_11_gram23_right.bind (run row11395Orientation.signs 1 0x7230))).map Grid.toRows)
private def box11395_11_gram35_run0 : Option (Grid 12) := box11395_11_gram35_run0Rows.map Grid.ofRows
private theorem box11395_11_gram35_run0_eq : (box11395_11_gram23_right.bind (run row11395Orientation.signs 1 0x7230)) = box11395_11_gram35_run0 := by decide +kernel

private theorem box11395_11_gram35_run : box11395_11_gram23_right.bind (run row11395Orientation.signs 1 0x7230) = box11395_11_gram35_run0 :=
  box11395_11_gram35_run0_eq

def box11395_11_gram35 : Tree 12 := .close 1 0x7230
private theorem box11395_11_gram35_checked : box11395_11_gram35.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box11395_11_gram35_run (by decide +kernel)

def box11395_11_gram23 : Tree 12 := .split 0 0x0 2 3 (81589249051879) box11395_11_gram24 box11395_11_gram35
private theorem box11395_11_gram23_checked : box11395_11_gram23.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box11395_11_gram23_run box11395_11_gram23_left_eq box11395_11_gram23_right_eq box11395_11_gram24_checked box11395_11_gram35_checked

private theorem box11395_11_gram36_run : box11395_11_gram22_right.bind (run row11395Orientation.signs 0 0x0) = box11395_11_gram22_right :=
  run_from_zero row11395Orientation.signs 0 box11395_11_gram22_right

private def box11395_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram22_right 0 0 2 3 (81589249051879) false).map Grid.toRows)
private def box11395_11_gram36_left : Option (Grid 12) := box11395_11_gram36_leftRows.map Grid.ofRows
private theorem box11395_11_gram36_left_eq : splitChild? row11395Orientation.signs box11395_11_gram22_right 0 0 2 3 (81589249051879) false = box11395_11_gram36_left := by decide +kernel

private def box11395_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram22_right 0 0 2 3 (81589249051879) true).map Grid.toRows)
private def box11395_11_gram36_right : Option (Grid 12) := box11395_11_gram36_rightRows.map Grid.ofRows
private theorem box11395_11_gram36_right_eq : splitChild? row11395Orientation.signs box11395_11_gram22_right 0 0 2 3 (81589249051879) true = box11395_11_gram36_right := by decide +kernel

private def box11395_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_11_gram36_left.bind (run row11395Orientation.signs 1 0x7253))).map Grid.toRows)
private def box11395_11_gram37_run0 : Option (Grid 12) := box11395_11_gram37_run0Rows.map Grid.ofRows
private theorem box11395_11_gram37_run0_eq : (box11395_11_gram36_left.bind (run row11395Orientation.signs 1 0x7253)) = box11395_11_gram37_run0 := by decide +kernel

private theorem box11395_11_gram37_run : box11395_11_gram36_left.bind (run row11395Orientation.signs 1 0x7253) = box11395_11_gram37_run0 :=
  box11395_11_gram37_run0_eq

private def box11395_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram37_run0 0 0 3 6 (172913095737228) false).map Grid.toRows)
private def box11395_11_gram37_left : Option (Grid 12) := box11395_11_gram37_leftRows.map Grid.ofRows
private theorem box11395_11_gram37_left_eq : splitChild? row11395Orientation.signs box11395_11_gram37_run0 0 0 3 6 (172913095737228) false = box11395_11_gram37_left := by decide +kernel

private def box11395_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram37_run0 0 0 3 6 (172913095737228) true).map Grid.toRows)
private def box11395_11_gram37_right : Option (Grid 12) := box11395_11_gram37_rightRows.map Grid.ofRows
private theorem box11395_11_gram37_right_eq : splitChild? row11395Orientation.signs box11395_11_gram37_run0 0 0 3 6 (172913095737228) true = box11395_11_gram37_right := by decide +kernel

private def box11395_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_11_gram37_left.bind (run row11395Orientation.signs 3 0xb27676837632))).map Grid.toRows)
private def box11395_11_gram38_run0 : Option (Grid 12) := box11395_11_gram38_run0Rows.map Grid.ofRows
private theorem box11395_11_gram38_run0_eq : (box11395_11_gram37_left.bind (run row11395Orientation.signs 3 0xb27676837632)) = box11395_11_gram38_run0 := by decide +kernel

private theorem box11395_11_gram38_run : box11395_11_gram37_left.bind (run row11395Orientation.signs 3 0xb27676837632) = box11395_11_gram38_run0 :=
  box11395_11_gram38_run0_eq

private def box11395_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram38_run0 0 0 2 3 (53542609728488) false).map Grid.toRows)
private def box11395_11_gram38_left : Option (Grid 12) := box11395_11_gram38_leftRows.map Grid.ofRows
private theorem box11395_11_gram38_left_eq : splitChild? row11395Orientation.signs box11395_11_gram38_run0 0 0 2 3 (53542609728488) false = box11395_11_gram38_left := by decide +kernel

private def box11395_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_11_gram38_run0 0 0 2 3 (53542609728488) true).map Grid.toRows)
private def box11395_11_gram38_right : Option (Grid 12) := box11395_11_gram38_rightRows.map Grid.ofRows
private theorem box11395_11_gram38_right_eq : splitChild? row11395Orientation.signs box11395_11_gram38_run0 0 0 2 3 (53542609728488) true = box11395_11_gram38_right := by decide +kernel

private def box11395_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_11_gram38_left.bind (run row11395Orientation.signs 13 0xb372b362b286b27672858673b27382537253b362763282712130))).map Grid.toRows)
private def box11395_11_gram39_run0 : Option (Grid 12) := box11395_11_gram39_run0Rows.map Grid.ofRows
private theorem box11395_11_gram39_run0_eq : (box11395_11_gram38_left.bind (run row11395Orientation.signs 13 0xb372b362b286b27672858673b27382537253b362763282712130)) = box11395_11_gram39_run0 := by decide +kernel

private theorem box11395_11_gram39_run : box11395_11_gram38_left.bind (run row11395Orientation.signs 13 0xb372b362b286b27672858673b27382537253b362763282712130) = box11395_11_gram39_run0 :=
  box11395_11_gram39_run0_eq

def box11395_11_gram39 : Tree 12 := .close 13 0xb372b362b286b27672858673b27382537253b362763282712130
private theorem box11395_11_gram39_checked : box11395_11_gram39.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram38_left = true :=
  Tree.checkToFrom_close_eq box11395_11_gram39_run (by decide +kernel)

private def box11395_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_11_gram38_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_11_gram40_run0 : Option (Grid 12) := box11395_11_gram40_run0Rows.map Grid.ofRows
private theorem box11395_11_gram40_run0_eq : (box11395_11_gram38_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_11_gram40_run0 := by decide +kernel

private theorem box11395_11_gram40_run : box11395_11_gram38_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_11_gram40_run0 :=
  box11395_11_gram40_run0_eq

def box11395_11_gram40 : Tree 12 := .close 3 0x304140212130
private theorem box11395_11_gram40_checked : box11395_11_gram40.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram38_right = true :=
  Tree.checkToFrom_close_eq box11395_11_gram40_run (by decide +kernel)

def box11395_11_gram38 : Tree 12 := .split 3 0xb27676837632 2 3 (53542609728488) box11395_11_gram39 box11395_11_gram40
private theorem box11395_11_gram38_checked : box11395_11_gram38.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram37_left = true :=
  Tree.checkToFrom_split_eq box11395_11_gram38_run box11395_11_gram38_left_eq box11395_11_gram38_right_eq box11395_11_gram39_checked box11395_11_gram40_checked

private def box11395_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_11_gram37_right.bind (run row11395Orientation.signs 1 0x8063))).map Grid.toRows)
private def box11395_11_gram41_run0 : Option (Grid 12) := box11395_11_gram41_run0Rows.map Grid.ofRows
private theorem box11395_11_gram41_run0_eq : (box11395_11_gram37_right.bind (run row11395Orientation.signs 1 0x8063)) = box11395_11_gram41_run0 := by decide +kernel

private theorem box11395_11_gram41_run : box11395_11_gram37_right.bind (run row11395Orientation.signs 1 0x8063) = box11395_11_gram41_run0 :=
  box11395_11_gram41_run0_eq

def box11395_11_gram41 : Tree 12 := .close 1 0x8063
private theorem box11395_11_gram41_checked : box11395_11_gram41.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram37_right = true :=
  Tree.checkToFrom_close_eq box11395_11_gram41_run (by decide +kernel)

def box11395_11_gram37 : Tree 12 := .split 1 0x7253 3 6 (172913095737228) box11395_11_gram38 box11395_11_gram41
private theorem box11395_11_gram37_checked : box11395_11_gram37.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram36_left = true :=
  Tree.checkToFrom_split_eq box11395_11_gram37_run box11395_11_gram37_left_eq box11395_11_gram37_right_eq box11395_11_gram38_checked box11395_11_gram41_checked

private def box11395_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_11_gram36_right.bind (run row11395Orientation.signs 1 0x7230))).map Grid.toRows)
private def box11395_11_gram42_run0 : Option (Grid 12) := box11395_11_gram42_run0Rows.map Grid.ofRows
private theorem box11395_11_gram42_run0_eq : (box11395_11_gram36_right.bind (run row11395Orientation.signs 1 0x7230)) = box11395_11_gram42_run0 := by decide +kernel

private theorem box11395_11_gram42_run : box11395_11_gram36_right.bind (run row11395Orientation.signs 1 0x7230) = box11395_11_gram42_run0 :=
  box11395_11_gram42_run0_eq

def box11395_11_gram42 : Tree 12 := .close 1 0x7230
private theorem box11395_11_gram42_checked : box11395_11_gram42.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box11395_11_gram42_run (by decide +kernel)

def box11395_11_gram36 : Tree 12 := .split 0 0x0 2 3 (81589249051879) box11395_11_gram37 box11395_11_gram42
private theorem box11395_11_gram36_checked : box11395_11_gram36.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box11395_11_gram36_run box11395_11_gram36_left_eq box11395_11_gram36_right_eq box11395_11_gram37_checked box11395_11_gram42_checked

def box11395_11_gram22 : Tree 12 := .split 0 0x0 3 6 (137605077452749) box11395_11_gram23 box11395_11_gram36
private theorem box11395_11_gram22_checked : box11395_11_gram22.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box11395_11_gram22_run box11395_11_gram22_left_eq box11395_11_gram22_right_eq box11395_11_gram23_checked box11395_11_gram36_checked

def box11395_11_gram0 : Tree 12 := .split 7 0x708181434381a184425381436372 3 6 (66989040883791) box11395_11_gram1 box11395_11_gram22
private theorem box11395_11_gram0_checked : box11395_11_gram0.checkToFrom row11395Orientation.signs (fun _ => false) box11395_11_start = true :=
  Tree.checkToFrom_split_eq box11395_11_gram0_run box11395_11_gram0_left_eq box11395_11_gram0_right_eq box11395_11_gram1_checked box11395_11_gram22_checked

def box11395_11 : CoherenceTree 12 := .box box11395_11_gram0

theorem box11395_11_checked : box11395_11.withAngles row11395Pattern row11395Orientation.signs row11395Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11395Pattern) (s := row11395Orientation.signs) (cuts := row11395Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box11395_11_gram0)
    box11395_11_start_eq box11395_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
