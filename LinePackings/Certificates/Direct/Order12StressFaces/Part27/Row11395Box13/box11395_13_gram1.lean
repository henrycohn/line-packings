module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Box13.Bounds

/-! # Gram checks for row 11395 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11395_13_gram1_run : box11395_13_gram0_left.bind (run row11395Orientation.signs 0 0x0) = box11395_13_gram0_left :=
  run_from_zero row11395Orientation.signs 0 box11395_13_gram0_left

private def box11395_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram0_left 0 0 3 6 (2090895571508) false).map Grid.toRows)
private def box11395_13_gram1_left : Option (Grid 12) := box11395_13_gram1_leftRows.map Grid.ofRows
private theorem box11395_13_gram1_left_eq : splitChild? row11395Orientation.signs box11395_13_gram0_left 0 0 3 6 (2090895571508) false = box11395_13_gram1_left := by decide +kernel

private def box11395_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram0_left 0 0 3 6 (2090895571508) true).map Grid.toRows)
private def box11395_13_gram1_right : Option (Grid 12) := box11395_13_gram1_rightRows.map Grid.ofRows
private theorem box11395_13_gram1_right_eq : splitChild? row11395Orientation.signs box11395_13_gram0_left 0 0 3 6 (2090895571508) true = box11395_13_gram1_right := by decide +kernel

private def box11395_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram1_left.bind (run row11395Orientation.signs 6 0x327676536532327661737653))).map Grid.toRows)
private def box11395_13_gram2_run0 : Option (Grid 12) := box11395_13_gram2_run0Rows.map Grid.ofRows
private theorem box11395_13_gram2_run0_eq : (box11395_13_gram1_left.bind (run row11395Orientation.signs 6 0x327676536532327661737653)) = box11395_13_gram2_run0 := by decide +kernel

private theorem box11395_13_gram2_run : box11395_13_gram1_left.bind (run row11395Orientation.signs 6 0x327676536532327661737653) = box11395_13_gram2_run0 :=
  box11395_13_gram2_run0_eq

private def box11395_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram2_run0 0 0 2 3 (62247869274849) false).map Grid.toRows)
private def box11395_13_gram2_left : Option (Grid 12) := box11395_13_gram2_leftRows.map Grid.ofRows
private theorem box11395_13_gram2_left_eq : splitChild? row11395Orientation.signs box11395_13_gram2_run0 0 0 2 3 (62247869274849) false = box11395_13_gram2_left := by decide +kernel

private def box11395_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram2_run0 0 0 2 3 (62247869274849) true).map Grid.toRows)
private def box11395_13_gram2_right : Option (Grid 12) := box11395_13_gram2_rightRows.map Grid.ofRows
private theorem box11395_13_gram2_right_eq : splitChild? row11395Orientation.signs box11395_13_gram2_run0 0 0 2 3 (62247869274849) true = box11395_13_gram2_right := by decide +kernel

private def box11395_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram2_left.bind (run row11395Orientation.signs 17 0xa5824381a271403181706372a1726172a27672857653825364526532703282712130))).map Grid.toRows)
private def box11395_13_gram3_run0 : Option (Grid 12) := box11395_13_gram3_run0Rows.map Grid.ofRows
private theorem box11395_13_gram3_run0_eq : (box11395_13_gram2_left.bind (run row11395Orientation.signs 17 0xa5824381a271403181706372a1726172a27672857653825364526532703282712130)) = box11395_13_gram3_run0 := by decide +kernel

private theorem box11395_13_gram3_run : box11395_13_gram2_left.bind (run row11395Orientation.signs 17 0xa5824381a271403181706372a1726172a27672857653825364526532703282712130) = box11395_13_gram3_run0 :=
  box11395_13_gram3_run0_eq

private def box11395_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram3_run0 0 0 3 6 (-30379834794778) false).map Grid.toRows)
private def box11395_13_gram3_left : Option (Grid 12) := box11395_13_gram3_leftRows.map Grid.ofRows
private theorem box11395_13_gram3_left_eq : splitChild? row11395Orientation.signs box11395_13_gram3_run0 0 0 3 6 (-30379834794778) false = box11395_13_gram3_left := by decide +kernel

private def box11395_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram3_run0 0 0 3 6 (-30379834794778) true).map Grid.toRows)
private def box11395_13_gram3_right : Option (Grid 12) := box11395_13_gram3_rightRows.map Grid.ofRows
private theorem box11395_13_gram3_right_eq : splitChild? row11395Orientation.signs box11395_13_gram3_run0 0 0 3 6 (-30379834794778) true = box11395_13_gram3_right := by decide +kernel

private def box11395_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram3_left.bind (run row11395Orientation.signs 32 0x6543436163212130321064a996b8a49861a798a6a176a4758475a783a5838673657371632163865374536453653274326132632143212130321096b861a7a365a58371632163865342534361213061a73276a176a365657376536453645265326132))).map Grid.toRows)
private def box11395_13_gram4_run0 : Option (Grid 12) := box11395_13_gram4_run0Rows.map Grid.ofRows
private theorem box11395_13_gram4_run0_eq : (box11395_13_gram3_left.bind (run row11395Orientation.signs 32 0x6543436163212130321064a996b8a49861a798a6a176a4758475a783a5838673657371632163865374536453653274326132632143212130321096b861a7a365a58371632163865342534361213061a73276a176a365657376536453645265326132)) = box11395_13_gram4_run0 := by decide +kernel

private def box11395_13_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram4_run0.bind (run row11395Orientation.signs 17 0x6543436163212130321064a996b8a49861a798a6a176a4758475a783a58386736573))).map Grid.toRows)
private def box11395_13_gram4_run32 : Option (Grid 12) := box11395_13_gram4_run32Rows.map Grid.ofRows
private theorem box11395_13_gram4_run32_eq : (box11395_13_gram4_run0.bind (run row11395Orientation.signs 17 0x6543436163212130321064a996b8a49861a798a6a176a4758475a783a58386736573)) = box11395_13_gram4_run32 := by decide +kernel

private theorem box11395_13_gram4_run : box11395_13_gram3_left.bind (run row11395Orientation.signs 49 0x6543436163212130321064a996b8a49861a798a6a176a4758475a783a5838673657371632163865374536453653274326132632143212130321096b861a7a365a58371632163865342534361213061a73276a176a365657376536453645265326132) = box11395_13_gram4_run32 :=
  run_from_eq row11395Orientation.signs 32 17 0x6543436163212130321064a996b8a49861a798a6a176a4758475a783a5838673657371632163865374536453653274326132632143212130321096b861a7a365a58371632163865342534361213061a73276a176a365657376536453645265326132 box11395_13_gram4_run0_eq (box11395_13_gram4_run32_eq)

def box11395_13_gram4 : Tree 12 := .close 49 0x6543436163212130321064a996b8a49861a798a6a176a4758475a783a5838673657371632163865374536453653274326132632143212130321096b861a7a365a58371632163865342534361213061a73276a176a365657376536453645265326132
private theorem box11395_13_gram4_checked : box11395_13_gram4.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box11395_13_gram4_run (by decide +kernel)

private def box11395_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram3_right.bind (run row11395Orientation.signs 10 0xa365a583a365a583a365a583a276a36576536532))).map Grid.toRows)
private def box11395_13_gram5_run0 : Option (Grid 12) := box11395_13_gram5_run0Rows.map Grid.ofRows
private theorem box11395_13_gram5_run0_eq : (box11395_13_gram3_right.bind (run row11395Orientation.signs 10 0xa365a583a365a583a365a583a276a36576536532)) = box11395_13_gram5_run0 := by decide +kernel

private theorem box11395_13_gram5_run : box11395_13_gram3_right.bind (run row11395Orientation.signs 10 0xa365a583a365a583a365a583a276a36576536532) = box11395_13_gram5_run0 :=
  box11395_13_gram5_run0_eq

private def box11395_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram5_run0 0 0 2 3 (44965080688588) false).map Grid.toRows)
private def box11395_13_gram5_left : Option (Grid 12) := box11395_13_gram5_leftRows.map Grid.ofRows
private theorem box11395_13_gram5_left_eq : splitChild? row11395Orientation.signs box11395_13_gram5_run0 0 0 2 3 (44965080688588) false = box11395_13_gram5_left := by decide +kernel

private def box11395_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram5_run0 0 0 2 3 (44965080688588) true).map Grid.toRows)
private def box11395_13_gram5_right : Option (Grid 12) := box11395_13_gram5_rightRows.map Grid.ofRows
private theorem box11395_13_gram5_right_eq : splitChild? row11395Orientation.signs box11395_13_gram5_run0 0 0 2 3 (44965080688588) true = box11395_13_gram5_right := by decide +kernel

private def box11395_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram5_left.bind (run row11395Orientation.signs 32 0x643143a9a4759364a58374536453436164a993a861a7a475a365a58374536453743271324321a365a58321634253432161a793b6a365a58321634253a17271324361645096b861a7a2767285a365a5838653765364538253a172506265326432713261326032503240212130))).map Grid.toRows)
private def box11395_13_gram6_run0 : Option (Grid 12) := box11395_13_gram6_run0Rows.map Grid.ofRows
private theorem box11395_13_gram6_run0_eq : (box11395_13_gram5_left.bind (run row11395Orientation.signs 32 0x643143a9a4759364a58374536453436164a993a861a7a475a365a58374536453743271324321a365a58321634253432161a793b6a365a58321634253a17271324361645096b861a7a2767285a365a5838653765364538253a172506265326432713261326032503240212130)) = box11395_13_gram6_run0 := by decide +kernel

private def box11395_13_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram6_run0.bind (run row11395Orientation.signs 22 0x643143a9a4759364a58374536453436164a993a861a7a475a365a58374536453743271324321a365a5832163))).map Grid.toRows)
private def box11395_13_gram6_run32 : Option (Grid 12) := box11395_13_gram6_run32Rows.map Grid.ofRows
private theorem box11395_13_gram6_run32_eq : (box11395_13_gram6_run0.bind (run row11395Orientation.signs 22 0x643143a9a4759364a58374536453436164a993a861a7a475a365a58374536453743271324321a365a5832163)) = box11395_13_gram6_run32 := by decide +kernel

private theorem box11395_13_gram6_run : box11395_13_gram5_left.bind (run row11395Orientation.signs 54 0x643143a9a4759364a58374536453436164a993a861a7a475a365a58374536453743271324321a365a58321634253432161a793b6a365a58321634253a17271324361645096b861a7a2767285a365a5838653765364538253a172506265326432713261326032503240212130) = box11395_13_gram6_run32 :=
  run_from_eq row11395Orientation.signs 32 22 0x643143a9a4759364a58374536453436164a993a861a7a475a365a58374536453743271324321a365a58321634253432161a793b6a365a58321634253a17271324361645096b861a7a2767285a365a5838653765364538253a172506265326432713261326032503240212130 box11395_13_gram6_run0_eq (box11395_13_gram6_run32_eq)

def box11395_13_gram6 : Tree 12 := .close 54 0x643143a9a4759364a58374536453436164a993a861a7a475a365a58374536453743271324321a365a58321634253432161a793b6a365a58321634253a17271324361645096b861a7a2767285a365a5838653765364538253a172506265326432713261326032503240212130
private theorem box11395_13_gram6_checked : box11395_13_gram6.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box11395_13_gram6_run (by decide +kernel)

private def box11395_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram5_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_13_gram7_run0 : Option (Grid 12) := box11395_13_gram7_run0Rows.map Grid.ofRows
private theorem box11395_13_gram7_run0_eq : (box11395_13_gram5_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_13_gram7_run0 := by decide +kernel

private theorem box11395_13_gram7_run : box11395_13_gram5_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_13_gram7_run0 :=
  box11395_13_gram7_run0_eq

def box11395_13_gram7 : Tree 12 := .close 3 0x304140212130
private theorem box11395_13_gram7_checked : box11395_13_gram7.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box11395_13_gram7_run (by decide +kernel)

def box11395_13_gram5 : Tree 12 := .split 10 0xa365a583a365a583a365a583a276a36576536532 2 3 (44965080688588) box11395_13_gram6 box11395_13_gram7
private theorem box11395_13_gram5_checked : box11395_13_gram5.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box11395_13_gram5_run box11395_13_gram5_left_eq box11395_13_gram5_right_eq box11395_13_gram6_checked box11395_13_gram7_checked

def box11395_13_gram3 : Tree 12 := .split 17 0xa5824381a271403181706372a1726172a27672857653825364526532703282712130 3 6 (-30379834794778) box11395_13_gram4 box11395_13_gram5
private theorem box11395_13_gram3_checked : box11395_13_gram3.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box11395_13_gram3_run box11395_13_gram3_left_eq box11395_13_gram3_right_eq box11395_13_gram4_checked box11395_13_gram5_checked

private def box11395_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram2_right.bind (run row11395Orientation.signs 4 0x2041403143212130))).map Grid.toRows)
private def box11395_13_gram8_run0 : Option (Grid 12) := box11395_13_gram8_run0Rows.map Grid.ofRows
private theorem box11395_13_gram8_run0_eq : (box11395_13_gram2_right.bind (run row11395Orientation.signs 4 0x2041403143212130)) = box11395_13_gram8_run0 := by decide +kernel

private theorem box11395_13_gram8_run : box11395_13_gram2_right.bind (run row11395Orientation.signs 4 0x2041403143212130) = box11395_13_gram8_run0 :=
  box11395_13_gram8_run0_eq

def box11395_13_gram8 : Tree 12 := .close 4 0x2041403143212130
private theorem box11395_13_gram8_checked : box11395_13_gram8.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram2_right = true :=
  Tree.checkToFrom_close_eq box11395_13_gram8_run (by decide +kernel)

def box11395_13_gram2 : Tree 12 := .split 6 0x327676536532327661737653 2 3 (62247869274849) box11395_13_gram3 box11395_13_gram8
private theorem box11395_13_gram2_checked : box11395_13_gram2.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box11395_13_gram2_run box11395_13_gram2_left_eq box11395_13_gram2_right_eq box11395_13_gram3_checked box11395_13_gram8_checked

private theorem box11395_13_gram9_run : box11395_13_gram1_right.bind (run row11395Orientation.signs 0 0x0) = box11395_13_gram1_right :=
  run_from_zero row11395Orientation.signs 0 box11395_13_gram1_right

private def box11395_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram1_right 0 0 2 3 (82195912305593) false).map Grid.toRows)
private def box11395_13_gram9_left : Option (Grid 12) := box11395_13_gram9_leftRows.map Grid.ofRows
private theorem box11395_13_gram9_left_eq : splitChild? row11395Orientation.signs box11395_13_gram1_right 0 0 2 3 (82195912305593) false = box11395_13_gram9_left := by decide +kernel

private def box11395_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram1_right 0 0 2 3 (82195912305593) true).map Grid.toRows)
private def box11395_13_gram9_right : Option (Grid 12) := box11395_13_gram9_rightRows.map Grid.ofRows
private theorem box11395_13_gram9_right_eq : splitChild? row11395Orientation.signs box11395_13_gram1_right 0 0 2 3 (82195912305593) true = box11395_13_gram9_right := by decide +kernel

private theorem box11395_13_gram10_run : box11395_13_gram9_left.bind (run row11395Orientation.signs 0 0x0) = box11395_13_gram9_left :=
  run_from_zero row11395Orientation.signs 0 box11395_13_gram9_left

private def box11395_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram9_left 0 0 3 6 (36569077282185) false).map Grid.toRows)
private def box11395_13_gram10_left : Option (Grid 12) := box11395_13_gram10_leftRows.map Grid.ofRows
private theorem box11395_13_gram10_left_eq : splitChild? row11395Orientation.signs box11395_13_gram9_left 0 0 3 6 (36569077282185) false = box11395_13_gram10_left := by decide +kernel

private def box11395_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram9_left 0 0 3 6 (36569077282185) true).map Grid.toRows)
private def box11395_13_gram10_right : Option (Grid 12) := box11395_13_gram10_rightRows.map Grid.ofRows
private theorem box11395_13_gram10_right_eq : splitChild? row11395Orientation.signs box11395_13_gram9_left 0 0 3 6 (36569077282185) true = box11395_13_gram10_right := by decide +kernel

private def box11395_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram10_left.bind (run row11395Orientation.signs 2 0x61306032))).map Grid.toRows)
private def box11395_13_gram11_run0 : Option (Grid 12) := box11395_13_gram11_run0Rows.map Grid.ofRows
private theorem box11395_13_gram11_run0_eq : (box11395_13_gram10_left.bind (run row11395Orientation.signs 2 0x61306032)) = box11395_13_gram11_run0 := by decide +kernel

private theorem box11395_13_gram11_run : box11395_13_gram10_left.bind (run row11395Orientation.signs 2 0x61306032) = box11395_13_gram11_run0 :=
  box11395_13_gram11_run0_eq

private def box11395_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram11_run0 0 0 2 3 (54939102203960) false).map Grid.toRows)
private def box11395_13_gram11_left : Option (Grid 12) := box11395_13_gram11_leftRows.map Grid.ofRows
private theorem box11395_13_gram11_left_eq : splitChild? row11395Orientation.signs box11395_13_gram11_run0 0 0 2 3 (54939102203960) false = box11395_13_gram11_left := by decide +kernel

private def box11395_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram11_run0 0 0 2 3 (54939102203960) true).map Grid.toRows)
private def box11395_13_gram11_right : Option (Grid 12) := box11395_13_gram11_rightRows.map Grid.ofRows
private theorem box11395_13_gram11_right_eq : splitChild? row11395Orientation.signs box11395_13_gram11_run0 0 0 2 3 (54939102203960) true = box11395_13_gram11_right := by decide +kernel

private def box11395_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram11_left.bind (run row11395Orientation.signs 32 0xb263b372b263b372b263b3724210b263b372b263b372b2638143b372b263b372438140318170b263b372b263b372b263b372b263b37271327032b2767285765382536452653282712130))).map Grid.toRows)
private def box11395_13_gram12_run0 : Option (Grid 12) := box11395_13_gram12_run0Rows.map Grid.ofRows
private theorem box11395_13_gram12_run0_eq : (box11395_13_gram11_left.bind (run row11395Orientation.signs 32 0xb263b372b263b372b263b3724210b263b372b263b372b2638143b372b263b372438140318170b263b372b263b372b263b372b263b37271327032b2767285765382536452653282712130)) = box11395_13_gram12_run0 := by decide +kernel

private def box11395_13_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram12_run0.bind (run row11395Orientation.signs 5 0xb263b372b263b372b263))).map Grid.toRows)
private def box11395_13_gram12_run32 : Option (Grid 12) := box11395_13_gram12_run32Rows.map Grid.ofRows
private theorem box11395_13_gram12_run32_eq : (box11395_13_gram12_run0.bind (run row11395Orientation.signs 5 0xb263b372b263b372b263)) = box11395_13_gram12_run32 := by decide +kernel

private theorem box11395_13_gram12_run : box11395_13_gram11_left.bind (run row11395Orientation.signs 37 0xb263b372b263b372b263b3724210b263b372b263b372b2638143b372b263b372438140318170b263b372b263b372b263b372b263b37271327032b2767285765382536452653282712130) = box11395_13_gram12_run32 :=
  run_from_eq row11395Orientation.signs 32 5 0xb263b372b263b372b263b3724210b263b372b263b372b2638143b372b263b372438140318170b263b372b263b372b263b372b263b37271327032b2767285765382536452653282712130 box11395_13_gram12_run0_eq (box11395_13_gram12_run32_eq)

private def box11395_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram12_run32 0 0 3 6 (19329986426846) false).map Grid.toRows)
private def box11395_13_gram12_left : Option (Grid 12) := box11395_13_gram12_leftRows.map Grid.ofRows
private theorem box11395_13_gram12_left_eq : splitChild? row11395Orientation.signs box11395_13_gram12_run32 0 0 3 6 (19329986426846) false = box11395_13_gram12_left := by decide +kernel

private def box11395_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram12_run32 0 0 3 6 (19329986426846) true).map Grid.toRows)
private def box11395_13_gram12_right : Option (Grid 12) := box11395_13_gram12_rightRows.map Grid.ofRows
private theorem box11395_13_gram12_right_eq : splitChild? row11395Orientation.signs box11395_13_gram12_run32 0 0 3 6 (19329986426846) true = box11395_13_gram12_right := by decide +kernel

private def box11395_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram12_left.bind (run row11395Orientation.signs 32 0xa4b9a365a583ba72b480a365a583b263b063b372a365b084a583b263b372a365a583b263b372a3654210a583b263b372a2714031b480a365b263b063b372a1724381a586a286b26381638653653261326032))).map Grid.toRows)
private def box11395_13_gram13_run0 : Option (Grid 12) := box11395_13_gram13_run0Rows.map Grid.ofRows
private theorem box11395_13_gram13_run0_eq : (box11395_13_gram12_left.bind (run row11395Orientation.signs 32 0xa4b9a365a583ba72b480a365a583b263b063b372a365b084a583b263b372a365a583b263b372a3654210a583b263b372a2714031b480a365b263b063b372a1724381a586a286b26381638653653261326032)) = box11395_13_gram13_run0 := by decide +kernel

private def box11395_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram13_run0.bind (run row11395Orientation.signs 9 0xa4b9a365a583ba72b480a365a583b263b063))).map Grid.toRows)
private def box11395_13_gram13_run32 : Option (Grid 12) := box11395_13_gram13_run32Rows.map Grid.ofRows
private theorem box11395_13_gram13_run32_eq : (box11395_13_gram13_run0.bind (run row11395Orientation.signs 9 0xa4b9a365a583ba72b480a365a583b263b063)) = box11395_13_gram13_run32 := by decide +kernel

private theorem box11395_13_gram13_run : box11395_13_gram12_left.bind (run row11395Orientation.signs 41 0xa4b9a365a583ba72b480a365a583b263b063b372a365b084a583b263b372a365a583b263b372a3654210a583b263b372a2714031b480a365b263b063b372a1724381a586a286b26381638653653261326032) = box11395_13_gram13_run32 :=
  run_from_eq row11395Orientation.signs 32 9 0xa4b9a365a583ba72b480a365a583b263b063b372a365b084a583b263b372a365a583b263b372a3654210a583b263b372a2714031b480a365b263b063b372a1724381a586a286b26381638653653261326032 box11395_13_gram13_run0_eq (box11395_13_gram13_run32_eq)

private def box11395_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram13_run32 0 0 2 3 (41310697153144) false).map Grid.toRows)
private def box11395_13_gram13_left : Option (Grid 12) := box11395_13_gram13_leftRows.map Grid.ofRows
private theorem box11395_13_gram13_left_eq : splitChild? row11395Orientation.signs box11395_13_gram13_run32 0 0 2 3 (41310697153144) false = box11395_13_gram13_left := by decide +kernel

private def box11395_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram13_run32 0 0 2 3 (41310697153144) true).map Grid.toRows)
private def box11395_13_gram13_right : Option (Grid 12) := box11395_13_gram13_rightRows.map Grid.ofRows
private theorem box11395_13_gram13_right_eq : splitChild? row11395Orientation.signs box11395_13_gram13_run32 0 0 2 3 (41310697153144) true = box11395_13_gram13_right := by decide +kernel

private def box11395_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram13_left.bind (run row11395Orientation.signs 32 0xb1545183b563b453b5438143b372b132432184a08170a4b9b4a9a475a065b19480b3a583b563b463b263b06364534253ba72b872b3727032a271a07140314321748064a8a286a0867285a365a5838073b263865382534253b372a1725062653271327032603250324031432140212130))).map Grid.toRows)
private def box11395_13_gram14_run0 : Option (Grid 12) := box11395_13_gram14_run0Rows.map Grid.ofRows
private theorem box11395_13_gram14_run0_eq : (box11395_13_gram13_left.bind (run row11395Orientation.signs 32 0xb1545183b563b453b5438143b372b132432184a08170a4b9b4a9a475a065b19480b3a583b563b463b263b06364534253ba72b872b3727032a271a07140314321748064a8a286a0867285a365a5838073b263865382534253b372a1725062653271327032603250324031432140212130)) = box11395_13_gram14_run0 := by decide +kernel

private def box11395_13_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram14_run0.bind (run row11395Orientation.signs 24 0xb1545183b563b453b5438143b372b132432184a08170a4b9b4a9a475a065b19480b3a583b563b463b263b06364534253))).map Grid.toRows)
private def box11395_13_gram14_run32 : Option (Grid 12) := box11395_13_gram14_run32Rows.map Grid.ofRows
private theorem box11395_13_gram14_run32_eq : (box11395_13_gram14_run0.bind (run row11395Orientation.signs 24 0xb1545183b563b453b5438143b372b132432184a08170a4b9b4a9a475a065b19480b3a583b563b463b263b06364534253)) = box11395_13_gram14_run32 := by decide +kernel

private theorem box11395_13_gram14_run : box11395_13_gram13_left.bind (run row11395Orientation.signs 56 0xb1545183b563b453b5438143b372b132432184a08170a4b9b4a9a475a065b19480b3a583b563b463b263b06364534253ba72b872b3727032a271a07140314321748064a8a286a0867285a365a5838073b263865382534253b372a1725062653271327032603250324031432140212130) = box11395_13_gram14_run32 :=
  run_from_eq row11395Orientation.signs 32 24 0xb1545183b563b453b5438143b372b132432184a08170a4b9b4a9a475a065b19480b3a583b563b463b263b06364534253ba72b872b3727032a271a07140314321748064a8a286a0867285a365a5838073b263865382534253b372a1725062653271327032603250324031432140212130 box11395_13_gram14_run0_eq (box11395_13_gram14_run32_eq)

def box11395_13_gram14 : Tree 12 := .close 56 0xb1545183b563b453b5438143b372b132432184a08170a4b9b4a9a475a065b19480b3a583b563b463b263b06364534253ba72b872b3727032a271a07140314321748064a8a286a0867285a365a5838073b263865382534253b372a1725062653271327032603250324031432140212130
private theorem box11395_13_gram14_checked : box11395_13_gram14.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box11395_13_gram14_run (by decide +kernel)

private def box11395_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram13_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_13_gram15_run0 : Option (Grid 12) := box11395_13_gram15_run0Rows.map Grid.ofRows
private theorem box11395_13_gram15_run0_eq : (box11395_13_gram13_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_13_gram15_run0 := by decide +kernel

private theorem box11395_13_gram15_run : box11395_13_gram13_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_13_gram15_run0 :=
  box11395_13_gram15_run0_eq

def box11395_13_gram15 : Tree 12 := .close 3 0x304140212130
private theorem box11395_13_gram15_checked : box11395_13_gram15.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box11395_13_gram15_run (by decide +kernel)

def box11395_13_gram13 : Tree 12 := .split 41 0xa4b9a365a583ba72b480a365a583b263b063b372a365b084a583b263b372a365a583b263b372a3654210a583b263b372a2714031b480a365b263b063b372a1724381a586a286b26381638653653261326032 2 3 (41310697153144) box11395_13_gram14 box11395_13_gram15
private theorem box11395_13_gram13_checked : box11395_13_gram13.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram12_left = true :=
  Tree.checkToFrom_split_eq box11395_13_gram13_run box11395_13_gram13_left_eq box11395_13_gram13_right_eq box11395_13_gram14_checked box11395_13_gram15_checked

private def box11395_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram12_right.bind (run row11395Orientation.signs 32 0x40a6a486a086847586a4a08480737063865376538453745364536043a062653270326032324140317480214043104210a4b964a84365426340634031b4804310a4b964a84365b0844063ba724031b4804310a4b964a84365b08480b3b263b0634063ba72b3724031b4804310a4b964a8b08480b3b263b0634063ba72b372b480a4b940b864a8b08480b3b263b063ba72b372b480a4b9b08480b3b263b063ba72b3724031b480b08480b3b263b063b3724381a0714031b480b084b263b0638143b372a1724381a286ba76a276a065b2638163506386537653b3726532643261326032))).map Grid.toRows)
private def box11395_13_gram16_run0 : Option (Grid 12) := box11395_13_gram16_run0Rows.map Grid.ofRows
private theorem box11395_13_gram16_run0_eq : (box11395_13_gram12_right.bind (run row11395Orientation.signs 32 0x40a6a486a086847586a4a08480737063865376538453745364536043a062653270326032324140317480214043104210a4b964a84365426340634031b4804310a4b964a84365b0844063ba724031b4804310a4b964a84365b08480b3b263b0634063ba72b3724031b4804310a4b964a8b08480b3b263b0634063ba72b372b480a4b940b864a8b08480b3b263b063ba72b372b480a4b9b08480b3b263b063ba72b3724031b480b08480b3b263b063b3724381a0714031b480b084b263b0638143b372a1724381a286ba76a276a065b2638163506386537653b3726532643261326032)) = box11395_13_gram16_run0 := by decide +kernel

private def box11395_13_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram16_run0.bind (run row11395Orientation.signs 32 0x40a6a486a086847586a4a08480737063865376538453745364536043a062653270326032324140317480214043104210a4b964a84365426340634031b4804310a4b964a84365b0844063ba724031b4804310a4b964a84365b08480b3b263b0634063ba72b3724031b4804310a4b964a8b08480b3b263b0634063ba72b372b480a4b940b864a8b08480b3b263b063ba72b372b480a4b9b08480b3b263b063ba72b372))).map Grid.toRows)
private def box11395_13_gram16_run32 : Option (Grid 12) := box11395_13_gram16_run32Rows.map Grid.ofRows
private theorem box11395_13_gram16_run32_eq : (box11395_13_gram16_run0.bind (run row11395Orientation.signs 32 0x40a6a486a086847586a4a08480737063865376538453745364536043a062653270326032324140317480214043104210a4b964a84365426340634031b4804310a4b964a84365b0844063ba724031b4804310a4b964a84365b08480b3b263b0634063ba72b3724031b4804310a4b964a8b08480b3b263b0634063ba72b372b480a4b940b864a8b08480b3b263b063ba72b372b480a4b9b08480b3b263b063ba72b372)) = box11395_13_gram16_run32 := by decide +kernel

private def box11395_13_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram16_run32.bind (run row11395Orientation.signs 32 0x40a6a486a086847586a4a08480737063865376538453745364536043a062653270326032324140317480214043104210a4b964a84365426340634031b4804310a4b964a84365b0844063ba724031b4804310a4b964a84365b08480b3b263b0634063))).map Grid.toRows)
private def box11395_13_gram16_run64 : Option (Grid 12) := box11395_13_gram16_run64Rows.map Grid.ofRows
private theorem box11395_13_gram16_run64_eq : (box11395_13_gram16_run32.bind (run row11395Orientation.signs 32 0x40a6a486a086847586a4a08480737063865376538453745364536043a062653270326032324140317480214043104210a4b964a84365426340634031b4804310a4b964a84365b0844063ba724031b4804310a4b964a84365b08480b3b263b0634063)) = box11395_13_gram16_run64 := by decide +kernel

private def box11395_13_gram16_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram16_run64.bind (run row11395Orientation.signs 17 0x40a6a486a086847586a4a08480737063865376538453745364536043a06265327032))).map Grid.toRows)
private def box11395_13_gram16_run96 : Option (Grid 12) := box11395_13_gram16_run96Rows.map Grid.ofRows
private theorem box11395_13_gram16_run96_eq : (box11395_13_gram16_run64.bind (run row11395Orientation.signs 17 0x40a6a486a086847586a4a08480737063865376538453745364536043a06265327032)) = box11395_13_gram16_run96 := by decide +kernel

private theorem box11395_13_gram16_run : box11395_13_gram12_right.bind (run row11395Orientation.signs 113 0x40a6a486a086847586a4a08480737063865376538453745364536043a062653270326032324140317480214043104210a4b964a84365426340634031b4804310a4b964a84365b0844063ba724031b4804310a4b964a84365b08480b3b263b0634063ba72b3724031b4804310a4b964a8b08480b3b263b0634063ba72b372b480a4b940b864a8b08480b3b263b063ba72b372b480a4b9b08480b3b263b063ba72b3724031b480b08480b3b263b063b3724381a0714031b480b084b263b0638143b372a1724381a286ba76a276a065b2638163506386537653b3726532643261326032) = box11395_13_gram16_run96 :=
  run_from_eq row11395Orientation.signs 32 81 0x40a6a486a086847586a4a08480737063865376538453745364536043a062653270326032324140317480214043104210a4b964a84365426340634031b4804310a4b964a84365b0844063ba724031b4804310a4b964a84365b08480b3b263b0634063ba72b3724031b4804310a4b964a8b08480b3b263b0634063ba72b372b480a4b940b864a8b08480b3b263b063ba72b372b480a4b9b08480b3b263b063ba72b3724031b480b08480b3b263b063b3724381a0714031b480b084b263b0638143b372a1724381a286ba76a276a065b2638163506386537653b3726532643261326032 box11395_13_gram16_run0_eq (run_from_eq row11395Orientation.signs 32 49 0x40a6a486a086847586a4a08480737063865376538453745364536043a062653270326032324140317480214043104210a4b964a84365426340634031b4804310a4b964a84365b0844063ba724031b4804310a4b964a84365b08480b3b263b0634063ba72b3724031b4804310a4b964a8b08480b3b263b0634063ba72b372b480a4b940b864a8b08480b3b263b063ba72b372b480a4b9b08480b3b263b063ba72b372 box11395_13_gram16_run32_eq (run_from_eq row11395Orientation.signs 32 17 0x40a6a486a086847586a4a08480737063865376538453745364536043a062653270326032324140317480214043104210a4b964a84365426340634031b4804310a4b964a84365b0844063ba724031b4804310a4b964a84365b08480b3b263b0634063 box11395_13_gram16_run64_eq (box11395_13_gram16_run96_eq)))

def box11395_13_gram16 : Tree 12 := .close 113 0x40a6a486a086847586a4a08480737063865376538453745364536043a062653270326032324140317480214043104210a4b964a84365426340634031b4804310a4b964a84365b0844063ba724031b4804310a4b964a84365b08480b3b263b0634063ba72b3724031b4804310a4b964a8b08480b3b263b0634063ba72b372b480a4b940b864a8b08480b3b263b063ba72b372b480a4b9b08480b3b263b063ba72b3724031b480b08480b3b263b063b3724381a0714031b480b084b263b0638143b372a1724381a286ba76a276a065b2638163506386537653b3726532643261326032
private theorem box11395_13_gram16_checked : box11395_13_gram16.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram12_right = true :=
  Tree.checkToFrom_close_eq box11395_13_gram16_run (by decide +kernel)

def box11395_13_gram12 : Tree 12 := .split 37 0xb263b372b263b372b263b3724210b263b372b263b372b2638143b372b263b372438140318170b263b372b263b372b263b372b263b37271327032b2767285765382536452653282712130 3 6 (19329986426846) box11395_13_gram13 box11395_13_gram16
private theorem box11395_13_gram12_checked : box11395_13_gram12.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram11_left = true :=
  Tree.checkToFrom_split_eq box11395_13_gram12_run box11395_13_gram12_left_eq box11395_13_gram12_right_eq box11395_13_gram13_checked box11395_13_gram16_checked

private def box11395_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram11_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_13_gram17_run0 : Option (Grid 12) := box11395_13_gram17_run0Rows.map Grid.ofRows
private theorem box11395_13_gram17_run0_eq : (box11395_13_gram11_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_13_gram17_run0 := by decide +kernel

private theorem box11395_13_gram17_run : box11395_13_gram11_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_13_gram17_run0 :=
  box11395_13_gram17_run0_eq

def box11395_13_gram17 : Tree 12 := .close 3 0x304140212130
private theorem box11395_13_gram17_checked : box11395_13_gram17.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box11395_13_gram17_run (by decide +kernel)

def box11395_13_gram11 : Tree 12 := .split 2 0x61306032 2 3 (54939102203960) box11395_13_gram12 box11395_13_gram17
private theorem box11395_13_gram11_checked : box11395_13_gram11.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box11395_13_gram11_run box11395_13_gram11_left_eq box11395_13_gram11_right_eq box11395_13_gram12_checked box11395_13_gram17_checked

private theorem box11395_13_gram18_run : box11395_13_gram10_right.bind (run row11395Orientation.signs 0 0x0) = box11395_13_gram10_right :=
  run_from_zero row11395Orientation.signs 0 box11395_13_gram10_right

private def box11395_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram10_right 0 0 2 3 (54939102203960) false).map Grid.toRows)
private def box11395_13_gram18_left : Option (Grid 12) := box11395_13_gram18_leftRows.map Grid.ofRows
private theorem box11395_13_gram18_left_eq : splitChild? row11395Orientation.signs box11395_13_gram10_right 0 0 2 3 (54939102203960) false = box11395_13_gram18_left := by decide +kernel

private def box11395_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram10_right 0 0 2 3 (54939102203960) true).map Grid.toRows)
private def box11395_13_gram18_right : Option (Grid 12) := box11395_13_gram18_rightRows.map Grid.ofRows
private theorem box11395_13_gram18_right_eq : splitChild? row11395Orientation.signs box11395_13_gram10_right 0 0 2 3 (54939102203960) true = box11395_13_gram18_right := by decide +kernel

private def box11395_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram18_left.bind (run row11395Orientation.signs 5 0xb2767285825382712130))).map Grid.toRows)
private def box11395_13_gram19_run0 : Option (Grid 12) := box11395_13_gram19_run0Rows.map Grid.ofRows
private theorem box11395_13_gram19_run0_eq : (box11395_13_gram18_left.bind (run row11395Orientation.signs 5 0xb2767285825382712130)) = box11395_13_gram19_run0 := by decide +kernel

private theorem box11395_13_gram19_run : box11395_13_gram18_left.bind (run row11395Orientation.signs 5 0xb2767285825382712130) = box11395_13_gram19_run0 :=
  box11395_13_gram19_run0_eq

private def box11395_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram19_run0 0 0 3 6 (53808168137524) false).map Grid.toRows)
private def box11395_13_gram19_left : Option (Grid 12) := box11395_13_gram19_leftRows.map Grid.ofRows
private theorem box11395_13_gram19_left_eq : splitChild? row11395Orientation.signs box11395_13_gram19_run0 0 0 3 6 (53808168137524) false = box11395_13_gram19_left := by decide +kernel

private def box11395_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram19_run0 0 0 3 6 (53808168137524) true).map Grid.toRows)
private def box11395_13_gram19_right : Option (Grid 12) := box11395_13_gram19_rightRows.map Grid.ofRows
private theorem box11395_13_gram19_right_eq : splitChild? row11395Orientation.signs box11395_13_gram19_run0 0 0 3 6 (53808168137524) true = box11395_13_gram19_right := by decide +kernel

private def box11395_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram19_left.bind (run row11395Orientation.signs 32 0x4031431040b8b08480b3b063b3724031b480431040b8b08480b3b263b063b372b480b084b263b063b372b263b372b263b3724031b263b372b263b372b263b372b263b372b263b3726032))).map Grid.toRows)
private def box11395_13_gram20_run0 : Option (Grid 12) := box11395_13_gram20_run0Rows.map Grid.ofRows
private theorem box11395_13_gram20_run0_eq : (box11395_13_gram19_left.bind (run row11395Orientation.signs 32 0x4031431040b8b08480b3b063b3724031b480431040b8b08480b3b263b063b372b480b084b263b063b372b263b372b263b3724031b263b372b263b372b263b372b263b372b263b3726032)) = box11395_13_gram20_run0 := by decide +kernel

private def box11395_13_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram20_run0.bind (run row11395Orientation.signs 5 0x4031431040b8b08480b3))).map Grid.toRows)
private def box11395_13_gram20_run32 : Option (Grid 12) := box11395_13_gram20_run32Rows.map Grid.ofRows
private theorem box11395_13_gram20_run32_eq : (box11395_13_gram20_run0.bind (run row11395Orientation.signs 5 0x4031431040b8b08480b3)) = box11395_13_gram20_run32 := by decide +kernel

private theorem box11395_13_gram20_run : box11395_13_gram19_left.bind (run row11395Orientation.signs 37 0x4031431040b8b08480b3b063b3724031b480431040b8b08480b3b263b063b372b480b084b263b063b372b263b372b263b3724031b263b372b263b372b263b372b263b372b263b3726032) = box11395_13_gram20_run32 :=
  run_from_eq row11395Orientation.signs 32 5 0x4031431040b8b08480b3b063b3724031b480431040b8b08480b3b263b063b372b480b084b263b063b372b263b372b263b3724031b263b372b263b372b263b372b263b372b263b3726032 box11395_13_gram20_run0_eq (box11395_13_gram20_run32_eq)

private def box11395_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram20_run32 0 0 2 3 (41310697153144) false).map Grid.toRows)
private def box11395_13_gram20_left : Option (Grid 12) := box11395_13_gram20_leftRows.map Grid.ofRows
private theorem box11395_13_gram20_left_eq : splitChild? row11395Orientation.signs box11395_13_gram20_run32 0 0 2 3 (41310697153144) false = box11395_13_gram20_left := by decide +kernel

private def box11395_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram20_run32 0 0 2 3 (41310697153144) true).map Grid.toRows)
private def box11395_13_gram20_right : Option (Grid 12) := box11395_13_gram20_rightRows.map Grid.ofRows
private theorem box11395_13_gram20_right_eq : splitChild? row11395Orientation.signs box11395_13_gram20_run32 0 0 2 3 (41310697153144) true = box11395_13_gram20_right := by decide +kernel

private def box11395_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram20_left.bind (run row11395Orientation.signs 26 0xb4a9ba86b475a475ba83b5637453b872b372a36243217480a586a2867285b263865382534253b372653270324031432121304210))).map Grid.toRows)
private def box11395_13_gram21_run0 : Option (Grid 12) := box11395_13_gram21_run0Rows.map Grid.ofRows
private theorem box11395_13_gram21_run0_eq : (box11395_13_gram20_left.bind (run row11395Orientation.signs 26 0xb4a9ba86b475a475ba83b5637453b872b372a36243217480a586a2867285b263865382534253b372653270324031432121304210)) = box11395_13_gram21_run0 := by decide +kernel

private theorem box11395_13_gram21_run : box11395_13_gram20_left.bind (run row11395Orientation.signs 26 0xb4a9ba86b475a475ba83b5637453b872b372a36243217480a586a2867285b263865382534253b372653270324031432121304210) = box11395_13_gram21_run0 :=
  box11395_13_gram21_run0_eq

def box11395_13_gram21 : Tree 12 := .close 26 0xb4a9ba86b475a475ba83b5637453b872b372a36243217480a586a2867285b263865382534253b372653270324031432121304210
private theorem box11395_13_gram21_checked : box11395_13_gram21.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box11395_13_gram21_run (by decide +kernel)

private def box11395_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram20_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_13_gram22_run0 : Option (Grid 12) := box11395_13_gram22_run0Rows.map Grid.ofRows
private theorem box11395_13_gram22_run0_eq : (box11395_13_gram20_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_13_gram22_run0 := by decide +kernel

private theorem box11395_13_gram22_run : box11395_13_gram20_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_13_gram22_run0 :=
  box11395_13_gram22_run0_eq

def box11395_13_gram22 : Tree 12 := .close 3 0x304140212130
private theorem box11395_13_gram22_checked : box11395_13_gram22.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box11395_13_gram22_run (by decide +kernel)

def box11395_13_gram20 : Tree 12 := .split 37 0x4031431040b8b08480b3b063b3724031b480431040b8b08480b3b263b063b372b480b084b263b063b372b263b372b263b3724031b263b372b263b372b263b372b263b372b263b3726032 2 3 (41310697153144) box11395_13_gram21 box11395_13_gram22
private theorem box11395_13_gram20_checked : box11395_13_gram20.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box11395_13_gram20_run box11395_13_gram20_left_eq box11395_13_gram20_right_eq box11395_13_gram21_checked box11395_13_gram22_checked

private def box11395_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram19_right.bind (run row11395Orientation.signs 32 0x4031431040b8b08480b3b063b3724031b480431040b84031b480431040b8b08480b3b263b063b3724031b480431040b880b3b263b063b372b263b372b480b263b063b372b084b263b372b263b063b3724031b263b3726032))).map Grid.toRows)
private def box11395_13_gram23_run0 : Option (Grid 12) := box11395_13_gram23_run0Rows.map Grid.ofRows
private theorem box11395_13_gram23_run0_eq : (box11395_13_gram19_right.bind (run row11395Orientation.signs 32 0x4031431040b8b08480b3b063b3724031b480431040b84031b480431040b8b08480b3b263b063b3724031b480431040b880b3b263b063b372b263b372b480b263b063b372b084b263b372b263b063b3724031b263b3726032)) = box11395_13_gram23_run0 := by decide +kernel

private def box11395_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram23_run0.bind (run row11395Orientation.signs 12 0x4031431040b8b08480b3b063b3724031b480431040b84031))).map Grid.toRows)
private def box11395_13_gram23_run32 : Option (Grid 12) := box11395_13_gram23_run32Rows.map Grid.ofRows
private theorem box11395_13_gram23_run32_eq : (box11395_13_gram23_run0.bind (run row11395Orientation.signs 12 0x4031431040b8b08480b3b063b3724031b480431040b84031)) = box11395_13_gram23_run32 := by decide +kernel

private theorem box11395_13_gram23_run : box11395_13_gram19_right.bind (run row11395Orientation.signs 44 0x4031431040b8b08480b3b063b3724031b480431040b84031b480431040b8b08480b3b263b063b3724031b480431040b880b3b263b063b372b263b372b480b263b063b372b084b263b372b263b063b3724031b263b3726032) = box11395_13_gram23_run32 :=
  run_from_eq row11395Orientation.signs 32 12 0x4031431040b8b08480b3b063b3724031b480431040b84031b480431040b8b08480b3b263b063b3724031b480431040b880b3b263b063b372b263b372b480b263b063b372b084b263b372b263b063b3724031b263b3726032 box11395_13_gram23_run0_eq (box11395_13_gram23_run32_eq)

private def box11395_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram23_run32 0 0 2 3 (41310697153144) false).map Grid.toRows)
private def box11395_13_gram23_left : Option (Grid 12) := box11395_13_gram23_leftRows.map Grid.ofRows
private theorem box11395_13_gram23_left_eq : splitChild? row11395Orientation.signs box11395_13_gram23_run32 0 0 2 3 (41310697153144) false = box11395_13_gram23_left := by decide +kernel

private def box11395_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram23_run32 0 0 2 3 (41310697153144) true).map Grid.toRows)
private def box11395_13_gram23_right : Option (Grid 12) := box11395_13_gram23_rightRows.map Grid.ofRows
private theorem box11395_13_gram23_right_eq : splitChild? row11395Orientation.signs box11395_13_gram23_run32 0 0 2 3 (41310697153144) true = box11395_13_gram23_right := by decide +kernel

private def box11395_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram23_left.bind (run row11395Orientation.signs 32 0xb543b3724310b4a940b8b475a4758475b08480b3ba83b563b2637453b872b372b072a3627032403143217480a586a28674b57285b563b263865382534253b372b53265327032432121304210))).map Grid.toRows)
private def box11395_13_gram24_run0 : Option (Grid 12) := box11395_13_gram24_run0Rows.map Grid.ofRows
private theorem box11395_13_gram24_run0_eq : (box11395_13_gram23_left.bind (run row11395Orientation.signs 32 0xb543b3724310b4a940b8b475a4758475b08480b3ba83b563b2637453b872b372b072a3627032403143217480a586a28674b57285b563b263865382534253b372b53265327032432121304210)) = box11395_13_gram24_run0 := by decide +kernel

private def box11395_13_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram24_run0.bind (run row11395Orientation.signs 6 0xb543b3724310b4a940b8b475))).map Grid.toRows)
private def box11395_13_gram24_run32 : Option (Grid 12) := box11395_13_gram24_run32Rows.map Grid.ofRows
private theorem box11395_13_gram24_run32_eq : (box11395_13_gram24_run0.bind (run row11395Orientation.signs 6 0xb543b3724310b4a940b8b475)) = box11395_13_gram24_run32 := by decide +kernel

private theorem box11395_13_gram24_run : box11395_13_gram23_left.bind (run row11395Orientation.signs 38 0xb543b3724310b4a940b8b475a4758475b08480b3ba83b563b2637453b872b372b072a3627032403143217480a586a28674b57285b563b263865382534253b372b53265327032432121304210) = box11395_13_gram24_run32 :=
  run_from_eq row11395Orientation.signs 32 6 0xb543b3724310b4a940b8b475a4758475b08480b3ba83b563b2637453b872b372b072a3627032403143217480a586a28674b57285b563b263865382534253b372b53265327032432121304210 box11395_13_gram24_run0_eq (box11395_13_gram24_run32_eq)

def box11395_13_gram24 : Tree 12 := .close 38 0xb543b3724310b4a940b8b475a4758475b08480b3ba83b563b2637453b872b372b072a3627032403143217480a586a28674b57285b563b263865382534253b372b53265327032432121304210
private theorem box11395_13_gram24_checked : box11395_13_gram24.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box11395_13_gram24_run (by decide +kernel)

private def box11395_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram23_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_13_gram25_run0 : Option (Grid 12) := box11395_13_gram25_run0Rows.map Grid.ofRows
private theorem box11395_13_gram25_run0_eq : (box11395_13_gram23_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_13_gram25_run0 := by decide +kernel

private theorem box11395_13_gram25_run : box11395_13_gram23_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_13_gram25_run0 :=
  box11395_13_gram25_run0_eq

def box11395_13_gram25 : Tree 12 := .close 3 0x304140212130
private theorem box11395_13_gram25_checked : box11395_13_gram25.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box11395_13_gram25_run (by decide +kernel)

def box11395_13_gram23 : Tree 12 := .split 44 0x4031431040b8b08480b3b063b3724031b480431040b84031b480431040b8b08480b3b263b063b3724031b480431040b880b3b263b063b372b263b372b480b263b063b372b084b263b372b263b063b3724031b263b3726032 2 3 (41310697153144) box11395_13_gram24 box11395_13_gram25
private theorem box11395_13_gram23_checked : box11395_13_gram23.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box11395_13_gram23_run box11395_13_gram23_left_eq box11395_13_gram23_right_eq box11395_13_gram24_checked box11395_13_gram25_checked

def box11395_13_gram19 : Tree 12 := .split 5 0xb2767285825382712130 3 6 (53808168137524) box11395_13_gram20 box11395_13_gram23
private theorem box11395_13_gram19_checked : box11395_13_gram19.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box11395_13_gram19_run box11395_13_gram19_left_eq box11395_13_gram19_right_eq box11395_13_gram20_checked box11395_13_gram23_checked

private def box11395_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram18_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_13_gram26_run0 : Option (Grid 12) := box11395_13_gram26_run0Rows.map Grid.ofRows
private theorem box11395_13_gram26_run0_eq : (box11395_13_gram18_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_13_gram26_run0 := by decide +kernel

private theorem box11395_13_gram26_run : box11395_13_gram18_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_13_gram26_run0 :=
  box11395_13_gram26_run0_eq

def box11395_13_gram26 : Tree 12 := .close 3 0x304140212130
private theorem box11395_13_gram26_checked : box11395_13_gram26.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box11395_13_gram26_run (by decide +kernel)

def box11395_13_gram18 : Tree 12 := .split 0 0x0 2 3 (54939102203960) box11395_13_gram19 box11395_13_gram26
private theorem box11395_13_gram18_checked : box11395_13_gram18.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box11395_13_gram18_run box11395_13_gram18_left_eq box11395_13_gram18_right_eq box11395_13_gram19_checked box11395_13_gram26_checked

def box11395_13_gram10 : Tree 12 := .split 0 0x0 3 6 (36569077282185) box11395_13_gram11 box11395_13_gram18
private theorem box11395_13_gram10_checked : box11395_13_gram10.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box11395_13_gram10_run box11395_13_gram10_left_eq box11395_13_gram10_right_eq box11395_13_gram11_checked box11395_13_gram18_checked

private def box11395_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram9_right.bind (run row11395Orientation.signs 1 0x7230))).map Grid.toRows)
private def box11395_13_gram27_run0 : Option (Grid 12) := box11395_13_gram27_run0Rows.map Grid.ofRows
private theorem box11395_13_gram27_run0_eq : (box11395_13_gram9_right.bind (run row11395Orientation.signs 1 0x7230)) = box11395_13_gram27_run0 := by decide +kernel

private theorem box11395_13_gram27_run : box11395_13_gram9_right.bind (run row11395Orientation.signs 1 0x7230) = box11395_13_gram27_run0 :=
  box11395_13_gram27_run0_eq

def box11395_13_gram27 : Tree 12 := .close 1 0x7230
private theorem box11395_13_gram27_checked : box11395_13_gram27.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box11395_13_gram27_run (by decide +kernel)

def box11395_13_gram9 : Tree 12 := .split 0 0x0 2 3 (82195912305593) box11395_13_gram10 box11395_13_gram27
private theorem box11395_13_gram9_checked : box11395_13_gram9.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box11395_13_gram9_run box11395_13_gram9_left_eq box11395_13_gram9_right_eq box11395_13_gram10_checked box11395_13_gram27_checked

def box11395_13_gram1 : Tree 12 := .split 0 0x0 3 6 (2090895571508) box11395_13_gram2 box11395_13_gram9
theorem box11395_13_gram1_checked : box11395_13_gram1.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box11395_13_gram1_run box11395_13_gram1_left_eq box11395_13_gram1_right_eq box11395_13_gram2_checked box11395_13_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
