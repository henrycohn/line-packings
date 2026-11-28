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
private def box27686_29_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram744_left.bind (run row27686Orientation.signs 8 0x84939831403132709143537143717031))).map Grid.toRows)
private def box27686_29_gram745_run0 : Option (Grid 12) := box27686_29_gram745_run0Rows.map Grid.ofRows
private theorem box27686_29_gram745_run0_eq : (box27686_29_gram744_left.bind (run row27686Orientation.signs 8 0x84939831403132709143537143717031)) = box27686_29_gram745_run0 := by decide +kernel

private theorem box27686_29_gram745_run : box27686_29_gram744_left.bind (run row27686Orientation.signs 8 0x84939831403132709143537143717031) = box27686_29_gram745_run0 :=
  box27686_29_gram745_run0_eq

private def box27686_29_gram745_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram745_run0 0 0 1 10 (130234901195555) false).map Grid.toRows)
private def box27686_29_gram745_left : Option (Grid 12) := box27686_29_gram745_leftRows.map Grid.ofRows
private theorem box27686_29_gram745_left_eq : splitChild? row27686Orientation.signs box27686_29_gram745_run0 0 0 1 10 (130234901195555) false = box27686_29_gram745_left := by decide +kernel

private def box27686_29_gram745_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram745_run0 0 0 1 10 (130234901195555) true).map Grid.toRows)
private def box27686_29_gram745_right : Option (Grid 12) := box27686_29_gram745_rightRows.map Grid.ofRows
private theorem box27686_29_gram745_right_eq : splitChild? row27686Orientation.signs box27686_29_gram745_run0 0 0 1 10 (130234901195555) true = box27686_29_gram745_right := by decide +kernel

private def box27686_29_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram745_left.bind (run row27686Orientation.signs 12 0x6320605284715041a94087a35273a07375a154a1a471a371))).map Grid.toRows)
private def box27686_29_gram746_run0 : Option (Grid 12) := box27686_29_gram746_run0Rows.map Grid.ofRows
private theorem box27686_29_gram746_run0_eq : (box27686_29_gram745_left.bind (run row27686Orientation.signs 12 0x6320605284715041a94087a35273a07375a154a1a471a371)) = box27686_29_gram746_run0 := by decide +kernel

private theorem box27686_29_gram746_run : box27686_29_gram745_left.bind (run row27686Orientation.signs 12 0x6320605284715041a94087a35273a07375a154a1a471a371) = box27686_29_gram746_run0 :=
  box27686_29_gram746_run0_eq

private def box27686_29_gram746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram746_run0 0 0 3 7 (-19732024956193) false).map Grid.toRows)
private def box27686_29_gram746_left : Option (Grid 12) := box27686_29_gram746_leftRows.map Grid.ofRows
private theorem box27686_29_gram746_left_eq : splitChild? row27686Orientation.signs box27686_29_gram746_run0 0 0 3 7 (-19732024956193) false = box27686_29_gram746_left := by decide +kernel

private def box27686_29_gram746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram746_run0 0 0 3 7 (-19732024956193) true).map Grid.toRows)
private def box27686_29_gram746_right : Option (Grid 12) := box27686_29_gram746_rightRows.map Grid.ofRows
private theorem box27686_29_gram746_right_eq : splitChild? row27686Orientation.signs box27686_29_gram746_run0 0 0 3 7 (-19732024956193) true = box27686_29_gram746_right := by decide +kernel

private def box27686_29_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram746_left.bind (run row27686Orientation.signs 29 0xa675763296a161a5a6758493a9839873a6536352a9409840974090a3a983527380738471a04197314031327087a375a39143a371537143717031))).map Grid.toRows)
private def box27686_29_gram747_run0 : Option (Grid 12) := box27686_29_gram747_run0Rows.map Grid.ofRows
private theorem box27686_29_gram747_run0_eq : (box27686_29_gram746_left.bind (run row27686Orientation.signs 29 0xa675763296a161a5a6758493a9839873a6536352a9409840974090a3a983527380738471a04197314031327087a375a39143a371537143717031)) = box27686_29_gram747_run0 := by decide +kernel

private theorem box27686_29_gram747_run : box27686_29_gram746_left.bind (run row27686Orientation.signs 29 0xa675763296a161a5a6758493a9839873a6536352a9409840974090a3a983527380738471a04197314031327087a375a39143a371537143717031) = box27686_29_gram747_run0 :=
  box27686_29_gram747_run0_eq

private def box27686_29_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram747_run0 0 0 1 7 (-91202914284632) false).map Grid.toRows)
private def box27686_29_gram747_left : Option (Grid 12) := box27686_29_gram747_leftRows.map Grid.ofRows
private theorem box27686_29_gram747_left_eq : splitChild? row27686Orientation.signs box27686_29_gram747_run0 0 0 1 7 (-91202914284632) false = box27686_29_gram747_left := by decide +kernel

private def box27686_29_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram747_run0 0 0 1 7 (-91202914284632) true).map Grid.toRows)
private def box27686_29_gram747_right : Option (Grid 12) := box27686_29_gram747_rightRows.map Grid.ofRows
private theorem box27686_29_gram747_right_eq : splitChild? row27686Orientation.signs box27686_29_gram747_run0 0 0 1 7 (-91202914284632) true = box27686_29_gram747_right := by decide +kernel

private def box27686_29_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram747_left.bind (run row27686Orientation.signs 32 0x9560961061a960a996b895b861a5a68585a390a3987396739573857391735073a653769263526052857153718741a041862182703270a940974086b961a597a387a396a392a380a38493a983a2738273527381732173a07380735073a653635275a1a471a37163715371437187417031))).map Grid.toRows)
private def box27686_29_gram748_run0 : Option (Grid 12) := box27686_29_gram748_run0Rows.map Grid.ofRows
private theorem box27686_29_gram748_run0_eq : (box27686_29_gram747_left.bind (run row27686Orientation.signs 32 0x9560961061a960a996b895b861a5a68585a390a3987396739573857391735073a653769263526052857153718741a041862182703270a940974086b961a597a387a396a392a380a38493a983a2738273527381732173a07380735073a653635275a1a471a37163715371437187417031)) = box27686_29_gram748_run0 := by decide +kernel

private def box27686_29_gram748_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram748_run0.bind (run row27686Orientation.signs 24 0x9560961061a960a996b895b861a5a68585a390a3987396739573857391735073a653769263526052857153718741a041))).map Grid.toRows)
private def box27686_29_gram748_run32 : Option (Grid 12) := box27686_29_gram748_run32Rows.map Grid.ofRows
private theorem box27686_29_gram748_run32_eq : (box27686_29_gram748_run0.bind (run row27686Orientation.signs 24 0x9560961061a960a996b895b861a5a68585a390a3987396739573857391735073a653769263526052857153718741a041)) = box27686_29_gram748_run32 := by decide +kernel

private theorem box27686_29_gram748_run : box27686_29_gram747_left.bind (run row27686Orientation.signs 56 0x9560961061a960a996b895b861a5a68585a390a3987396739573857391735073a653769263526052857153718741a041862182703270a940974086b961a597a387a396a392a380a38493a983a2738273527381732173a07380735073a653635275a1a471a37163715371437187417031) = box27686_29_gram748_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x9560961061a960a996b895b861a5a68585a390a3987396739573857391735073a653769263526052857153718741a041862182703270a940974086b961a597a387a396a392a380a38493a983a2738273527381732173a07380735073a653635275a1a471a37163715371437187417031 box27686_29_gram748_run0_eq (box27686_29_gram748_run32_eq)

def box27686_29_gram748 : Tree 12 := .close 56 0x9560961061a960a996b895b861a5a68585a390a3987396739573857391735073a653769263526052857153718741a041862182703270a940974086b961a597a387a396a392a380a38493a983a2738273527381732173a07380735073a653635275a1a471a37163715371437187417031
private theorem box27686_29_gram748_checked : box27686_29_gram748.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram747_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram748_run (by decide +kernel)

private def box27686_29_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram747_right.bind (run row27686Orientation.signs 32 0xa165a693618263528261a94086b996b8529696a586a561a596a385a392a382a3987395738573a2738273527381732173a653635296a153718741a04140313270a940974097a387a375a38493a983527375a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_29_gram749_run0 : Option (Grid 12) := box27686_29_gram749_run0Rows.map Grid.ofRows
private theorem box27686_29_gram749_run0_eq : (box27686_29_gram747_right.bind (run row27686Orientation.signs 32 0xa165a693618263528261a94086b996b8529696a586a561a596a385a392a382a3987395738573a2738273527381732173a653635296a153718741a04140313270a940974097a387a375a38493a983527375a1a471a3716371537143717031)) = box27686_29_gram749_run0 := by decide +kernel

private def box27686_29_gram749_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram749_run0.bind (run row27686Orientation.signs 15 0xa165a693618263528261a94086b996b8529696a586a561a596a385a392a3))).map Grid.toRows)
private def box27686_29_gram749_run32 : Option (Grid 12) := box27686_29_gram749_run32Rows.map Grid.ofRows
private theorem box27686_29_gram749_run32_eq : (box27686_29_gram749_run0.bind (run row27686Orientation.signs 15 0xa165a693618263528261a94086b996b8529696a586a561a596a385a392a3)) = box27686_29_gram749_run32 := by decide +kernel

private theorem box27686_29_gram749_run : box27686_29_gram747_right.bind (run row27686Orientation.signs 47 0xa165a693618263528261a94086b996b8529696a586a561a596a385a392a382a3987395738573a2738273527381732173a653635296a153718741a04140313270a940974097a387a375a38493a983527375a1a471a3716371537143717031) = box27686_29_gram749_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xa165a693618263528261a94086b996b8529696a586a561a596a385a392a382a3987395738573a2738273527381732173a653635296a153718741a04140313270a940974097a387a375a38493a983527375a1a471a3716371537143717031 box27686_29_gram749_run0_eq (box27686_29_gram749_run32_eq)

def box27686_29_gram749 : Tree 12 := .close 47 0xa165a693618263528261a94086b996b8529696a586a561a596a385a392a382a3987395738573a2738273527381732173a653635296a153718741a04140313270a940974097a387a375a38493a983527375a1a471a3716371537143717031
private theorem box27686_29_gram749_checked : box27686_29_gram749.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram747_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram749_run (by decide +kernel)

def box27686_29_gram747 : Tree 12 := .split 29 0xa675763296a161a5a6758493a9839873a6536352a9409840974090a3a983527380738471a04197314031327087a375a39143a371537143717031 1 7 (-91202914284632) box27686_29_gram748 box27686_29_gram749
private theorem box27686_29_gram747_checked : box27686_29_gram747.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram746_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram747_run box27686_29_gram747_left_eq box27686_29_gram747_right_eq box27686_29_gram748_checked box27686_29_gram749_checked

private def box27686_29_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram746_right.bind (run row27686Orientation.signs 24 0x96a1a675763261a58173a653635287938493a9839873527332709840974087a390a380a3a983a0738073a37197317031))).map Grid.toRows)
private def box27686_29_gram750_run0 : Option (Grid 12) := box27686_29_gram750_run0Rows.map Grid.ofRows
private theorem box27686_29_gram750_run0_eq : (box27686_29_gram746_right.bind (run row27686Orientation.signs 24 0x96a1a675763261a58173a653635287938493a9839873527332709840974087a390a380a3a983a0738073a37197317031)) = box27686_29_gram750_run0 := by decide +kernel

private theorem box27686_29_gram750_run : box27686_29_gram746_right.bind (run row27686Orientation.signs 24 0x96a1a675763261a58173a653635287938493a9839873527332709840974087a390a380a3a983a0738073a37197317031) = box27686_29_gram750_run0 :=
  box27686_29_gram750_run0_eq

private def box27686_29_gram750_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram750_run0 0 0 1 7 (-91202914284632) false).map Grid.toRows)
private def box27686_29_gram750_left : Option (Grid 12) := box27686_29_gram750_leftRows.map Grid.ofRows
private theorem box27686_29_gram750_left_eq : splitChild? row27686Orientation.signs box27686_29_gram750_run0 0 0 1 7 (-91202914284632) false = box27686_29_gram750_left := by decide +kernel

private def box27686_29_gram750_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram750_run0 0 0 1 7 (-91202914284632) true).map Grid.toRows)
private def box27686_29_gram750_right : Option (Grid 12) := box27686_29_gram750_rightRows.map Grid.ofRows
private theorem box27686_29_gram750_right_eq : splitChild? row27686Orientation.signs box27686_29_gram750_run0 0 0 1 7 (-91202914284632) true = box27686_29_gram750_right := by decide +kernel

private def box27686_29_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram750_left.bind (run row27686Orientation.signs 32 0x98b696a5a675957498a3978398739573a65363525471537186213270a94086b961a597a387a396a382a3a983a2738273527381732173a073a653635275a1a471a3716371537187417031))).map Grid.toRows)
private def box27686_29_gram751_run0 : Option (Grid 12) := box27686_29_gram751_run0Rows.map Grid.ofRows
private theorem box27686_29_gram751_run0_eq : (box27686_29_gram750_left.bind (run row27686Orientation.signs 32 0x98b696a5a675957498a3978398739573a65363525471537186213270a94086b961a597a387a396a382a3a983a2738273527381732173a073a653635275a1a471a3716371537187417031)) = box27686_29_gram751_run0 := by decide +kernel

private def box27686_29_gram751_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram751_run0.bind (run row27686Orientation.signs 5 0x98b696a5a675957498a3))).map Grid.toRows)
private def box27686_29_gram751_run32 : Option (Grid 12) := box27686_29_gram751_run32Rows.map Grid.ofRows
private theorem box27686_29_gram751_run32_eq : (box27686_29_gram751_run0.bind (run row27686Orientation.signs 5 0x98b696a5a675957498a3)) = box27686_29_gram751_run32 := by decide +kernel

private theorem box27686_29_gram751_run : box27686_29_gram750_left.bind (run row27686Orientation.signs 37 0x98b696a5a675957498a3978398739573a65363525471537186213270a94086b961a597a387a396a382a3a983a2738273527381732173a073a653635275a1a471a3716371537187417031) = box27686_29_gram751_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x98b696a5a675957498a3978398739573a65363525471537186213270a94086b961a597a387a396a382a3a983a2738273527381732173a073a653635275a1a471a3716371537187417031 box27686_29_gram751_run0_eq (box27686_29_gram751_run32_eq)

def box27686_29_gram751 : Tree 12 := .close 37 0x98b696a5a675957498a3978398739573a65363525471537186213270a94086b961a597a387a396a382a3a983a2738273527381732173a073a653635275a1a471a3716371537187417031
private theorem box27686_29_gram751_checked : box27686_29_gram751.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram750_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram751_run (by decide +kernel)

private def box27686_29_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram750_right.bind (run row27686Orientation.signs 32 0x8162826186b996b896a561a5957498a396a382a3978398739573a27381732173a653635296a154715371862182703270a940974097a387a380a3a9838273527381732173a07375a1a471a371637187417031))).map Grid.toRows)
private def box27686_29_gram752_run0 : Option (Grid 12) := box27686_29_gram752_run0Rows.map Grid.ofRows
private theorem box27686_29_gram752_run0_eq : (box27686_29_gram750_right.bind (run row27686Orientation.signs 32 0x8162826186b996b896a561a5957498a396a382a3978398739573a27381732173a653635296a154715371862182703270a940974097a387a380a3a9838273527381732173a07375a1a471a371637187417031)) = box27686_29_gram752_run0 := by decide +kernel

private def box27686_29_gram752_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram752_run0.bind (run row27686Orientation.signs 9 0x8162826186b996b896a561a5957498a396a3))).map Grid.toRows)
private def box27686_29_gram752_run32 : Option (Grid 12) := box27686_29_gram752_run32Rows.map Grid.ofRows
private theorem box27686_29_gram752_run32_eq : (box27686_29_gram752_run0.bind (run row27686Orientation.signs 9 0x8162826186b996b896a561a5957498a396a3)) = box27686_29_gram752_run32 := by decide +kernel

private theorem box27686_29_gram752_run : box27686_29_gram750_right.bind (run row27686Orientation.signs 41 0x8162826186b996b896a561a5957498a396a382a3978398739573a27381732173a653635296a154715371862182703270a940974097a387a380a3a9838273527381732173a07375a1a471a371637187417031) = box27686_29_gram752_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x8162826186b996b896a561a5957498a396a382a3978398739573a27381732173a653635296a154715371862182703270a940974097a387a380a3a9838273527381732173a07375a1a471a371637187417031 box27686_29_gram752_run0_eq (box27686_29_gram752_run32_eq)

def box27686_29_gram752 : Tree 12 := .close 41 0x8162826186b996b896a561a5957498a396a382a3978398739573a27381732173a653635296a154715371862182703270a940974097a387a380a3a9838273527381732173a07375a1a471a371637187417031
private theorem box27686_29_gram752_checked : box27686_29_gram752.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram750_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram752_run (by decide +kernel)

def box27686_29_gram750 : Tree 12 := .split 24 0x96a1a675763261a58173a653635287938493a9839873527332709840974087a390a380a3a983a0738073a37197317031 1 7 (-91202914284632) box27686_29_gram751 box27686_29_gram752
private theorem box27686_29_gram750_checked : box27686_29_gram750.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram746_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram750_run box27686_29_gram750_left_eq box27686_29_gram750_right_eq box27686_29_gram751_checked box27686_29_gram752_checked

def box27686_29_gram746 : Tree 12 := .split 12 0x6320605284715041a94087a35273a07375a154a1a471a371 3 7 (-19732024956193) box27686_29_gram747 box27686_29_gram750
private theorem box27686_29_gram746_checked : box27686_29_gram746.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram745_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram746_run box27686_29_gram746_left_eq box27686_29_gram746_right_eq box27686_29_gram747_checked box27686_29_gram750_checked

private def box27686_29_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram745_right.bind (run row27686Orientation.signs 6 0x632060525273507375a1a471))).map Grid.toRows)
private def box27686_29_gram753_run0 : Option (Grid 12) := box27686_29_gram753_run0Rows.map Grid.ofRows
private theorem box27686_29_gram753_run0_eq : (box27686_29_gram745_right.bind (run row27686Orientation.signs 6 0x632060525273507375a1a471)) = box27686_29_gram753_run0 := by decide +kernel

private theorem box27686_29_gram753_run : box27686_29_gram745_right.bind (run row27686Orientation.signs 6 0x632060525273507375a1a471) = box27686_29_gram753_run0 :=
  box27686_29_gram753_run0_eq

private def box27686_29_gram753_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram753_run0 0 0 3 7 (-19732024956193) false).map Grid.toRows)
private def box27686_29_gram753_left : Option (Grid 12) := box27686_29_gram753_leftRows.map Grid.ofRows
private theorem box27686_29_gram753_left_eq : splitChild? row27686Orientation.signs box27686_29_gram753_run0 0 0 3 7 (-19732024956193) false = box27686_29_gram753_left := by decide +kernel

private def box27686_29_gram753_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram753_run0 0 0 3 7 (-19732024956193) true).map Grid.toRows)
private def box27686_29_gram753_right : Option (Grid 12) := box27686_29_gram753_rightRows.map Grid.ofRows
private theorem box27686_29_gram753_right_eq : splitChild? row27686Orientation.signs box27686_29_gram753_run0 0 0 3 7 (-19732024956193) true = box27686_29_gram753_right := by decide +kernel

private def box27686_29_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram753_left.bind (run row27686Orientation.signs 25 0x7653a94090a36352605276325031a94090a35273635263715371a04140313270a94075a35273a073a3715371437170313270))).map Grid.toRows)
private def box27686_29_gram754_run0 : Option (Grid 12) := box27686_29_gram754_run0Rows.map Grid.ofRows
private theorem box27686_29_gram754_run0_eq : (box27686_29_gram753_left.bind (run row27686Orientation.signs 25 0x7653a94090a36352605276325031a94090a35273635263715371a04140313270a94075a35273a073a3715371437170313270)) = box27686_29_gram754_run0 := by decide +kernel

private theorem box27686_29_gram754_run : box27686_29_gram753_left.bind (run row27686Orientation.signs 25 0x7653a94090a36352605276325031a94090a35273635263715371a04140313270a94075a35273a073a3715371437170313270) = box27686_29_gram754_run0 :=
  box27686_29_gram754_run0_eq

private def box27686_29_gram754_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram754_run0 0 0 1 7 (-91202914284632) false).map Grid.toRows)
private def box27686_29_gram754_left : Option (Grid 12) := box27686_29_gram754_leftRows.map Grid.ofRows
private theorem box27686_29_gram754_left_eq : splitChild? row27686Orientation.signs box27686_29_gram754_run0 0 0 1 7 (-91202914284632) false = box27686_29_gram754_left := by decide +kernel

private def box27686_29_gram754_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram754_run0 0 0 1 7 (-91202914284632) true).map Grid.toRows)
private def box27686_29_gram754_right : Option (Grid 12) := box27686_29_gram754_rightRows.map Grid.ofRows
private theorem box27686_29_gram754_right_eq : splitChild? row27686Orientation.signs box27686_29_gram754_run0 0 0 1 7 (-91202914284632) true = box27686_29_gram754_right := by decide +kernel

private def box27686_29_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram754_left.bind (run row27686Orientation.signs 32 0x219696a561a5a9659265a6939673a65376539562965263527632957196219140529661a596a392a39573a273527391732173a65363529571537140313270a94097409140961061a5a67575a390a35273a073a65391436072635275a1a471a37163715371437197317031))).map Grid.toRows)
private def box27686_29_gram755_run0 : Option (Grid 12) := box27686_29_gram755_run0Rows.map Grid.ofRows
private theorem box27686_29_gram755_run0_eq : (box27686_29_gram754_left.bind (run row27686Orientation.signs 32 0x219696a561a5a9659265a6939673a65376539562965263527632957196219140529661a596a392a39573a273527391732173a65363529571537140313270a94097409140961061a5a67575a390a35273a073a65391436072635275a1a471a37163715371437197317031)) = box27686_29_gram755_run0 := by decide +kernel

private def box27686_29_gram755_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram755_run0.bind (run row27686Orientation.signs 21 0x219696a561a5a9659265a6939673a65376539562965263527632957196219140529661a596a392a39573))).map Grid.toRows)
private def box27686_29_gram755_run32 : Option (Grid 12) := box27686_29_gram755_run32Rows.map Grid.ofRows
private theorem box27686_29_gram755_run32_eq : (box27686_29_gram755_run0.bind (run row27686Orientation.signs 21 0x219696a561a5a9659265a6939673a65376539562965263527632957196219140529661a596a392a39573)) = box27686_29_gram755_run32 := by decide +kernel

private theorem box27686_29_gram755_run : box27686_29_gram754_left.bind (run row27686Orientation.signs 53 0x219696a561a5a9659265a6939673a65376539562965263527632957196219140529661a596a392a39573a273527391732173a65363529571537140313270a94097409140961061a5a67575a390a35273a073a65391436072635275a1a471a37163715371437197317031) = box27686_29_gram755_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x219696a561a5a9659265a6939673a65376539562965263527632957196219140529661a596a392a39573a273527391732173a65363529571537140313270a94097409140961061a5a67575a390a35273a073a65391436072635275a1a471a37163715371437197317031 box27686_29_gram755_run0_eq (box27686_29_gram755_run32_eq)

def box27686_29_gram755 : Tree 12 := .close 53 0x219696a561a5a9659265a6939673a65376539562965263527632957196219140529661a596a392a39573a273527391732173a65363529571537140313270a94097409140961061a5a67575a390a35273a073a65391436072635275a1a471a37163715371437197317031
private theorem box27686_29_gram755_checked : box27686_29_gram755.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram754_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram755_run (by decide +kernel)

private def box27686_29_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram754_right.bind (run row27686Orientation.signs 32 0x926592a3a95395629652529696a392a39573a2735273a65363523270a94097409540961061a5a675a0735073a65391439043607275a1a4715471a37163715371437197317031))).map Grid.toRows)
private def box27686_29_gram756_run0 : Option (Grid 12) := box27686_29_gram756_run0Rows.map Grid.ofRows
private theorem box27686_29_gram756_run0_eq : (box27686_29_gram754_right.bind (run row27686Orientation.signs 32 0x926592a3a95395629652529696a392a39573a2735273a65363523270a94097409540961061a5a675a0735073a65391439043607275a1a4715471a37163715371437197317031)) = box27686_29_gram756_run0 := by decide +kernel

private def box27686_29_gram756_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram756_run0.bind (run row27686Orientation.signs 3 0x926592a3a953))).map Grid.toRows)
private def box27686_29_gram756_run32 : Option (Grid 12) := box27686_29_gram756_run32Rows.map Grid.ofRows
private theorem box27686_29_gram756_run32_eq : (box27686_29_gram756_run0.bind (run row27686Orientation.signs 3 0x926592a3a953)) = box27686_29_gram756_run32 := by decide +kernel

private theorem box27686_29_gram756_run : box27686_29_gram754_right.bind (run row27686Orientation.signs 35 0x926592a3a95395629652529696a392a39573a2735273a65363523270a94097409540961061a5a675a0735073a65391439043607275a1a4715471a37163715371437197317031) = box27686_29_gram756_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x926592a3a95395629652529696a392a39573a2735273a65363523270a94097409540961061a5a675a0735073a65391439043607275a1a4715471a37163715371437197317031 box27686_29_gram756_run0_eq (box27686_29_gram756_run32_eq)

def box27686_29_gram756 : Tree 12 := .close 35 0x926592a3a95395629652529696a392a39573a2735273a65363523270a94097409540961061a5a675a0735073a65391439043607275a1a4715471a37163715371437197317031
private theorem box27686_29_gram756_checked : box27686_29_gram756.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram754_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram756_run (by decide +kernel)

def box27686_29_gram754 : Tree 12 := .split 25 0x7653a94090a36352605276325031a94090a35273635263715371a04140313270a94075a35273a073a3715371437170313270 1 7 (-91202914284632) box27686_29_gram755 box27686_29_gram756
private theorem box27686_29_gram754_checked : box27686_29_gram754.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram753_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram754_run box27686_29_gram754_left_eq box27686_29_gram754_right_eq box27686_29_gram755_checked box27686_29_gram756_checked

private def box27686_29_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram753_right.bind (run row27686Orientation.signs 13 0xa9409840763263526052527380738471a051327087a3a3717031))).map Grid.toRows)
private def box27686_29_gram757_run0 : Option (Grid 12) := box27686_29_gram757_run0Rows.map Grid.ofRows
private theorem box27686_29_gram757_run0_eq : (box27686_29_gram753_right.bind (run row27686Orientation.signs 13 0xa9409840763263526052527380738471a051327087a3a3717031)) = box27686_29_gram757_run0 := by decide +kernel

private theorem box27686_29_gram757_run : box27686_29_gram753_right.bind (run row27686Orientation.signs 13 0xa9409840763263526052527380738471a051327087a3a3717031) = box27686_29_gram757_run0 :=
  box27686_29_gram757_run0_eq

private def box27686_29_gram757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram757_run0 0 0 1 7 (-91202914284632) false).map Grid.toRows)
private def box27686_29_gram757_left : Option (Grid 12) := box27686_29_gram757_leftRows.map Grid.ofRows
private theorem box27686_29_gram757_left_eq : splitChild? row27686Orientation.signs box27686_29_gram757_run0 0 0 1 7 (-91202914284632) false = box27686_29_gram757_left := by decide +kernel

private def box27686_29_gram757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram757_run0 0 0 1 7 (-91202914284632) true).map Grid.toRows)
private def box27686_29_gram757_right : Option (Grid 12) := box27686_29_gram757_rightRows.map Grid.ofRows
private theorem box27686_29_gram757_right_eq : splitChild? row27686Orientation.signs box27686_29_gram757_run0 0 0 1 7 (-91202914284632) true = box27686_29_gram757_right := by decide +kernel

private def box27686_29_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram757_left.bind (run row27686Orientation.signs 32 0x98b696a586a5a69398739573857395626352a940974086b9529696a392a38793987395735273a65363525371403196703270a9409740a67597a387a375a390a3a983a2735273a073765375a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_29_gram758_run0 : Option (Grid 12) := box27686_29_gram758_run0Rows.map Grid.ofRows
private theorem box27686_29_gram758_run0_eq : (box27686_29_gram757_left.bind (run row27686Orientation.signs 32 0x98b696a586a5a69398739573857395626352a940974086b9529696a392a38793987395735273a65363525371403196703270a9409740a67597a387a375a390a3a983a2735273a073765375a1a471a3716371537143717031)) = box27686_29_gram758_run0 := by decide +kernel

private def box27686_29_gram758_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram758_run0.bind (run row27686Orientation.signs 12 0x98b696a586a5a69398739573857395626352a940974086b9))).map Grid.toRows)
private def box27686_29_gram758_run32 : Option (Grid 12) := box27686_29_gram758_run32Rows.map Grid.ofRows
private theorem box27686_29_gram758_run32_eq : (box27686_29_gram758_run0.bind (run row27686Orientation.signs 12 0x98b696a586a5a69398739573857395626352a940974086b9)) = box27686_29_gram758_run32 := by decide +kernel

private theorem box27686_29_gram758_run : box27686_29_gram757_left.bind (run row27686Orientation.signs 44 0x98b696a586a5a69398739573857395626352a940974086b9529696a392a38793987395735273a65363525371403196703270a9409740a67597a387a375a390a3a983a2735273a073765375a1a471a3716371537143717031) = box27686_29_gram758_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x98b696a586a5a69398739573857395626352a940974086b9529696a392a38793987395735273a65363525371403196703270a9409740a67597a387a375a390a3a983a2735273a073765375a1a471a3716371537143717031 box27686_29_gram758_run0_eq (box27686_29_gram758_run32_eq)

def box27686_29_gram758 : Tree 12 := .close 44 0x98b696a586a5a69398739573857395626352a940974086b9529696a392a38793987395735273a65363525371403196703270a9409740a67597a387a375a390a3a983a2735273a073765375a1a471a3716371537143717031
private theorem box27686_29_gram758_checked : box27686_29_gram758.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram757_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram758_run (by decide +kernel)

private def box27686_29_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram757_right.bind (run row27686Orientation.signs 32 0x92659273975395629652529692a39673957352737653956263527632537196216321a94097409140961061a592a390a3a27352732173a653607263526052503140313270a940a073765391439043635275a1a471a37163715371437197317031))).map Grid.toRows)
private def box27686_29_gram759_run0 : Option (Grid 12) := box27686_29_gram759_run0Rows.map Grid.ofRows
private theorem box27686_29_gram759_run0_eq : (box27686_29_gram757_right.bind (run row27686Orientation.signs 32 0x92659273975395629652529692a39673957352737653956263527632537196216321a94097409140961061a592a390a3a27352732173a653607263526052503140313270a940a073765391439043635275a1a471a37163715371437197317031)) = box27686_29_gram759_run0 := by decide +kernel

private def box27686_29_gram759_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram759_run0.bind (run row27686Orientation.signs 16 0x92659273975395629652529692a3967395735273765395626352763253719621))).map Grid.toRows)
private def box27686_29_gram759_run32 : Option (Grid 12) := box27686_29_gram759_run32Rows.map Grid.ofRows
private theorem box27686_29_gram759_run32_eq : (box27686_29_gram759_run0.bind (run row27686Orientation.signs 16 0x92659273975395629652529692a3967395735273765395626352763253719621)) = box27686_29_gram759_run32 := by decide +kernel

private theorem box27686_29_gram759_run : box27686_29_gram757_right.bind (run row27686Orientation.signs 48 0x92659273975395629652529692a39673957352737653956263527632537196216321a94097409140961061a592a390a3a27352732173a653607263526052503140313270a940a073765391439043635275a1a471a37163715371437197317031) = box27686_29_gram759_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x92659273975395629652529692a39673957352737653956263527632537196216321a94097409140961061a592a390a3a27352732173a653607263526052503140313270a940a073765391439043635275a1a471a37163715371437197317031 box27686_29_gram759_run0_eq (box27686_29_gram759_run32_eq)

def box27686_29_gram759 : Tree 12 := .close 48 0x92659273975395629652529692a39673957352737653956263527632537196216321a94097409140961061a592a390a3a27352732173a653607263526052503140313270a940a073765391439043635275a1a471a37163715371437197317031
private theorem box27686_29_gram759_checked : box27686_29_gram759.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram757_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram759_run (by decide +kernel)

def box27686_29_gram757 : Tree 12 := .split 13 0xa9409840763263526052527380738471a051327087a3a3717031 1 7 (-91202914284632) box27686_29_gram758 box27686_29_gram759
private theorem box27686_29_gram757_checked : box27686_29_gram757.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram753_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram757_run box27686_29_gram757_left_eq box27686_29_gram757_right_eq box27686_29_gram758_checked box27686_29_gram759_checked

def box27686_29_gram753 : Tree 12 := .split 6 0x632060525273507375a1a471 3 7 (-19732024956193) box27686_29_gram754 box27686_29_gram757
private theorem box27686_29_gram753_checked : box27686_29_gram753.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram745_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram753_run box27686_29_gram753_left_eq box27686_29_gram753_right_eq box27686_29_gram754_checked box27686_29_gram757_checked

def box27686_29_gram745 : Tree 12 := .split 8 0x84939831403132709143537143717031 1 10 (130234901195555) box27686_29_gram746 box27686_29_gram753
theorem box27686_29_gram745_checked : box27686_29_gram745.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram744_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram745_run box27686_29_gram745_left_eq box27686_29_gram745_right_eq box27686_29_gram746_checked box27686_29_gram753_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
