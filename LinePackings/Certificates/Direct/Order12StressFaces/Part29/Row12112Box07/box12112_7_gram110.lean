module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07.Bounds

/-! # Gram checks for row 12112 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_7_gram110_run : box12112_7_gram109_left.bind (run row12112Orientation.signs 0 0x0) = box12112_7_gram109_left :=
  run_from_zero row12112Orientation.signs 0 box12112_7_gram109_left

private def box12112_7_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram109_left 0 0 2 3 (47444141232409) false).map Grid.toRows)
private def box12112_7_gram110_left : Option (Grid 12) := box12112_7_gram110_leftRows.map Grid.ofRows
private theorem box12112_7_gram110_left_eq : splitChild? row12112Orientation.signs box12112_7_gram109_left 0 0 2 3 (47444141232409) false = box12112_7_gram110_left := by decide +kernel

private def box12112_7_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram109_left 0 0 2 3 (47444141232409) true).map Grid.toRows)
private def box12112_7_gram110_right : Option (Grid 12) := box12112_7_gram110_rightRows.map Grid.ofRows
private theorem box12112_7_gram110_right_eq : splitChild? row12112Orientation.signs box12112_7_gram109_left 0 0 2 3 (47444141232409) true = box12112_7_gram110_right := by decide +kernel

private def box12112_7_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram110_left.bind (run row12112Orientation.signs 2 0x86322130))).map Grid.toRows)
private def box12112_7_gram111_run0 : Option (Grid 12) := box12112_7_gram111_run0Rows.map Grid.ofRows
private theorem box12112_7_gram111_run0_eq : (box12112_7_gram110_left.bind (run row12112Orientation.signs 2 0x86322130)) = box12112_7_gram111_run0 := by decide +kernel

private theorem box12112_7_gram111_run : box12112_7_gram110_left.bind (run row12112Orientation.signs 2 0x86322130) = box12112_7_gram111_run0 :=
  box12112_7_gram111_run0_eq

private def box12112_7_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram111_run0 0 0 3 6 (-11866337580396) false).map Grid.toRows)
private def box12112_7_gram111_left : Option (Grid 12) := box12112_7_gram111_leftRows.map Grid.ofRows
private theorem box12112_7_gram111_left_eq : splitChild? row12112Orientation.signs box12112_7_gram111_run0 0 0 3 6 (-11866337580396) false = box12112_7_gram111_left := by decide +kernel

private def box12112_7_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram111_run0 0 0 3 6 (-11866337580396) true).map Grid.toRows)
private def box12112_7_gram111_right : Option (Grid 12) := box12112_7_gram111_rightRows.map Grid.ofRows
private theorem box12112_7_gram111_right_eq : splitChild? row12112Orientation.signs box12112_7_gram111_run0 0 0 3 6 (-11866337580396) true = box12112_7_gram111_right := by decide +kernel

private def box12112_7_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram111_left.bind (run row12112Orientation.signs 5 0x75637683867386326532))).map Grid.toRows)
private def box12112_7_gram112_run0 : Option (Grid 12) := box12112_7_gram112_run0Rows.map Grid.ofRows
private theorem box12112_7_gram112_run0_eq : (box12112_7_gram111_left.bind (run row12112Orientation.signs 5 0x75637683867386326532)) = box12112_7_gram112_run0 := by decide +kernel

private theorem box12112_7_gram112_run : box12112_7_gram111_left.bind (run row12112Orientation.signs 5 0x75637683867386326532) = box12112_7_gram112_run0 :=
  box12112_7_gram112_run0_eq

private def box12112_7_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram112_run0 0 0 2 8 (-181778218432960) false).map Grid.toRows)
private def box12112_7_gram112_left : Option (Grid 12) := box12112_7_gram112_leftRows.map Grid.ofRows
private theorem box12112_7_gram112_left_eq : splitChild? row12112Orientation.signs box12112_7_gram112_run0 0 0 2 8 (-181778218432960) false = box12112_7_gram112_left := by decide +kernel

private def box12112_7_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram112_run0 0 0 2 8 (-181778218432960) true).map Grid.toRows)
private def box12112_7_gram112_right : Option (Grid 12) := box12112_7_gram112_rightRows.map Grid.ofRows
private theorem box12112_7_gram112_right_eq : splitChild? row12112Orientation.signs box12112_7_gram112_run0 0 0 2 8 (-181778218432960) true = box12112_7_gram112_right := by decide +kernel

private def box12112_7_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram112_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_7_gram113_run0 : Option (Grid 12) := box12112_7_gram113_run0Rows.map Grid.ofRows
private theorem box12112_7_gram113_run0_eq : (box12112_7_gram112_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_7_gram113_run0 := by decide +kernel

private theorem box12112_7_gram113_run : box12112_7_gram112_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_7_gram113_run0 :=
  box12112_7_gram113_run0_eq

def box12112_7_gram113 : Tree 12 := .close 1 0x8120
private theorem box12112_7_gram113_checked : box12112_7_gram113.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram112_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram113_run (by decide +kernel)

private def box12112_7_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram112_right.bind (run row12112Orientation.signs 2 0xa2857285))).map Grid.toRows)
private def box12112_7_gram114_run0 : Option (Grid 12) := box12112_7_gram114_run0Rows.map Grid.ofRows
private theorem box12112_7_gram114_run0_eq : (box12112_7_gram112_right.bind (run row12112Orientation.signs 2 0xa2857285)) = box12112_7_gram114_run0 := by decide +kernel

private theorem box12112_7_gram114_run : box12112_7_gram112_right.bind (run row12112Orientation.signs 2 0xa2857285) = box12112_7_gram114_run0 :=
  box12112_7_gram114_run0_eq

private def box12112_7_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram114_run0 0 0 2 3 (32405250666184) false).map Grid.toRows)
private def box12112_7_gram114_left : Option (Grid 12) := box12112_7_gram114_leftRows.map Grid.ofRows
private theorem box12112_7_gram114_left_eq : splitChild? row12112Orientation.signs box12112_7_gram114_run0 0 0 2 3 (32405250666184) false = box12112_7_gram114_left := by decide +kernel

private def box12112_7_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram114_run0 0 0 2 3 (32405250666184) true).map Grid.toRows)
private def box12112_7_gram114_right : Option (Grid 12) := box12112_7_gram114_rightRows.map Grid.ofRows
private theorem box12112_7_gram114_right_eq : splitChild? row12112Orientation.signs box12112_7_gram114_run0 0 0 2 3 (32405250666184) true = box12112_7_gram114_right := by decide +kernel

private def box12112_7_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram114_left.bind (run row12112Orientation.signs 6 0x728575327283516286322130))).map Grid.toRows)
private def box12112_7_gram115_run0 : Option (Grid 12) := box12112_7_gram115_run0Rows.map Grid.ofRows
private theorem box12112_7_gram115_run0_eq : (box12112_7_gram114_left.bind (run row12112Orientation.signs 6 0x728575327283516286322130)) = box12112_7_gram115_run0 := by decide +kernel

private theorem box12112_7_gram115_run : box12112_7_gram114_left.bind (run row12112Orientation.signs 6 0x728575327283516286322130) = box12112_7_gram115_run0 :=
  box12112_7_gram115_run0_eq

private def box12112_7_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram115_run0 0 0 3 6 (-23929224488543) false).map Grid.toRows)
private def box12112_7_gram115_left : Option (Grid 12) := box12112_7_gram115_leftRows.map Grid.ofRows
private theorem box12112_7_gram115_left_eq : splitChild? row12112Orientation.signs box12112_7_gram115_run0 0 0 3 6 (-23929224488543) false = box12112_7_gram115_left := by decide +kernel

private def box12112_7_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram115_run0 0 0 3 6 (-23929224488543) true).map Grid.toRows)
private def box12112_7_gram115_right : Option (Grid 12) := box12112_7_gram115_rightRows.map Grid.ofRows
private theorem box12112_7_gram115_right_eq : splitChild? row12112Orientation.signs box12112_7_gram115_run0 0 0 3 6 (-23929224488543) true = box12112_7_gram115_right := by decide +kernel

private def box12112_7_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram115_left.bind (run row12112Orientation.signs 2 0x65326132))).map Grid.toRows)
private def box12112_7_gram116_run0 : Option (Grid 12) := box12112_7_gram116_run0Rows.map Grid.ofRows
private theorem box12112_7_gram116_run0_eq : (box12112_7_gram115_left.bind (run row12112Orientation.signs 2 0x65326132)) = box12112_7_gram116_run0 := by decide +kernel

private theorem box12112_7_gram116_run : box12112_7_gram115_left.bind (run row12112Orientation.signs 2 0x65326132) = box12112_7_gram116_run0 :=
  box12112_7_gram116_run0_eq

private def box12112_7_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram116_run0 0 0 2 8 (-170034514266317) false).map Grid.toRows)
private def box12112_7_gram116_left : Option (Grid 12) := box12112_7_gram116_leftRows.map Grid.ofRows
private theorem box12112_7_gram116_left_eq : splitChild? row12112Orientation.signs box12112_7_gram116_run0 0 0 2 8 (-170034514266317) false = box12112_7_gram116_left := by decide +kernel

private def box12112_7_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram116_run0 0 0 2 8 (-170034514266317) true).map Grid.toRows)
private def box12112_7_gram116_right : Option (Grid 12) := box12112_7_gram116_rightRows.map Grid.ofRows
private theorem box12112_7_gram116_right_eq : splitChild? row12112Orientation.signs box12112_7_gram116_run0 0 0 2 8 (-170034514266317) true = box12112_7_gram116_right := by decide +kernel

private def box12112_7_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram116_left.bind (run row12112Orientation.signs 28 0x403143104398936595829271403143989365a194978395827132927191767285936595829172753271329271928676837283538286528632))).map Grid.toRows)
private def box12112_7_gram117_run0 : Option (Grid 12) := box12112_7_gram117_run0Rows.map Grid.ofRows
private theorem box12112_7_gram117_run0_eq : (box12112_7_gram116_left.bind (run row12112Orientation.signs 28 0x403143104398936595829271403143989365a194978395827132927191767285936595829172753271329271928676837283538286528632)) = box12112_7_gram117_run0 := by decide +kernel

private theorem box12112_7_gram117_run : box12112_7_gram116_left.bind (run row12112Orientation.signs 28 0x403143104398936595829271403143989365a194978395827132927191767285936595829172753271329271928676837283538286528632) = box12112_7_gram117_run0 :=
  box12112_7_gram117_run0_eq

private def box12112_7_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram117_run0 0 0 2 3 (24885805383072) false).map Grid.toRows)
private def box12112_7_gram117_left : Option (Grid 12) := box12112_7_gram117_leftRows.map Grid.ofRows
private theorem box12112_7_gram117_left_eq : splitChild? row12112Orientation.signs box12112_7_gram117_run0 0 0 2 3 (24885805383072) false = box12112_7_gram117_left := by decide +kernel

private def box12112_7_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram117_run0 0 0 2 3 (24885805383072) true).map Grid.toRows)
private def box12112_7_gram117_right : Option (Grid 12) := box12112_7_gram117_rightRows.map Grid.ofRows
private theorem box12112_7_gram117_right_eq : splitChild? row12112Orientation.signs box12112_7_gram117_run0 0 0 2 3 (24885805383072) true = box12112_7_gram117_right := by decide +kernel

private def box12112_7_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram117_left.bind (run row12112Orientation.signs 32 0x72a4a76442a374834263a653a253a342a63274326432a251a341423143214398a3b7b37676957285936584934293748342635163216364539582b372a17276327532653292714361a7214310421043986197928691767695728593659783768372837563b2635382b372a17286528632653271326132403121304310))).map Grid.toRows)
private def box12112_7_gram118_run0 : Option (Grid 12) := box12112_7_gram118_run0Rows.map Grid.ofRows
private theorem box12112_7_gram118_run0_eq : (box12112_7_gram117_left.bind (run row12112Orientation.signs 32 0x72a4a76442a374834263a653a253a342a63274326432a251a341423143214398a3b7b37676957285936584934293748342635163216364539582b372a17276327532653292714361a7214310421043986197928691767695728593659783768372837563b2635382b372a17286528632653271326132403121304310)) = box12112_7_gram118_run0 := by decide +kernel

private def box12112_7_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram118_run0.bind (run row12112Orientation.signs 30 0x72a4a76442a374834263a653a253a342a63274326432a251a341423143214398a3b7b37676957285936584934293748342635163216364539582b372))).map Grid.toRows)
private def box12112_7_gram118_run32 : Option (Grid 12) := box12112_7_gram118_run32Rows.map Grid.ofRows
private theorem box12112_7_gram118_run32_eq : (box12112_7_gram118_run0.bind (run row12112Orientation.signs 30 0x72a4a76442a374834263a653a253a342a63274326432a251a341423143214398a3b7b37676957285936584934293748342635163216364539582b372)) = box12112_7_gram118_run32 := by decide +kernel

private theorem box12112_7_gram118_run : box12112_7_gram117_left.bind (run row12112Orientation.signs 62 0x72a4a76442a374834263a653a253a342a63274326432a251a341423143214398a3b7b37676957285936584934293748342635163216364539582b372a17276327532653292714361a7214310421043986197928691767695728593659783768372837563b2635382b372a17286528632653271326132403121304310) = box12112_7_gram118_run32 :=
  run_from_eq row12112Orientation.signs 32 30 0x72a4a76442a374834263a653a253a342a63274326432a251a341423143214398a3b7b37676957285936584934293748342635163216364539582b372a17276327532653292714361a7214310421043986197928691767695728593659783768372837563b2635382b372a17286528632653271326132403121304310 box12112_7_gram118_run0_eq (box12112_7_gram118_run32_eq)

def box12112_7_gram118 : Tree 12 := .close 62 0x72a4a76442a374834263a653a253a342a63274326432a251a341423143214398a3b7b37676957285936584934293748342635163216364539582b372a17276327532653292714361a7214310421043986197928691767695728593659783768372837563b2635382b372a17286528632653271326132403121304310
private theorem box12112_7_gram118_checked : box12112_7_gram118.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram117_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram118_run (by decide +kernel)

private def box12112_7_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram117_right.bind (run row12112Orientation.signs 5 0x91839362813292712130))).map Grid.toRows)
private def box12112_7_gram119_run0 : Option (Grid 12) := box12112_7_gram119_run0Rows.map Grid.ofRows
private theorem box12112_7_gram119_run0_eq : (box12112_7_gram117_right.bind (run row12112Orientation.signs 5 0x91839362813292712130)) = box12112_7_gram119_run0 := by decide +kernel

private theorem box12112_7_gram119_run : box12112_7_gram117_right.bind (run row12112Orientation.signs 5 0x91839362813292712130) = box12112_7_gram119_run0 :=
  box12112_7_gram119_run0_eq

def box12112_7_gram119 : Tree 12 := .close 5 0x91839362813292712130
private theorem box12112_7_gram119_checked : box12112_7_gram119.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram117_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram119_run (by decide +kernel)

def box12112_7_gram117 : Tree 12 := .split 28 0x403143104398936595829271403143989365a194978395827132927191767285936595829172753271329271928676837283538286528632 2 3 (24885805383072) box12112_7_gram118 box12112_7_gram119
private theorem box12112_7_gram117_checked : box12112_7_gram117.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram116_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram117_run box12112_7_gram117_left_eq box12112_7_gram117_right_eq box12112_7_gram118_checked box12112_7_gram119_checked

private def box12112_7_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram116_right.bind (run row12112Orientation.signs 2 0x72858652))).map Grid.toRows)
private def box12112_7_gram120_run0 : Option (Grid 12) := box12112_7_gram120_run0Rows.map Grid.ofRows
private theorem box12112_7_gram120_run0_eq : (box12112_7_gram116_right.bind (run row12112Orientation.signs 2 0x72858652)) = box12112_7_gram120_run0 := by decide +kernel

private theorem box12112_7_gram120_run : box12112_7_gram116_right.bind (run row12112Orientation.signs 2 0x72858652) = box12112_7_gram120_run0 :=
  box12112_7_gram120_run0_eq

private def box12112_7_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram120_run0 0 0 2 3 (24885805383072) false).map Grid.toRows)
private def box12112_7_gram120_left : Option (Grid 12) := box12112_7_gram120_leftRows.map Grid.ofRows
private theorem box12112_7_gram120_left_eq : splitChild? row12112Orientation.signs box12112_7_gram120_run0 0 0 2 3 (24885805383072) false = box12112_7_gram120_left := by decide +kernel

private def box12112_7_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram120_run0 0 0 2 3 (24885805383072) true).map Grid.toRows)
private def box12112_7_gram120_right : Option (Grid 12) := box12112_7_gram120_rightRows.map Grid.ofRows
private theorem box12112_7_gram120_right_eq : splitChild? row12112Orientation.signs box12112_7_gram120_run0 0 0 2 3 (24885805383072) true = box12112_7_gram120_right := by decide +kernel

private def box12112_7_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram120_left.bind (run row12112Orientation.signs 32 0xb1a4a1949172a152b432b1327132425154ba51baa2b7b563b263b163b372b172a721b1a5a194b563b263b372917242109286b276b16576837283516386326532713261322130))).map Grid.toRows)
private def box12112_7_gram121_run0 : Option (Grid 12) := box12112_7_gram121_run0Rows.map Grid.ofRows
private theorem box12112_7_gram121_run0_eq : (box12112_7_gram120_left.bind (run row12112Orientation.signs 32 0xb1a4a1949172a152b432b1327132425154ba51baa2b7b563b263b163b372b172a721b1a5a194b563b263b372917242109286b276b16576837283516386326532713261322130)) = box12112_7_gram121_run0 := by decide +kernel

private def box12112_7_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram121_run0.bind (run row12112Orientation.signs 3 0xb1a4a1949172))).map Grid.toRows)
private def box12112_7_gram121_run32 : Option (Grid 12) := box12112_7_gram121_run32Rows.map Grid.ofRows
private theorem box12112_7_gram121_run32_eq : (box12112_7_gram121_run0.bind (run row12112Orientation.signs 3 0xb1a4a1949172)) = box12112_7_gram121_run32 := by decide +kernel

private theorem box12112_7_gram121_run : box12112_7_gram120_left.bind (run row12112Orientation.signs 35 0xb1a4a1949172a152b432b1327132425154ba51baa2b7b563b263b163b372b172a721b1a5a194b563b263b372917242109286b276b16576837283516386326532713261322130) = box12112_7_gram121_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb1a4a1949172a152b432b1327132425154ba51baa2b7b563b263b163b372b172a721b1a5a194b563b263b372917242109286b276b16576837283516386326532713261322130 box12112_7_gram121_run0_eq (box12112_7_gram121_run32_eq)

def box12112_7_gram121 : Tree 12 := .close 35 0xb1a4a1949172a152b432b1327132425154ba51baa2b7b563b263b163b372b172a721b1a5a194b563b263b372917242109286b276b16576837283516386326532713261322130
private theorem box12112_7_gram121_checked : box12112_7_gram121.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram120_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram121_run (by decide +kernel)

private def box12112_7_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram120_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130))).map Grid.toRows)
private def box12112_7_gram122_run0 : Option (Grid 12) := box12112_7_gram122_run0Rows.map Grid.ofRows
private theorem box12112_7_gram122_run0_eq : (box12112_7_gram120_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130)) = box12112_7_gram122_run0 := by decide +kernel

private theorem box12112_7_gram122_run : box12112_7_gram120_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130) = box12112_7_gram122_run0 :=
  box12112_7_gram122_run0_eq

def box12112_7_gram122 : Tree 12 := .close 7 0x8296928692639362863292712130
private theorem box12112_7_gram122_checked : box12112_7_gram122.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram120_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram122_run (by decide +kernel)

def box12112_7_gram120 : Tree 12 := .split 2 0x72858652 2 3 (24885805383072) box12112_7_gram121 box12112_7_gram122
private theorem box12112_7_gram120_checked : box12112_7_gram120.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram116_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram120_run box12112_7_gram120_left_eq box12112_7_gram120_right_eq box12112_7_gram121_checked box12112_7_gram122_checked

def box12112_7_gram116 : Tree 12 := .split 2 0x65326132 2 8 (-170034514266317) box12112_7_gram117 box12112_7_gram120
private theorem box12112_7_gram116_checked : box12112_7_gram116.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram115_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram116_run box12112_7_gram116_left_eq box12112_7_gram116_right_eq box12112_7_gram117_checked box12112_7_gram120_checked

private def box12112_7_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram115_right.bind (run row12112Orientation.signs 3 0x516365326132))).map Grid.toRows)
private def box12112_7_gram123_run0 : Option (Grid 12) := box12112_7_gram123_run0Rows.map Grid.ofRows
private theorem box12112_7_gram123_run0_eq : (box12112_7_gram115_right.bind (run row12112Orientation.signs 3 0x516365326132)) = box12112_7_gram123_run0 := by decide +kernel

private theorem box12112_7_gram123_run : box12112_7_gram115_right.bind (run row12112Orientation.signs 3 0x516365326132) = box12112_7_gram123_run0 :=
  box12112_7_gram123_run0_eq

private def box12112_7_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram123_run0 0 0 2 8 (-170034514266317) false).map Grid.toRows)
private def box12112_7_gram123_left : Option (Grid 12) := box12112_7_gram123_leftRows.map Grid.ofRows
private theorem box12112_7_gram123_left_eq : splitChild? row12112Orientation.signs box12112_7_gram123_run0 0 0 2 8 (-170034514266317) false = box12112_7_gram123_left := by decide +kernel

private def box12112_7_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram123_run0 0 0 2 8 (-170034514266317) true).map Grid.toRows)
private def box12112_7_gram123_right : Option (Grid 12) := box12112_7_gram123_rightRows.map Grid.ofRows
private theorem box12112_7_gram123_right_eq : splitChild? row12112Orientation.signs box12112_7_gram123_run0 0 0 2 8 (-170034514266317) true = box12112_7_gram123_right := by decide +kernel

private def box12112_7_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram123_left.bind (run row12112Orientation.signs 32 0xa285a194b263b372a172a8b5a2859365b863b563b2639582b3729271a8b597839183b863b563b263b372b263b3729365b2639582b3729271b263b372b263b372b263b3729183b263b37672859365b1657632753271327285753265329586928676837283816351635382508286528632))).map Grid.toRows)
private def box12112_7_gram124_run0 : Option (Grid 12) := box12112_7_gram124_run0Rows.map Grid.ofRows
private theorem box12112_7_gram124_run0_eq : (box12112_7_gram123_left.bind (run row12112Orientation.signs 32 0xa285a194b263b372a172a8b5a2859365b863b563b2639582b3729271a8b597839183b863b563b263b372b263b3729365b2639582b3729271b263b372b263b372b263b3729183b263b37672859365b1657632753271327285753265329586928676837283816351635382508286528632)) = box12112_7_gram124_run0 := by decide +kernel

private def box12112_7_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram124_run0.bind (run row12112Orientation.signs 24 0xa285a194b263b372a172a8b5a2859365b863b563b2639582b3729271a8b597839183b863b563b263b372b263b3729365))).map Grid.toRows)
private def box12112_7_gram124_run32 : Option (Grid 12) := box12112_7_gram124_run32Rows.map Grid.ofRows
private theorem box12112_7_gram124_run32_eq : (box12112_7_gram124_run0.bind (run row12112Orientation.signs 24 0xa285a194b263b372a172a8b5a2859365b863b563b2639582b3729271a8b597839183b863b563b263b372b263b3729365)) = box12112_7_gram124_run32 := by decide +kernel

private theorem box12112_7_gram124_run : box12112_7_gram123_left.bind (run row12112Orientation.signs 56 0xa285a194b263b372a172a8b5a2859365b863b563b2639582b3729271a8b597839183b863b563b263b372b263b3729365b2639582b3729271b263b372b263b372b263b3729183b263b37672859365b1657632753271327285753265329586928676837283816351635382508286528632) = box12112_7_gram124_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0xa285a194b263b372a172a8b5a2859365b863b563b2639582b3729271a8b597839183b863b563b263b372b263b3729365b2639582b3729271b263b372b263b372b263b3729183b263b37672859365b1657632753271327285753265329586928676837283816351635382508286528632 box12112_7_gram124_run0_eq (box12112_7_gram124_run32_eq)

private def box12112_7_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram124_run32 0 0 2 3 (24885805383072) false).map Grid.toRows)
private def box12112_7_gram124_left : Option (Grid 12) := box12112_7_gram124_leftRows.map Grid.ofRows
private theorem box12112_7_gram124_left_eq : splitChild? row12112Orientation.signs box12112_7_gram124_run32 0 0 2 3 (24885805383072) false = box12112_7_gram124_left := by decide +kernel

private def box12112_7_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram124_run32 0 0 2 3 (24885805383072) true).map Grid.toRows)
private def box12112_7_gram124_right : Option (Grid 12) := box12112_7_gram124_rightRows.map Grid.ofRows
private theorem box12112_7_gram124_right_eq : splitChild? row12112Orientation.signs box12112_7_gram124_run32 0 0 2 3 (24885805383072) true = box12112_7_gram124_right := by decide +kernel

private def box12112_7_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram124_left.bind (run row12112Orientation.signs 32 0xa052a2b1a0515021a15051baa0b8a0b7a8b5b1a5a1949183b563b2635163b0635382b372a1725062b8326532b1328132713261325132b032803270326032a051a7212130))).map Grid.toRows)
private def box12112_7_gram125_run0 : Option (Grid 12) := box12112_7_gram125_run0Rows.map Grid.ofRows
private theorem box12112_7_gram125_run0_eq : (box12112_7_gram124_left.bind (run row12112Orientation.signs 32 0xa052a2b1a0515021a15051baa0b8a0b7a8b5b1a5a1949183b563b2635163b0635382b372a1725062b8326532b1328132713261325132b032803270326032a051a7212130)) = box12112_7_gram125_run0 := by decide +kernel

private def box12112_7_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram125_run0.bind (run row12112Orientation.signs 2 0xa052a2b1))).map Grid.toRows)
private def box12112_7_gram125_run32 : Option (Grid 12) := box12112_7_gram125_run32Rows.map Grid.ofRows
private theorem box12112_7_gram125_run32_eq : (box12112_7_gram125_run0.bind (run row12112Orientation.signs 2 0xa052a2b1)) = box12112_7_gram125_run32 := by decide +kernel

private theorem box12112_7_gram125_run : box12112_7_gram124_left.bind (run row12112Orientation.signs 34 0xa052a2b1a0515021a15051baa0b8a0b7a8b5b1a5a1949183b563b2635163b0635382b372a1725062b8326532b1328132713261325132b032803270326032a051a7212130) = box12112_7_gram125_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xa052a2b1a0515021a15051baa0b8a0b7a8b5b1a5a1949183b563b2635163b0635382b372a1725062b8326532b1328132713261325132b032803270326032a051a7212130 box12112_7_gram125_run0_eq (box12112_7_gram125_run32_eq)

def box12112_7_gram125 : Tree 12 := .close 34 0xa052a2b1a0515021a15051baa0b8a0b7a8b5b1a5a1949183b563b2635163b0635382b372a1725062b8326532b1328132713261325132b032803270326032a051a7212130
private theorem box12112_7_gram125_checked : box12112_7_gram125.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram124_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram125_run (by decide +kernel)

private def box12112_7_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram124_right.bind (run row12112Orientation.signs 7 0xb1a5a1949183b132813251322130))).map Grid.toRows)
private def box12112_7_gram126_run0 : Option (Grid 12) := box12112_7_gram126_run0Rows.map Grid.ofRows
private theorem box12112_7_gram126_run0_eq : (box12112_7_gram124_right.bind (run row12112Orientation.signs 7 0xb1a5a1949183b132813251322130)) = box12112_7_gram126_run0 := by decide +kernel

private theorem box12112_7_gram126_run : box12112_7_gram124_right.bind (run row12112Orientation.signs 7 0xb1a5a1949183b132813251322130) = box12112_7_gram126_run0 :=
  box12112_7_gram126_run0_eq

def box12112_7_gram126 : Tree 12 := .close 7 0xb1a5a1949183b132813251322130
private theorem box12112_7_gram126_checked : box12112_7_gram126.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram124_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram126_run (by decide +kernel)

def box12112_7_gram124 : Tree 12 := .split 56 0xa285a194b263b372a172a8b5a2859365b863b563b2639582b3729271a8b597839183b863b563b263b372b263b3729365b2639582b3729271b263b372b263b372b263b3729183b263b37672859365b1657632753271327285753265329586928676837283816351635382508286528632 2 3 (24885805383072) box12112_7_gram125 box12112_7_gram126
private theorem box12112_7_gram124_checked : box12112_7_gram124.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram123_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram124_run box12112_7_gram124_left_eq box12112_7_gram124_right_eq box12112_7_gram125_checked box12112_7_gram126_checked

private def box12112_7_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram123_right.bind (run row12112Orientation.signs 29 0xa8b5b873b563b263b372b263b372b263b372b263b372b263b372b165b263b372b263b3727285b2637532b3767632728575327285768350828652))).map Grid.toRows)
private def box12112_7_gram127_run0 : Option (Grid 12) := box12112_7_gram127_run0Rows.map Grid.ofRows
private theorem box12112_7_gram127_run0_eq : (box12112_7_gram123_right.bind (run row12112Orientation.signs 29 0xa8b5b873b563b263b372b263b372b263b372b263b372b263b372b165b263b372b263b3727285b2637532b3767632728575327285768350828652)) = box12112_7_gram127_run0 := by decide +kernel

private theorem box12112_7_gram127_run : box12112_7_gram123_right.bind (run row12112Orientation.signs 29 0xa8b5b873b563b263b372b263b372b263b372b263b372b263b372b165b263b372b263b3727285b2637532b3767632728575327285768350828652) = box12112_7_gram127_run0 :=
  box12112_7_gram127_run0_eq

private def box12112_7_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram127_run0 0 0 2 3 (24885805383072) false).map Grid.toRows)
private def box12112_7_gram127_left : Option (Grid 12) := box12112_7_gram127_leftRows.map Grid.ofRows
private theorem box12112_7_gram127_left_eq : splitChild? row12112Orientation.signs box12112_7_gram127_run0 0 0 2 3 (24885805383072) false = box12112_7_gram127_left := by decide +kernel

private def box12112_7_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram127_run0 0 0 2 3 (24885805383072) true).map Grid.toRows)
private def box12112_7_gram127_right : Option (Grid 12) := box12112_7_gram127_rightRows.map Grid.ofRows
private theorem box12112_7_gram127_right_eq : splitChild? row12112Orientation.signs box12112_7_gram127_run0 0 0 2 3 (24885805383072) true = box12112_7_gram127_right := by decide +kernel

private def box12112_7_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram127_left.bind (run row12112Orientation.signs 32 0xa052a2b1a05150414031a150431054ba51baa0b8a8b5b1a5a194b873b563b263b06343b2b372a1729172a052b832b432b132713242514051421054ba9286a2857283b563b2635163b37280625062863265326132513260322130))).map Grid.toRows)
private def box12112_7_gram128_run0 : Option (Grid 12) := box12112_7_gram128_run0Rows.map Grid.ofRows
private theorem box12112_7_gram128_run0_eq : (box12112_7_gram127_left.bind (run row12112Orientation.signs 32 0xa052a2b1a05150414031a150431054ba51baa0b8a8b5b1a5a194b873b563b263b06343b2b372a1729172a052b832b432b132713242514051421054ba9286a2857283b563b2635163b37280625062863265326132513260322130)) = box12112_7_gram128_run0 := by decide +kernel

private def box12112_7_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram128_run0.bind (run row12112Orientation.signs 13 0xa052a2b1a05150414031a150431054ba51baa0b8a8b5b1a5a194))).map Grid.toRows)
private def box12112_7_gram128_run32 : Option (Grid 12) := box12112_7_gram128_run32Rows.map Grid.ofRows
private theorem box12112_7_gram128_run32_eq : (box12112_7_gram128_run0.bind (run row12112Orientation.signs 13 0xa052a2b1a05150414031a150431054ba51baa0b8a8b5b1a5a194)) = box12112_7_gram128_run32 := by decide +kernel

private theorem box12112_7_gram128_run : box12112_7_gram127_left.bind (run row12112Orientation.signs 45 0xa052a2b1a05150414031a150431054ba51baa0b8a8b5b1a5a194b873b563b263b06343b2b372a1729172a052b832b432b132713242514051421054ba9286a2857283b563b2635163b37280625062863265326132513260322130) = box12112_7_gram128_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xa052a2b1a05150414031a150431054ba51baa0b8a8b5b1a5a194b873b563b263b06343b2b372a1729172a052b832b432b132713242514051421054ba9286a2857283b563b2635163b37280625062863265326132513260322130 box12112_7_gram128_run0_eq (box12112_7_gram128_run32_eq)

def box12112_7_gram128 : Tree 12 := .close 45 0xa052a2b1a05150414031a150431054ba51baa0b8a8b5b1a5a194b873b563b263b06343b2b372a1729172a052b832b432b132713242514051421054ba9286a2857283b563b2635163b37280625062863265326132513260322130
private theorem box12112_7_gram128_checked : box12112_7_gram128.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram127_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram128_run (by decide +kernel)

private def box12112_7_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram127_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130))).map Grid.toRows)
private def box12112_7_gram129_run0 : Option (Grid 12) := box12112_7_gram129_run0Rows.map Grid.ofRows
private theorem box12112_7_gram129_run0_eq : (box12112_7_gram127_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130)) = box12112_7_gram129_run0 := by decide +kernel

private theorem box12112_7_gram129_run : box12112_7_gram127_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130) = box12112_7_gram129_run0 :=
  box12112_7_gram129_run0_eq

def box12112_7_gram129 : Tree 12 := .close 9 0xb1a5a19491839362b1328132513292712130
private theorem box12112_7_gram129_checked : box12112_7_gram129.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram127_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram129_run (by decide +kernel)

def box12112_7_gram127 : Tree 12 := .split 29 0xa8b5b873b563b263b372b263b372b263b372b263b372b263b372b165b263b372b263b3727285b2637532b3767632728575327285768350828652 2 3 (24885805383072) box12112_7_gram128 box12112_7_gram129
private theorem box12112_7_gram127_checked : box12112_7_gram127.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram123_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram127_run box12112_7_gram127_left_eq box12112_7_gram127_right_eq box12112_7_gram128_checked box12112_7_gram129_checked

def box12112_7_gram123 : Tree 12 := .split 3 0x516365326132 2 8 (-170034514266317) box12112_7_gram124 box12112_7_gram127
private theorem box12112_7_gram123_checked : box12112_7_gram123.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram115_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram123_run box12112_7_gram123_left_eq box12112_7_gram123_right_eq box12112_7_gram124_checked box12112_7_gram127_checked

def box12112_7_gram115 : Tree 12 := .split 6 0x728575327283516286322130 3 6 (-23929224488543) box12112_7_gram116 box12112_7_gram123
private theorem box12112_7_gram115_checked : box12112_7_gram115.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram114_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram115_run box12112_7_gram115_left_eq box12112_7_gram115_right_eq box12112_7_gram116_checked box12112_7_gram123_checked

private def box12112_7_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram114_right.bind (run row12112Orientation.signs 17 0x63216198819686738152513276916198819391839362516286328132613292712130))).map Grid.toRows)
private def box12112_7_gram130_run0 : Option (Grid 12) := box12112_7_gram130_run0Rows.map Grid.ofRows
private theorem box12112_7_gram130_run0_eq : (box12112_7_gram114_right.bind (run row12112Orientation.signs 17 0x63216198819686738152513276916198819391839362516286328132613292712130)) = box12112_7_gram130_run0 := by decide +kernel

private theorem box12112_7_gram130_run : box12112_7_gram114_right.bind (run row12112Orientation.signs 17 0x63216198819686738152513276916198819391839362516286328132613292712130) = box12112_7_gram130_run0 :=
  box12112_7_gram130_run0_eq

def box12112_7_gram130 : Tree 12 := .close 17 0x63216198819686738152513276916198819391839362516286328132613292712130
private theorem box12112_7_gram130_checked : box12112_7_gram130.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram114_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram130_run (by decide +kernel)

def box12112_7_gram114 : Tree 12 := .split 2 0xa2857285 2 3 (32405250666184) box12112_7_gram115 box12112_7_gram130
private theorem box12112_7_gram114_checked : box12112_7_gram114.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram112_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram114_run box12112_7_gram114_left_eq box12112_7_gram114_right_eq box12112_7_gram115_checked box12112_7_gram130_checked

def box12112_7_gram112 : Tree 12 := .split 5 0x75637683867386326532 2 8 (-181778218432960) box12112_7_gram113 box12112_7_gram114
private theorem box12112_7_gram112_checked : box12112_7_gram112.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram111_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram112_run box12112_7_gram112_left_eq box12112_7_gram112_right_eq box12112_7_gram113_checked box12112_7_gram114_checked

private def box12112_7_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram111_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132))).map Grid.toRows)
private def box12112_7_gram131_run0 : Option (Grid 12) := box12112_7_gram131_run0Rows.map Grid.ofRows
private theorem box12112_7_gram131_run0_eq : (box12112_7_gram111_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132)) = box12112_7_gram131_run0 := by decide +kernel

private theorem box12112_7_gram131_run : box12112_7_gram111_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132) = box12112_7_gram131_run0 :=
  box12112_7_gram131_run0_eq

private def box12112_7_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram131_run0 0 0 2 8 (-181778218432960) false).map Grid.toRows)
private def box12112_7_gram131_left : Option (Grid 12) := box12112_7_gram131_leftRows.map Grid.ofRows
private theorem box12112_7_gram131_left_eq : splitChild? row12112Orientation.signs box12112_7_gram131_run0 0 0 2 8 (-181778218432960) false = box12112_7_gram131_left := by decide +kernel

private def box12112_7_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram131_run0 0 0 2 8 (-181778218432960) true).map Grid.toRows)
private def box12112_7_gram131_right : Option (Grid 12) := box12112_7_gram131_rightRows.map Grid.ofRows
private theorem box12112_7_gram131_right_eq : splitChild? row12112Orientation.signs box12112_7_gram131_run0 0 0 2 8 (-181778218432960) true = box12112_7_gram131_right := by decide +kernel

private def box12112_7_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram131_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_7_gram132_run0 : Option (Grid 12) := box12112_7_gram132_run0Rows.map Grid.ofRows
private theorem box12112_7_gram132_run0_eq : (box12112_7_gram131_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_7_gram132_run0 := by decide +kernel

private theorem box12112_7_gram132_run : box12112_7_gram131_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_7_gram132_run0 :=
  box12112_7_gram132_run0_eq

def box12112_7_gram132 : Tree 12 := .close 1 0x8120
private theorem box12112_7_gram132_checked : box12112_7_gram132.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram131_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram132_run (by decide +kernel)

private def box12112_7_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram131_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_7_gram133_run0 : Option (Grid 12) := box12112_7_gram133_run0Rows.map Grid.ofRows
private theorem box12112_7_gram133_run0_eq : (box12112_7_gram131_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_7_gram133_run0 := by decide +kernel

private theorem box12112_7_gram133_run : box12112_7_gram131_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_7_gram133_run0 :=
  box12112_7_gram133_run0_eq

private def box12112_7_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram133_run0 0 0 2 3 (32405250666184) false).map Grid.toRows)
private def box12112_7_gram133_left : Option (Grid 12) := box12112_7_gram133_leftRows.map Grid.ofRows
private theorem box12112_7_gram133_left_eq : splitChild? row12112Orientation.signs box12112_7_gram133_run0 0 0 2 3 (32405250666184) false = box12112_7_gram133_left := by decide +kernel

private def box12112_7_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram133_run0 0 0 2 3 (32405250666184) true).map Grid.toRows)
private def box12112_7_gram133_right : Option (Grid 12) := box12112_7_gram133_rightRows.map Grid.ofRows
private theorem box12112_7_gram133_right_eq : splitChild? row12112Orientation.signs box12112_7_gram133_run0 0 0 2 3 (32405250666184) true = box12112_7_gram133_right := by decide +kernel

private def box12112_7_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram133_left.bind (run row12112Orientation.signs 8 0x72857532728575324210728351322130))).map Grid.toRows)
private def box12112_7_gram134_run0 : Option (Grid 12) := box12112_7_gram134_run0Rows.map Grid.ofRows
private theorem box12112_7_gram134_run0_eq : (box12112_7_gram133_left.bind (run row12112Orientation.signs 8 0x72857532728575324210728351322130)) = box12112_7_gram134_run0 := by decide +kernel

private theorem box12112_7_gram134_run : box12112_7_gram133_left.bind (run row12112Orientation.signs 8 0x72857532728575324210728351322130) = box12112_7_gram134_run0 :=
  box12112_7_gram134_run0_eq

private def box12112_7_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram134_run0 0 0 3 6 (196549327751) false).map Grid.toRows)
private def box12112_7_gram134_left : Option (Grid 12) := box12112_7_gram134_leftRows.map Grid.ofRows
private theorem box12112_7_gram134_left_eq : splitChild? row12112Orientation.signs box12112_7_gram134_run0 0 0 3 6 (196549327751) false = box12112_7_gram134_left := by decide +kernel

private def box12112_7_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram134_run0 0 0 3 6 (196549327751) true).map Grid.toRows)
private def box12112_7_gram134_right : Option (Grid 12) := box12112_7_gram134_rightRows.map Grid.ofRows
private theorem box12112_7_gram134_right_eq : splitChild? row12112Orientation.signs box12112_7_gram134_run0 0 0 3 6 (196549327751) true = box12112_7_gram134_right := by decide +kernel

private def box12112_7_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram134_left.bind (run row12112Orientation.signs 4 0xb263516365326132))).map Grid.toRows)
private def box12112_7_gram135_run0 : Option (Grid 12) := box12112_7_gram135_run0Rows.map Grid.ofRows
private theorem box12112_7_gram135_run0_eq : (box12112_7_gram134_left.bind (run row12112Orientation.signs 4 0xb263516365326132)) = box12112_7_gram135_run0 := by decide +kernel

private theorem box12112_7_gram135_run : box12112_7_gram134_left.bind (run row12112Orientation.signs 4 0xb263516365326132) = box12112_7_gram135_run0 :=
  box12112_7_gram135_run0_eq

private def box12112_7_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram135_run0 0 0 2 8 (-170034514266317) false).map Grid.toRows)
private def box12112_7_gram135_left : Option (Grid 12) := box12112_7_gram135_leftRows.map Grid.ofRows
private theorem box12112_7_gram135_left_eq : splitChild? row12112Orientation.signs box12112_7_gram135_run0 0 0 2 8 (-170034514266317) false = box12112_7_gram135_left := by decide +kernel

private def box12112_7_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram135_run0 0 0 2 8 (-170034514266317) true).map Grid.toRows)
private def box12112_7_gram135_right : Option (Grid 12) := box12112_7_gram135_rightRows.map Grid.ofRows
private theorem box12112_7_gram135_right_eq : splitChild? row12112Orientation.signs box12112_7_gram135_run0 0 0 2 8 (-170034514266317) true = box12112_7_gram135_right := by decide +kernel

private def box12112_7_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram135_left.bind (run row12112Orientation.signs 32 0xa6b3a653b372a3414321431042964365a1949183b263645342514051431054bab372a172b432927142514051431054baa3b7a28593659183b563b2639582b3729271405154baa8b59365b863b563b263b372b263b372b2639582b37271329271928672857563b263516350638653b38776837283b8638163538250828632))).map Grid.toRows)
private def box12112_7_gram136_run0 : Option (Grid 12) := box12112_7_gram136_run0Rows.map Grid.ofRows
private theorem box12112_7_gram136_run0_eq : (box12112_7_gram135_left.bind (run row12112Orientation.signs 32 0xa6b3a653b372a3414321431042964365a1949183b263645342514051431054bab372a172b432927142514051431054baa3b7a28593659183b563b2639582b3729271405154baa8b59365b863b563b263b372b263b372b2639582b37271329271928672857563b263516350638653b38776837283b8638163538250828632)) = box12112_7_gram136_run0 := by decide +kernel

private def box12112_7_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram136_run0.bind (run row12112Orientation.signs 31 0xa6b3a653b372a3414321431042964365a1949183b263645342514051431054bab372a172b432927142514051431054baa3b7a28593659183b563b2639582))).map Grid.toRows)
private def box12112_7_gram136_run32 : Option (Grid 12) := box12112_7_gram136_run32Rows.map Grid.ofRows
private theorem box12112_7_gram136_run32_eq : (box12112_7_gram136_run0.bind (run row12112Orientation.signs 31 0xa6b3a653b372a3414321431042964365a1949183b263645342514051431054bab372a172b432927142514051431054baa3b7a28593659183b563b2639582)) = box12112_7_gram136_run32 := by decide +kernel

private theorem box12112_7_gram136_run : box12112_7_gram135_left.bind (run row12112Orientation.signs 63 0xa6b3a653b372a3414321431042964365a1949183b263645342514051431054bab372a172b432927142514051431054baa3b7a28593659183b563b2639582b3729271405154baa8b59365b863b563b263b372b263b372b2639582b37271329271928672857563b263516350638653b38776837283b8638163538250828632) = box12112_7_gram136_run32 :=
  run_from_eq row12112Orientation.signs 32 31 0xa6b3a653b372a3414321431042964365a1949183b263645342514051431054bab372a172b432927142514051431054baa3b7a28593659183b563b2639582b3729271405154baa8b59365b863b563b263b372b263b372b2639582b37271329271928672857563b263516350638653b38776837283b8638163538250828632 box12112_7_gram136_run0_eq (box12112_7_gram136_run32_eq)

def box12112_7_gram136 : Tree 12 := .close 63 0xa6b3a653b372a3414321431042964365a1949183b263645342514051431054bab372a172b432927142514051431054baa3b7a28593659183b563b2639582b3729271405154baa8b59365b863b563b263b372b263b372b2639582b37271329271928672857563b263516350638653b38776837283b8638163538250828632
private theorem box12112_7_gram136_checked : box12112_7_gram136.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram135_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram136_run (by decide +kernel)

private def box12112_7_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram135_right.bind (run row12112Orientation.signs 23 0x3041436554bab4324310403143b2425154bab563b263b3727285b263b3727532b263b372b263b372b263b3727285))).map Grid.toRows)
private def box12112_7_gram137_run0 : Option (Grid 12) := box12112_7_gram137_run0Rows.map Grid.ofRows
private theorem box12112_7_gram137_run0_eq : (box12112_7_gram135_right.bind (run row12112Orientation.signs 23 0x3041436554bab4324310403143b2425154bab563b263b3727285b263b3727532b263b372b263b372b263b3727285)) = box12112_7_gram137_run0 := by decide +kernel

private theorem box12112_7_gram137_run : box12112_7_gram135_right.bind (run row12112Orientation.signs 23 0x3041436554bab4324310403143b2425154bab563b263b3727285b263b3727532b263b372b263b372b263b3727285) = box12112_7_gram137_run0 :=
  box12112_7_gram137_run0_eq

def box12112_7_gram137 : Tree 12 := .close 23 0x3041436554bab4324310403143b2425154bab563b263b3727285b263b3727532b263b372b263b372b263b3727285
private theorem box12112_7_gram137_checked : box12112_7_gram137.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram135_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram137_run (by decide +kernel)

def box12112_7_gram135 : Tree 12 := .split 4 0xb263516365326132 2 8 (-170034514266317) box12112_7_gram136 box12112_7_gram137
private theorem box12112_7_gram135_checked : box12112_7_gram135.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram134_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram135_run box12112_7_gram135_left_eq box12112_7_gram135_right_eq box12112_7_gram136_checked box12112_7_gram137_checked

private def box12112_7_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram134_right.bind (run row12112Orientation.signs 10 0xb372b263b372b263b372b165b263516365326132))).map Grid.toRows)
private def box12112_7_gram138_run0 : Option (Grid 12) := box12112_7_gram138_run0Rows.map Grid.ofRows
private theorem box12112_7_gram138_run0_eq : (box12112_7_gram134_right.bind (run row12112Orientation.signs 10 0xb372b263b372b263b372b165b263516365326132)) = box12112_7_gram138_run0 := by decide +kernel

private theorem box12112_7_gram138_run : box12112_7_gram134_right.bind (run row12112Orientation.signs 10 0xb372b263b372b263b372b165b263516365326132) = box12112_7_gram138_run0 :=
  box12112_7_gram138_run0_eq

private def box12112_7_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram138_run0 0 0 2 8 (-170034514266317) false).map Grid.toRows)
private def box12112_7_gram138_left : Option (Grid 12) := box12112_7_gram138_leftRows.map Grid.ofRows
private theorem box12112_7_gram138_left_eq : splitChild? row12112Orientation.signs box12112_7_gram138_run0 0 0 2 8 (-170034514266317) false = box12112_7_gram138_left := by decide +kernel

private def box12112_7_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram138_run0 0 0 2 8 (-170034514266317) true).map Grid.toRows)
private def box12112_7_gram138_right : Option (Grid 12) := box12112_7_gram138_rightRows.map Grid.ofRows
private theorem box12112_7_gram138_right_eq : splitChild? row12112Orientation.signs box12112_7_gram138_run0 0 0 2 8 (-170034514266317) true = box12112_7_gram138_right := by decide +kernel

private def box12112_7_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram138_left.bind (run row12112Orientation.signs 32 0x51bab1a4b5635163b453b372a172b132713254baa7b2b4324310a7b5a2857285b5637563b263b3724251405154ba5386a8b576837283b563b26351635063865353825082b8328632))).map Grid.toRows)
private def box12112_7_gram139_run0 : Option (Grid 12) := box12112_7_gram139_run0Rows.map Grid.ofRows
private theorem box12112_7_gram139_run0_eq : (box12112_7_gram138_left.bind (run row12112Orientation.signs 32 0x51bab1a4b5635163b453b372a172b132713254baa7b2b4324310a7b5a2857285b5637563b263b3724251405154ba5386a8b576837283b563b26351635063865353825082b8328632)) = box12112_7_gram139_run0 := by decide +kernel

private def box12112_7_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram139_run0.bind (run row12112Orientation.signs 4 0x51bab1a4b5635163))).map Grid.toRows)
private def box12112_7_gram139_run32 : Option (Grid 12) := box12112_7_gram139_run32Rows.map Grid.ofRows
private theorem box12112_7_gram139_run32_eq : (box12112_7_gram139_run0.bind (run row12112Orientation.signs 4 0x51bab1a4b5635163)) = box12112_7_gram139_run32 := by decide +kernel

private theorem box12112_7_gram139_run : box12112_7_gram138_left.bind (run row12112Orientation.signs 36 0x51bab1a4b5635163b453b372a172b132713254baa7b2b4324310a7b5a2857285b5637563b263b3724251405154ba5386a8b576837283b563b26351635063865353825082b8328632) = box12112_7_gram139_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x51bab1a4b5635163b453b372a172b132713254baa7b2b4324310a7b5a2857285b5637563b263b3724251405154ba5386a8b576837283b563b26351635063865353825082b8328632 box12112_7_gram139_run0_eq (box12112_7_gram139_run32_eq)

def box12112_7_gram139 : Tree 12 := .close 36 0x51bab1a4b5635163b453b372a172b132713254baa7b2b4324310a7b5a2857285b5637563b263b3724251405154ba5386a8b576837283b563b26351635063865353825082b8328632
private theorem box12112_7_gram139_checked : box12112_7_gram139.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram138_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram139_run (by decide +kernel)

private def box12112_7_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram138_right.bind (run row12112Orientation.signs 24 0xb1a4b432b132a132a3414310a1724031a3b5a285b56343b2b372425154baa3b7a8b5a7b5b863b563b263b3727285b263))).map Grid.toRows)
private def box12112_7_gram140_run0 : Option (Grid 12) := box12112_7_gram140_run0Rows.map Grid.ofRows
private theorem box12112_7_gram140_run0_eq : (box12112_7_gram138_right.bind (run row12112Orientation.signs 24 0xb1a4b432b132a132a3414310a1724031a3b5a285b56343b2b372425154baa3b7a8b5a7b5b863b563b263b3727285b263)) = box12112_7_gram140_run0 := by decide +kernel

private theorem box12112_7_gram140_run : box12112_7_gram138_right.bind (run row12112Orientation.signs 24 0xb1a4b432b132a132a3414310a1724031a3b5a285b56343b2b372425154baa3b7a8b5a7b5b863b563b263b3727285b263) = box12112_7_gram140_run0 :=
  box12112_7_gram140_run0_eq

def box12112_7_gram140 : Tree 12 := .close 24 0xb1a4b432b132a132a3414310a1724031a3b5a285b56343b2b372425154baa3b7a8b5a7b5b863b563b263b3727285b263
private theorem box12112_7_gram140_checked : box12112_7_gram140.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram138_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram140_run (by decide +kernel)

def box12112_7_gram138 : Tree 12 := .split 10 0xb372b263b372b263b372b165b263516365326132 2 8 (-170034514266317) box12112_7_gram139 box12112_7_gram140
private theorem box12112_7_gram138_checked : box12112_7_gram138.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram134_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram138_run box12112_7_gram138_left_eq box12112_7_gram138_right_eq box12112_7_gram139_checked box12112_7_gram140_checked

def box12112_7_gram134 : Tree 12 := .split 8 0x72857532728575324210728351322130 3 6 (196549327751) box12112_7_gram135 box12112_7_gram138
private theorem box12112_7_gram134_checked : box12112_7_gram134.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram133_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram134_run box12112_7_gram134_left_eq box12112_7_gram134_right_eq box12112_7_gram135_checked box12112_7_gram138_checked

private def box12112_7_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram133_right.bind (run row12112Orientation.signs 32 0x86418690849064806198819690866194907186906480703240819071403172858052703250328491439175217283918371835063865393629062815286326532813261325132603292712130))).map Grid.toRows)
private def box12112_7_gram141_run0 : Option (Grid 12) := box12112_7_gram141_run0Rows.map Grid.ofRows
private theorem box12112_7_gram141_run0_eq : (box12112_7_gram133_right.bind (run row12112Orientation.signs 32 0x86418690849064806198819690866194907186906480703240819071403172858052703250328491439175217283918371835063865393629062815286326532813261325132603292712130)) = box12112_7_gram141_run0 := by decide +kernel

private def box12112_7_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram141_run0.bind (run row12112Orientation.signs 6 0x864186908490648061988196))).map Grid.toRows)
private def box12112_7_gram141_run32 : Option (Grid 12) := box12112_7_gram141_run32Rows.map Grid.ofRows
private theorem box12112_7_gram141_run32_eq : (box12112_7_gram141_run0.bind (run row12112Orientation.signs 6 0x864186908490648061988196)) = box12112_7_gram141_run32 := by decide +kernel

private theorem box12112_7_gram141_run : box12112_7_gram133_right.bind (run row12112Orientation.signs 38 0x86418690849064806198819690866194907186906480703240819071403172858052703250328491439175217283918371835063865393629062815286326532813261325132603292712130) = box12112_7_gram141_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x86418690849064806198819690866194907186906480703240819071403172858052703250328491439175217283918371835063865393629062815286326532813261325132603292712130 box12112_7_gram141_run0_eq (box12112_7_gram141_run32_eq)

def box12112_7_gram141 : Tree 12 := .close 38 0x86418690849064806198819690866194907186906480703240819071403172858052703250328491439175217283918371835063865393629062815286326532813261325132603292712130
private theorem box12112_7_gram141_checked : box12112_7_gram141.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram133_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram141_run (by decide +kernel)

def box12112_7_gram133 : Tree 12 := .split 1 0x7285 2 3 (32405250666184) box12112_7_gram134 box12112_7_gram141
private theorem box12112_7_gram133_checked : box12112_7_gram133.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram131_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram133_run box12112_7_gram133_left_eq box12112_7_gram133_right_eq box12112_7_gram134_checked box12112_7_gram141_checked

def box12112_7_gram131 : Tree 12 := .split 6 0x756376835163516265326132 2 8 (-181778218432960) box12112_7_gram132 box12112_7_gram133
private theorem box12112_7_gram131_checked : box12112_7_gram131.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram111_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram131_run box12112_7_gram131_left_eq box12112_7_gram131_right_eq box12112_7_gram132_checked box12112_7_gram133_checked

def box12112_7_gram111 : Tree 12 := .split 2 0x86322130 3 6 (-11866337580396) box12112_7_gram112 box12112_7_gram131
private theorem box12112_7_gram111_checked : box12112_7_gram111.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram110_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram111_run box12112_7_gram111_left_eq box12112_7_gram111_right_eq box12112_7_gram112_checked box12112_7_gram131_checked

private def box12112_7_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram110_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_7_gram142_run0 : Option (Grid 12) := box12112_7_gram142_run0Rows.map Grid.ofRows
private theorem box12112_7_gram142_run0_eq : (box12112_7_gram110_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_7_gram142_run0 := by decide +kernel

private theorem box12112_7_gram142_run : box12112_7_gram110_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_7_gram142_run0 :=
  box12112_7_gram142_run0_eq

def box12112_7_gram142 : Tree 12 := .close 1 0x8032
private theorem box12112_7_gram142_checked : box12112_7_gram142.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram110_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram142_run (by decide +kernel)

def box12112_7_gram110 : Tree 12 := .split 0 0x0 2 3 (47444141232409) box12112_7_gram111 box12112_7_gram142
theorem box12112_7_gram110_checked : box12112_7_gram110.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram109_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram110_run box12112_7_gram110_left_eq box12112_7_gram110_right_eq box12112_7_gram111_checked box12112_7_gram142_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
