module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

/-! # Gram checks for row 12112 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_28_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram656_right.bind (run row12112Orientation.signs 12 0x321082316130213032107283425365828132603282312130))).map Grid.toRows)
private def box12112_28_gram914_run0 : Option (Grid 12) := box12112_28_gram914_run0Rows.map Grid.ofRows
private theorem box12112_28_gram914_run0_eq : (box12112_28_gram656_right.bind (run row12112Orientation.signs 12 0x321082316130213032107283425365828132603282312130)) = box12112_28_gram914_run0 := by decide +kernel

private theorem box12112_28_gram914_run : box12112_28_gram656_right.bind (run row12112Orientation.signs 12 0x321082316130213032107283425365828132603282312130) = box12112_28_gram914_run0 :=
  box12112_28_gram914_run0_eq

private def box12112_28_gram914_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram914_run0 0 0 3 6 (68002921368468) false).map Grid.toRows)
private def box12112_28_gram914_left : Option (Grid 12) := box12112_28_gram914_leftRows.map Grid.ofRows
private theorem box12112_28_gram914_left_eq : splitChild? row12112Orientation.signs box12112_28_gram914_run0 0 0 3 6 (68002921368468) false = box12112_28_gram914_left := by decide +kernel

private def box12112_28_gram914_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram914_run0 0 0 3 6 (68002921368468) true).map Grid.toRows)
private def box12112_28_gram914_right : Option (Grid 12) := box12112_28_gram914_rightRows.map Grid.ofRows
private theorem box12112_28_gram914_right_eq : splitChild? row12112Orientation.signs box12112_28_gram914_run0 0 0 3 6 (68002921368468) true = box12112_28_gram914_right := by decide +kernel

private def box12112_28_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram914_left.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_28_gram915_run0 : Option (Grid 12) := box12112_28_gram915_run0Rows.map Grid.ofRows
private theorem box12112_28_gram915_run0_eq : (box12112_28_gram914_left.bind (run row12112Orientation.signs 1 0x8632)) = box12112_28_gram915_run0 := by decide +kernel

private theorem box12112_28_gram915_run : box12112_28_gram914_left.bind (run row12112Orientation.signs 1 0x8632) = box12112_28_gram915_run0 :=
  box12112_28_gram915_run0_eq

private def box12112_28_gram915_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram915_run0 0 0 3 6 (44479290965040) false).map Grid.toRows)
private def box12112_28_gram915_left : Option (Grid 12) := box12112_28_gram915_leftRows.map Grid.ofRows
private theorem box12112_28_gram915_left_eq : splitChild? row12112Orientation.signs box12112_28_gram915_run0 0 0 3 6 (44479290965040) false = box12112_28_gram915_left := by decide +kernel

private def box12112_28_gram915_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram915_run0 0 0 3 6 (44479290965040) true).map Grid.toRows)
private def box12112_28_gram915_right : Option (Grid 12) := box12112_28_gram915_rightRows.map Grid.ofRows
private theorem box12112_28_gram915_right_eq : splitChild? row12112Orientation.signs box12112_28_gram915_run0 0 0 3 6 (44479290965040) true = box12112_28_gram915_right := by decide +kernel

private theorem box12112_28_gram916_run : box12112_28_gram915_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram915_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram915_left

private def box12112_28_gram916_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram915_left 0 0 2 3 (93535722564008) false).map Grid.toRows)
private def box12112_28_gram916_left : Option (Grid 12) := box12112_28_gram916_leftRows.map Grid.ofRows
private theorem box12112_28_gram916_left_eq : splitChild? row12112Orientation.signs box12112_28_gram915_left 0 0 2 3 (93535722564008) false = box12112_28_gram916_left := by decide +kernel

private def box12112_28_gram916_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram915_left 0 0 2 3 (93535722564008) true).map Grid.toRows)
private def box12112_28_gram916_right : Option (Grid 12) := box12112_28_gram916_rightRows.map Grid.ofRows
private theorem box12112_28_gram916_right_eq : splitChild? row12112Orientation.signs box12112_28_gram915_left 0 0 2 3 (93535722564008) true = box12112_28_gram916_right := by decide +kernel

private def box12112_28_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram916_left.bind (run row12112Orientation.signs 13 0x4210403143919362927172839183936281326132603292712130))).map Grid.toRows)
private def box12112_28_gram917_run0 : Option (Grid 12) := box12112_28_gram917_run0Rows.map Grid.ofRows
private theorem box12112_28_gram917_run0_eq : (box12112_28_gram916_left.bind (run row12112Orientation.signs 13 0x4210403143919362927172839183936281326132603292712130)) = box12112_28_gram917_run0 := by decide +kernel

private theorem box12112_28_gram917_run : box12112_28_gram916_left.bind (run row12112Orientation.signs 13 0x4210403143919362927172839183936281326132603292712130) = box12112_28_gram917_run0 :=
  box12112_28_gram917_run0_eq

private def box12112_28_gram917_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram917_run0 0 0 2 8 (-132803403636553) false).map Grid.toRows)
private def box12112_28_gram917_left : Option (Grid 12) := box12112_28_gram917_leftRows.map Grid.ofRows
private theorem box12112_28_gram917_left_eq : splitChild? row12112Orientation.signs box12112_28_gram917_run0 0 0 2 8 (-132803403636553) false = box12112_28_gram917_left := by decide +kernel

private def box12112_28_gram917_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram917_run0 0 0 2 8 (-132803403636553) true).map Grid.toRows)
private def box12112_28_gram917_right : Option (Grid 12) := box12112_28_gram917_rightRows.map Grid.ofRows
private theorem box12112_28_gram917_right_eq : splitChild? row12112Orientation.signs box12112_28_gram917_run0 0 0 2 8 (-132803403636553) true = box12112_28_gram917_right := by decide +kernel

private def box12112_28_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram917_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_28_gram918_run0 : Option (Grid 12) := box12112_28_gram918_run0Rows.map Grid.ofRows
private theorem box12112_28_gram918_run0_eq : (box12112_28_gram917_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_28_gram918_run0 := by decide +kernel

private theorem box12112_28_gram918_run : box12112_28_gram917_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_28_gram918_run0 :=
  box12112_28_gram918_run0_eq

def box12112_28_gram918 : Tree 12 := .close 1 0x8032
private theorem box12112_28_gram918_checked : box12112_28_gram918.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram917_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram918_run (by decide +kernel)

private def box12112_28_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram917_right.bind (run row12112Orientation.signs 17 0x61946132326163216430619440634031432164304210403143214391918393828132))).map Grid.toRows)
private def box12112_28_gram919_run0 : Option (Grid 12) := box12112_28_gram919_run0Rows.map Grid.ofRows
private theorem box12112_28_gram919_run0_eq : (box12112_28_gram917_right.bind (run row12112Orientation.signs 17 0x61946132326163216430619440634031432164304210403143214391918393828132)) = box12112_28_gram919_run0 := by decide +kernel

private theorem box12112_28_gram919_run : box12112_28_gram917_right.bind (run row12112Orientation.signs 17 0x61946132326163216430619440634031432164304210403143214391918393828132) = box12112_28_gram919_run0 :=
  box12112_28_gram919_run0_eq

def box12112_28_gram919 : Tree 12 := .close 17 0x61946132326163216430619440634031432164304210403143214391918393828132
private theorem box12112_28_gram919_checked : box12112_28_gram919.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram917_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram919_run (by decide +kernel)

def box12112_28_gram917 : Tree 12 := .split 13 0x4210403143919362927172839183936281326132603292712130 2 8 (-132803403636553) box12112_28_gram918 box12112_28_gram919
private theorem box12112_28_gram917_checked : box12112_28_gram917.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram916_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram917_run box12112_28_gram917_left_eq box12112_28_gram917_right_eq box12112_28_gram918_checked box12112_28_gram919_checked

private def box12112_28_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram916_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_28_gram920_run0 : Option (Grid 12) := box12112_28_gram920_run0Rows.map Grid.ofRows
private theorem box12112_28_gram920_run0_eq : (box12112_28_gram916_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_28_gram920_run0 := by decide +kernel

private theorem box12112_28_gram920_run : box12112_28_gram916_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_28_gram920_run0 :=
  box12112_28_gram920_run0_eq

def box12112_28_gram920 : Tree 12 := .close 1 0x8032
private theorem box12112_28_gram920_checked : box12112_28_gram920.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram916_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram920_run (by decide +kernel)

def box12112_28_gram916 : Tree 12 := .split 0 0x0 2 3 (93535722564008) box12112_28_gram917 box12112_28_gram920
private theorem box12112_28_gram916_checked : box12112_28_gram916.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram915_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram916_run box12112_28_gram916_left_eq box12112_28_gram916_right_eq box12112_28_gram917_checked box12112_28_gram920_checked

private def box12112_28_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram915_right.bind (run row12112Orientation.signs 5 0x51205063658286736032))).map Grid.toRows)
private def box12112_28_gram921_run0 : Option (Grid 12) := box12112_28_gram921_run0Rows.map Grid.ofRows
private theorem box12112_28_gram921_run0_eq : (box12112_28_gram915_right.bind (run row12112Orientation.signs 5 0x51205063658286736032)) = box12112_28_gram921_run0 := by decide +kernel

private theorem box12112_28_gram921_run : box12112_28_gram915_right.bind (run row12112Orientation.signs 5 0x51205063658286736032) = box12112_28_gram921_run0 :=
  box12112_28_gram921_run0_eq

private def box12112_28_gram921_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram921_run0 0 0 2 3 (93535722564008) false).map Grid.toRows)
private def box12112_28_gram921_left : Option (Grid 12) := box12112_28_gram921_leftRows.map Grid.ofRows
private theorem box12112_28_gram921_left_eq : splitChild? row12112Orientation.signs box12112_28_gram921_run0 0 0 2 3 (93535722564008) false = box12112_28_gram921_left := by decide +kernel

private def box12112_28_gram921_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram921_run0 0 0 2 3 (93535722564008) true).map Grid.toRows)
private def box12112_28_gram921_right : Option (Grid 12) := box12112_28_gram921_rightRows.map Grid.ofRows
private theorem box12112_28_gram921_right_eq : splitChild? row12112Orientation.signs box12112_28_gram921_run0 0 0 2 3 (93535722564008) true = box12112_28_gram921_right := by decide +kernel

private def box12112_28_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram921_left.bind (run row12112Orientation.signs 7 0x7521b1607283b063613251322130))).map Grid.toRows)
private def box12112_28_gram922_run0 : Option (Grid 12) := box12112_28_gram922_run0Rows.map Grid.ofRows
private theorem box12112_28_gram922_run0_eq : (box12112_28_gram921_left.bind (run row12112Orientation.signs 7 0x7521b1607283b063613251322130)) = box12112_28_gram922_run0 := by decide +kernel

private theorem box12112_28_gram922_run : box12112_28_gram921_left.bind (run row12112Orientation.signs 7 0x7521b1607283b063613251322130) = box12112_28_gram922_run0 :=
  box12112_28_gram922_run0_eq

private def box12112_28_gram922_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram922_run0 0 0 2 8 (-132803403636553) false).map Grid.toRows)
private def box12112_28_gram922_left : Option (Grid 12) := box12112_28_gram922_leftRows.map Grid.ofRows
private theorem box12112_28_gram922_left_eq : splitChild? row12112Orientation.signs box12112_28_gram922_run0 0 0 2 8 (-132803403636553) false = box12112_28_gram922_left := by decide +kernel

private def box12112_28_gram922_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram922_run0 0 0 2 8 (-132803403636553) true).map Grid.toRows)
private def box12112_28_gram922_right : Option (Grid 12) := box12112_28_gram922_rightRows.map Grid.ofRows
private theorem box12112_28_gram922_right_eq : splitChild? row12112Orientation.signs box12112_28_gram922_run0 0 0 2 8 (-132803403636553) true = box12112_28_gram922_right := by decide +kernel

private def box12112_28_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram922_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_28_gram923_run0 : Option (Grid 12) := box12112_28_gram923_run0Rows.map Grid.ofRows
private theorem box12112_28_gram923_run0_eq : (box12112_28_gram922_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_28_gram923_run0 := by decide +kernel

private theorem box12112_28_gram923_run : box12112_28_gram922_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_28_gram923_run0 :=
  box12112_28_gram923_run0_eq

def box12112_28_gram923 : Tree 12 := .close 1 0x8032
private theorem box12112_28_gram923_checked : box12112_28_gram923.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram922_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram923_run (by decide +kernel)

private def box12112_28_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram922_right.bind (run row12112Orientation.signs 5 0x92714210728571838132))).map Grid.toRows)
private def box12112_28_gram924_run0 : Option (Grid 12) := box12112_28_gram924_run0Rows.map Grid.ofRows
private theorem box12112_28_gram924_run0_eq : (box12112_28_gram922_right.bind (run row12112Orientation.signs 5 0x92714210728571838132)) = box12112_28_gram924_run0 := by decide +kernel

private theorem box12112_28_gram924_run : box12112_28_gram922_right.bind (run row12112Orientation.signs 5 0x92714210728571838132) = box12112_28_gram924_run0 :=
  box12112_28_gram924_run0_eq

private def box12112_28_gram924_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram924_run0 0 0 3 6 (56241106166754) false).map Grid.toRows)
private def box12112_28_gram924_left : Option (Grid 12) := box12112_28_gram924_leftRows.map Grid.ofRows
private theorem box12112_28_gram924_left_eq : splitChild? row12112Orientation.signs box12112_28_gram924_run0 0 0 3 6 (56241106166754) false = box12112_28_gram924_left := by decide +kernel

private def box12112_28_gram924_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram924_run0 0 0 3 6 (56241106166754) true).map Grid.toRows)
private def box12112_28_gram924_right : Option (Grid 12) := box12112_28_gram924_rightRows.map Grid.ofRows
private theorem box12112_28_gram924_right_eq : splitChild? row12112Orientation.signs box12112_28_gram924_run0 0 0 3 6 (56241106166754) true = box12112_28_gram924_right := by decide +kernel

private def box12112_28_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram924_left.bind (run row12112Orientation.signs 28 0x6031632161946491643061949183936243216430421092864031432186909062439190719286918386737063936290628632763261326032))).map Grid.toRows)
private def box12112_28_gram925_run0 : Option (Grid 12) := box12112_28_gram925_run0Rows.map Grid.ofRows
private theorem box12112_28_gram925_run0_eq : (box12112_28_gram924_left.bind (run row12112Orientation.signs 28 0x6031632161946491643061949183936243216430421092864031432186909062439190719286918386737063936290628632763261326032)) = box12112_28_gram925_run0 := by decide +kernel

private theorem box12112_28_gram925_run : box12112_28_gram924_left.bind (run row12112Orientation.signs 28 0x6031632161946491643061949183936243216430421092864031432186909062439190719286918386737063936290628632763261326032) = box12112_28_gram925_run0 :=
  box12112_28_gram925_run0_eq

def box12112_28_gram925 : Tree 12 := .close 28 0x6031632161946491643061949183936243216430421092864031432186909062439190719286918386737063936290628632763261326032
private theorem box12112_28_gram925_checked : box12112_28_gram925.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram924_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram925_run (by decide +kernel)

private def box12112_28_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram924_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b37243919183b2639362))).map Grid.toRows)
private def box12112_28_gram926_run0 : Option (Grid 12) := box12112_28_gram926_run0Rows.map Grid.ofRows
private theorem box12112_28_gram926_run0_eq : (box12112_28_gram924_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b37243919183b2639362)) = box12112_28_gram926_run0 := by decide +kernel

private theorem box12112_28_gram926_run : box12112_28_gram924_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b37243919183b2639362) = box12112_28_gram926_run0 :=
  box12112_28_gram926_run0_eq

private def box12112_28_gram926_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram926_run0 0 0 2 3 (85637601760344) false).map Grid.toRows)
private def box12112_28_gram926_left : Option (Grid 12) := box12112_28_gram926_leftRows.map Grid.ofRows
private theorem box12112_28_gram926_left_eq : splitChild? row12112Orientation.signs box12112_28_gram926_run0 0 0 2 3 (85637601760344) false = box12112_28_gram926_left := by decide +kernel

private def box12112_28_gram926_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram926_run0 0 0 2 3 (85637601760344) true).map Grid.toRows)
private def box12112_28_gram926_right : Option (Grid 12) := box12112_28_gram926_rightRows.map Grid.ofRows
private theorem box12112_28_gram926_right_eq : splitChild? row12112Orientation.signs box12112_28_gram926_run0 0 0 2 3 (85637601760344) true = box12112_28_gram926_right := by decide +kernel

private def box12112_28_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram926_left.bind (run row12112Orientation.signs 19 0xb241b421423042634063b172b432713243216430423042107283b263b3726032403143212130))).map Grid.toRows)
private def box12112_28_gram927_run0 : Option (Grid 12) := box12112_28_gram927_run0Rows.map Grid.ofRows
private theorem box12112_28_gram927_run0_eq : (box12112_28_gram926_left.bind (run row12112Orientation.signs 19 0xb241b421423042634063b172b432713243216430423042107283b263b3726032403143212130)) = box12112_28_gram927_run0 := by decide +kernel

private theorem box12112_28_gram927_run : box12112_28_gram926_left.bind (run row12112Orientation.signs 19 0xb241b421423042634063b172b432713243216430423042107283b263b3726032403143212130) = box12112_28_gram927_run0 :=
  box12112_28_gram927_run0_eq

def box12112_28_gram927 : Tree 12 := .close 19 0xb241b421423042634063b172b432713243216430423042107283b263b3726032403143212130
private theorem box12112_28_gram927_checked : box12112_28_gram927.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram926_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram927_run (by decide +kernel)

private def box12112_28_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram926_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_28_gram928_run0 : Option (Grid 12) := box12112_28_gram928_run0Rows.map Grid.ofRows
private theorem box12112_28_gram928_run0_eq : (box12112_28_gram926_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_28_gram928_run0 := by decide +kernel

private theorem box12112_28_gram928_run : box12112_28_gram926_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_28_gram928_run0 :=
  box12112_28_gram928_run0_eq

def box12112_28_gram928 : Tree 12 := .close 1 0x8032
private theorem box12112_28_gram928_checked : box12112_28_gram928.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram926_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram928_run (by decide +kernel)

def box12112_28_gram926 : Tree 12 := .split 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b37243919183b2639362 2 3 (85637601760344) box12112_28_gram927 box12112_28_gram928
private theorem box12112_28_gram926_checked : box12112_28_gram926.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram924_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram926_run box12112_28_gram926_left_eq box12112_28_gram926_right_eq box12112_28_gram927_checked box12112_28_gram928_checked

def box12112_28_gram924 : Tree 12 := .split 5 0x92714210728571838132 3 6 (56241106166754) box12112_28_gram925 box12112_28_gram926
private theorem box12112_28_gram924_checked : box12112_28_gram924.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram922_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram924_run box12112_28_gram924_left_eq box12112_28_gram924_right_eq box12112_28_gram925_checked box12112_28_gram926_checked

def box12112_28_gram922 : Tree 12 := .split 7 0x7521b1607283b063613251322130 2 8 (-132803403636553) box12112_28_gram923 box12112_28_gram924
private theorem box12112_28_gram922_checked : box12112_28_gram922.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram921_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram922_run box12112_28_gram922_left_eq box12112_28_gram922_right_eq box12112_28_gram923_checked box12112_28_gram924_checked

private def box12112_28_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram921_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_28_gram929_run0 : Option (Grid 12) := box12112_28_gram929_run0Rows.map Grid.ofRows
private theorem box12112_28_gram929_run0_eq : (box12112_28_gram921_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_28_gram929_run0 := by decide +kernel

private theorem box12112_28_gram929_run : box12112_28_gram921_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_28_gram929_run0 :=
  box12112_28_gram929_run0_eq

def box12112_28_gram929 : Tree 12 := .close 1 0x8032
private theorem box12112_28_gram929_checked : box12112_28_gram929.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram921_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram929_run (by decide +kernel)

def box12112_28_gram921 : Tree 12 := .split 5 0x51205063658286736032 2 3 (93535722564008) box12112_28_gram922 box12112_28_gram929
private theorem box12112_28_gram921_checked : box12112_28_gram921.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram915_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram921_run box12112_28_gram921_left_eq box12112_28_gram921_right_eq box12112_28_gram922_checked box12112_28_gram929_checked

def box12112_28_gram915 : Tree 12 := .split 1 0x8632 3 6 (44479290965040) box12112_28_gram916 box12112_28_gram921
private theorem box12112_28_gram915_checked : box12112_28_gram915.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram914_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram915_run box12112_28_gram915_left_eq box12112_28_gram915_right_eq box12112_28_gram916_checked box12112_28_gram921_checked

private theorem box12112_28_gram930_run : box12112_28_gram914_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram914_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram914_right

private def box12112_28_gram930_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram914_right 0 0 3 6 (91526551771896) false).map Grid.toRows)
private def box12112_28_gram930_left : Option (Grid 12) := box12112_28_gram930_leftRows.map Grid.ofRows
private theorem box12112_28_gram930_left_eq : splitChild? row12112Orientation.signs box12112_28_gram914_right 0 0 3 6 (91526551771896) false = box12112_28_gram930_left := by decide +kernel

private def box12112_28_gram930_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram914_right 0 0 3 6 (91526551771896) true).map Grid.toRows)
private def box12112_28_gram930_right : Option (Grid 12) := box12112_28_gram930_rightRows.map Grid.ofRows
private theorem box12112_28_gram930_right_eq : splitChild? row12112Orientation.signs box12112_28_gram914_right 0 0 3 6 (91526551771896) true = box12112_28_gram930_right := by decide +kernel

private theorem box12112_28_gram931_run : box12112_28_gram930_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram930_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram930_left

private def box12112_28_gram931_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram930_left 0 0 2 3 (93535722564008) false).map Grid.toRows)
private def box12112_28_gram931_left : Option (Grid 12) := box12112_28_gram931_leftRows.map Grid.ofRows
private theorem box12112_28_gram931_left_eq : splitChild? row12112Orientation.signs box12112_28_gram930_left 0 0 2 3 (93535722564008) false = box12112_28_gram931_left := by decide +kernel

private def box12112_28_gram931_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram930_left 0 0 2 3 (93535722564008) true).map Grid.toRows)
private def box12112_28_gram931_right : Option (Grid 12) := box12112_28_gram931_rightRows.map Grid.ofRows
private theorem box12112_28_gram931_right_eq : splitChild? row12112Orientation.signs box12112_28_gram930_left 0 0 2 3 (93535722564008) true = box12112_28_gram931_right := by decide +kernel

private def box12112_28_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram931_left.bind (run row12112Orientation.signs 8 0x752151327283b1625162653261322130))).map Grid.toRows)
private def box12112_28_gram932_run0 : Option (Grid 12) := box12112_28_gram932_run0Rows.map Grid.ofRows
private theorem box12112_28_gram932_run0_eq : (box12112_28_gram931_left.bind (run row12112Orientation.signs 8 0x752151327283b1625162653261322130)) = box12112_28_gram932_run0 := by decide +kernel

private theorem box12112_28_gram932_run : box12112_28_gram931_left.bind (run row12112Orientation.signs 8 0x752151327283b1625162653261322130) = box12112_28_gram932_run0 :=
  box12112_28_gram932_run0_eq

private def box12112_28_gram932_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram932_run0 0 0 2 8 (-132803403636553) false).map Grid.toRows)
private def box12112_28_gram932_left : Option (Grid 12) := box12112_28_gram932_leftRows.map Grid.ofRows
private theorem box12112_28_gram932_left_eq : splitChild? row12112Orientation.signs box12112_28_gram932_run0 0 0 2 8 (-132803403636553) false = box12112_28_gram932_left := by decide +kernel

private def box12112_28_gram932_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram932_run0 0 0 2 8 (-132803403636553) true).map Grid.toRows)
private def box12112_28_gram932_right : Option (Grid 12) := box12112_28_gram932_rightRows.map Grid.ofRows
private theorem box12112_28_gram932_right_eq : splitChild? row12112Orientation.signs box12112_28_gram932_run0 0 0 2 8 (-132803403636553) true = box12112_28_gram932_right := by decide +kernel

private def box12112_28_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram932_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_28_gram933_run0 : Option (Grid 12) := box12112_28_gram933_run0Rows.map Grid.ofRows
private theorem box12112_28_gram933_run0_eq : (box12112_28_gram932_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_28_gram933_run0 := by decide +kernel

private theorem box12112_28_gram933_run : box12112_28_gram932_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_28_gram933_run0 :=
  box12112_28_gram933_run0_eq

def box12112_28_gram933 : Tree 12 := .close 1 0x8032
private theorem box12112_28_gram933_checked : box12112_28_gram933.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram932_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram933_run (by decide +kernel)

private def box12112_28_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram932_right.bind (run row12112Orientation.signs 2 0x92717285))).map Grid.toRows)
private def box12112_28_gram934_run0 : Option (Grid 12) := box12112_28_gram934_run0Rows.map Grid.ofRows
private theorem box12112_28_gram934_run0_eq : (box12112_28_gram932_right.bind (run row12112Orientation.signs 2 0x92717285)) = box12112_28_gram934_run0 := by decide +kernel

private theorem box12112_28_gram934_run : box12112_28_gram932_right.bind (run row12112Orientation.signs 2 0x92717285) = box12112_28_gram934_run0 :=
  box12112_28_gram934_run0_eq

private def box12112_28_gram934_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram934_run0 0 0 3 6 (79764736570182) false).map Grid.toRows)
private def box12112_28_gram934_left : Option (Grid 12) := box12112_28_gram934_leftRows.map Grid.ofRows
private theorem box12112_28_gram934_left_eq : splitChild? row12112Orientation.signs box12112_28_gram934_run0 0 0 3 6 (79764736570182) false = box12112_28_gram934_left := by decide +kernel

private def box12112_28_gram934_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram934_run0 0 0 3 6 (79764736570182) true).map Grid.toRows)
private def box12112_28_gram934_right : Option (Grid 12) := box12112_28_gram934_rightRows.map Grid.ofRows
private theorem box12112_28_gram934_right_eq : splitChild? row12112Orientation.signs box12112_28_gram934_run0 0 0 3 6 (79764736570182) true = box12112_28_gram934_right := by decide +kernel

private def box12112_28_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram934_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b372b263b372b263b372b263))).map Grid.toRows)
private def box12112_28_gram935_run0 : Option (Grid 12) := box12112_28_gram935_run0Rows.map Grid.ofRows
private theorem box12112_28_gram935_run0_eq : (box12112_28_gram934_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b372b263b372b263b372b263)) = box12112_28_gram935_run0 := by decide +kernel

private theorem box12112_28_gram935_run : box12112_28_gram934_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b372b263b372b263b372b263) = box12112_28_gram935_run0 :=
  box12112_28_gram935_run0_eq

private def box12112_28_gram935_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram935_run0 0 0 2 3 (85637601760344) false).map Grid.toRows)
private def box12112_28_gram935_left : Option (Grid 12) := box12112_28_gram935_leftRows.map Grid.ofRows
private theorem box12112_28_gram935_left_eq : splitChild? row12112Orientation.signs box12112_28_gram935_run0 0 0 2 3 (85637601760344) false = box12112_28_gram935_left := by decide +kernel

private def box12112_28_gram935_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram935_run0 0 0 2 3 (85637601760344) true).map Grid.toRows)
private def box12112_28_gram935_right : Option (Grid 12) := box12112_28_gram935_rightRows.map Grid.ofRows
private theorem box12112_28_gram935_right_eq : splitChild? row12112Orientation.signs box12112_28_gram935_run0 0 0 2 3 (85637601760344) true = box12112_28_gram935_right := by decide +kernel

private def box12112_28_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram935_left.bind (run row12112Orientation.signs 27 0xb241b4214296b1726451425154bab563b263b372b4324321b263b372653271324391425142107283b263b37293629162613251322130))).map Grid.toRows)
private def box12112_28_gram936_run0 : Option (Grid 12) := box12112_28_gram936_run0Rows.map Grid.ofRows
private theorem box12112_28_gram936_run0_eq : (box12112_28_gram935_left.bind (run row12112Orientation.signs 27 0xb241b4214296b1726451425154bab563b263b372b4324321b263b372653271324391425142107283b263b37293629162613251322130)) = box12112_28_gram936_run0 := by decide +kernel

private theorem box12112_28_gram936_run : box12112_28_gram935_left.bind (run row12112Orientation.signs 27 0xb241b4214296b1726451425154bab563b263b372b4324321b263b372653271324391425142107283b263b37293629162613251322130) = box12112_28_gram936_run0 :=
  box12112_28_gram936_run0_eq

def box12112_28_gram936 : Tree 12 := .close 27 0xb241b4214296b1726451425154bab563b263b372b4324321b263b372653271324391425142107283b263b37293629162613251322130
private theorem box12112_28_gram936_checked : box12112_28_gram936.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram935_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram936_run (by decide +kernel)

private def box12112_28_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram935_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_28_gram937_run0 : Option (Grid 12) := box12112_28_gram937_run0Rows.map Grid.ofRows
private theorem box12112_28_gram937_run0_eq : (box12112_28_gram935_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_28_gram937_run0 := by decide +kernel

private theorem box12112_28_gram937_run : box12112_28_gram935_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_28_gram937_run0 :=
  box12112_28_gram937_run0_eq

def box12112_28_gram937 : Tree 12 := .close 1 0x8032
private theorem box12112_28_gram937_checked : box12112_28_gram937.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram935_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram937_run (by decide +kernel)

def box12112_28_gram935 : Tree 12 := .split 13 0xb263b372b263b372b263b372b263b372b263b372b263b372b263 2 3 (85637601760344) box12112_28_gram936 box12112_28_gram937
private theorem box12112_28_gram935_checked : box12112_28_gram935.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram934_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram935_run box12112_28_gram935_left_eq box12112_28_gram935_right_eq box12112_28_gram936_checked box12112_28_gram937_checked

private def box12112_28_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram934_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b3724210b263b3724031b263b3724391b263936291626132))).map Grid.toRows)
private def box12112_28_gram938_run0 : Option (Grid 12) := box12112_28_gram938_run0Rows.map Grid.ofRows
private theorem box12112_28_gram938_run0_eq : (box12112_28_gram934_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b3724210b263b3724031b263b3724391b263936291626132)) = box12112_28_gram938_run0 := by decide +kernel

private theorem box12112_28_gram938_run : box12112_28_gram934_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b3724210b263b3724031b263b3724391b263936291626132) = box12112_28_gram938_run0 :=
  box12112_28_gram938_run0_eq

private def box12112_28_gram938_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram938_run0 0 0 2 3 (85637601760344) false).map Grid.toRows)
private def box12112_28_gram938_left : Option (Grid 12) := box12112_28_gram938_leftRows.map Grid.ofRows
private theorem box12112_28_gram938_left_eq : splitChild? row12112Orientation.signs box12112_28_gram938_run0 0 0 2 3 (85637601760344) false = box12112_28_gram938_left := by decide +kernel

private def box12112_28_gram938_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram938_run0 0 0 2 3 (85637601760344) true).map Grid.toRows)
private def box12112_28_gram938_right : Option (Grid 12) := box12112_28_gram938_rightRows.map Grid.ofRows
private theorem box12112_28_gram938_right_eq : splitChild? row12112Orientation.signs box12112_28_gram938_run0 0 0 2 3 (85637601760344) true = box12112_28_gram938_right := by decide +kernel

private def box12112_28_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram938_left.bind (run row12112Orientation.signs 26 0xb172b14242b14251b241b421423054ba4296b563b1726532b432713251326430421072837183b263b37281326032403143212130))).map Grid.toRows)
private def box12112_28_gram939_run0 : Option (Grid 12) := box12112_28_gram939_run0Rows.map Grid.ofRows
private theorem box12112_28_gram939_run0_eq : (box12112_28_gram938_left.bind (run row12112Orientation.signs 26 0xb172b14242b14251b241b421423054ba4296b563b1726532b432713251326430421072837183b263b37281326032403143212130)) = box12112_28_gram939_run0 := by decide +kernel

private theorem box12112_28_gram939_run : box12112_28_gram938_left.bind (run row12112Orientation.signs 26 0xb172b14242b14251b241b421423054ba4296b563b1726532b432713251326430421072837183b263b37281326032403143212130) = box12112_28_gram939_run0 :=
  box12112_28_gram939_run0_eq

def box12112_28_gram939 : Tree 12 := .close 26 0xb172b14242b14251b241b421423054ba4296b563b1726532b432713251326430421072837183b263b37281326032403143212130
private theorem box12112_28_gram939_checked : box12112_28_gram939.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram938_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram939_run (by decide +kernel)

private def box12112_28_gram940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram938_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_28_gram940_run0 : Option (Grid 12) := box12112_28_gram940_run0Rows.map Grid.ofRows
private theorem box12112_28_gram940_run0_eq : (box12112_28_gram938_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_28_gram940_run0 := by decide +kernel

private theorem box12112_28_gram940_run : box12112_28_gram938_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_28_gram940_run0 :=
  box12112_28_gram940_run0_eq

def box12112_28_gram940 : Tree 12 := .close 1 0x8032
private theorem box12112_28_gram940_checked : box12112_28_gram940.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram938_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram940_run (by decide +kernel)

def box12112_28_gram938 : Tree 12 := .split 17 0xb263b372b263b372b263b3724210b263b3724031b263b3724391b263936291626132 2 3 (85637601760344) box12112_28_gram939 box12112_28_gram940
private theorem box12112_28_gram938_checked : box12112_28_gram938.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram934_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram938_run box12112_28_gram938_left_eq box12112_28_gram938_right_eq box12112_28_gram939_checked box12112_28_gram940_checked

def box12112_28_gram934 : Tree 12 := .split 2 0x92717285 3 6 (79764736570182) box12112_28_gram935 box12112_28_gram938
private theorem box12112_28_gram934_checked : box12112_28_gram934.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram932_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram934_run box12112_28_gram934_left_eq box12112_28_gram934_right_eq box12112_28_gram935_checked box12112_28_gram938_checked

def box12112_28_gram932 : Tree 12 := .split 8 0x752151327283b1625162653261322130 2 8 (-132803403636553) box12112_28_gram933 box12112_28_gram934
private theorem box12112_28_gram932_checked : box12112_28_gram932.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram931_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram932_run box12112_28_gram932_left_eq box12112_28_gram932_right_eq box12112_28_gram933_checked box12112_28_gram934_checked

private def box12112_28_gram941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram931_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_28_gram941_run0 : Option (Grid 12) := box12112_28_gram941_run0Rows.map Grid.ofRows
private theorem box12112_28_gram941_run0_eq : (box12112_28_gram931_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_28_gram941_run0 := by decide +kernel

private theorem box12112_28_gram941_run : box12112_28_gram931_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_28_gram941_run0 :=
  box12112_28_gram941_run0_eq

def box12112_28_gram941 : Tree 12 := .close 1 0x8032
private theorem box12112_28_gram941_checked : box12112_28_gram941.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram931_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram941_run (by decide +kernel)

def box12112_28_gram931 : Tree 12 := .split 0 0x0 2 3 (93535722564008) box12112_28_gram932 box12112_28_gram941
private theorem box12112_28_gram931_checked : box12112_28_gram931.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram930_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram931_run box12112_28_gram931_left_eq box12112_28_gram931_right_eq box12112_28_gram932_checked box12112_28_gram941_checked

private def box12112_28_gram942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram930_right.bind (run row12112Orientation.signs 2 0xb120b063))).map Grid.toRows)
private def box12112_28_gram942_run0 : Option (Grid 12) := box12112_28_gram942_run0Rows.map Grid.ofRows
private theorem box12112_28_gram942_run0_eq : (box12112_28_gram930_right.bind (run row12112Orientation.signs 2 0xb120b063)) = box12112_28_gram942_run0 := by decide +kernel

private theorem box12112_28_gram942_run : box12112_28_gram930_right.bind (run row12112Orientation.signs 2 0xb120b063) = box12112_28_gram942_run0 :=
  box12112_28_gram942_run0_eq

private def box12112_28_gram942_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram942_run0 0 0 2 3 (93535722564008) false).map Grid.toRows)
private def box12112_28_gram942_left : Option (Grid 12) := box12112_28_gram942_leftRows.map Grid.ofRows
private theorem box12112_28_gram942_left_eq : splitChild? row12112Orientation.signs box12112_28_gram942_run0 0 0 2 3 (93535722564008) false = box12112_28_gram942_left := by decide +kernel

private def box12112_28_gram942_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram942_run0 0 0 2 3 (93535722564008) true).map Grid.toRows)
private def box12112_28_gram942_right : Option (Grid 12) := box12112_28_gram942_rightRows.map Grid.ofRows
private theorem box12112_28_gram942_right_eq : splitChild? row12112Orientation.signs box12112_28_gram942_run0 0 0 2 3 (93535722564008) true = box12112_28_gram942_right := by decide +kernel

private def box12112_28_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram942_left.bind (run row12112Orientation.signs 9 0x752151327283916251626532613292712130))).map Grid.toRows)
private def box12112_28_gram943_run0 : Option (Grid 12) := box12112_28_gram943_run0Rows.map Grid.ofRows
private theorem box12112_28_gram943_run0_eq : (box12112_28_gram942_left.bind (run row12112Orientation.signs 9 0x752151327283916251626532613292712130)) = box12112_28_gram943_run0 := by decide +kernel

private theorem box12112_28_gram943_run : box12112_28_gram942_left.bind (run row12112Orientation.signs 9 0x752151327283916251626532613292712130) = box12112_28_gram943_run0 :=
  box12112_28_gram943_run0_eq

private def box12112_28_gram943_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram943_run0 0 0 2 8 (-132803403636553) false).map Grid.toRows)
private def box12112_28_gram943_left : Option (Grid 12) := box12112_28_gram943_leftRows.map Grid.ofRows
private theorem box12112_28_gram943_left_eq : splitChild? row12112Orientation.signs box12112_28_gram943_run0 0 0 2 8 (-132803403636553) false = box12112_28_gram943_left := by decide +kernel

private def box12112_28_gram943_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram943_run0 0 0 2 8 (-132803403636553) true).map Grid.toRows)
private def box12112_28_gram943_right : Option (Grid 12) := box12112_28_gram943_rightRows.map Grid.ofRows
private theorem box12112_28_gram943_right_eq : splitChild? row12112Orientation.signs box12112_28_gram943_run0 0 0 2 8 (-132803403636553) true = box12112_28_gram943_right := by decide +kernel

private def box12112_28_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram943_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_28_gram944_run0 : Option (Grid 12) := box12112_28_gram944_run0Rows.map Grid.ofRows
private theorem box12112_28_gram944_run0_eq : (box12112_28_gram943_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_28_gram944_run0 := by decide +kernel

private theorem box12112_28_gram944_run : box12112_28_gram943_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_28_gram944_run0 :=
  box12112_28_gram944_run0_eq

def box12112_28_gram944 : Tree 12 := .close 1 0x8032
private theorem box12112_28_gram944_checked : box12112_28_gram944.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram943_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram944_run (by decide +kernel)

private def box12112_28_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram943_right.bind (run row12112Orientation.signs 15 0xb263b3724210b263b3724031b263b37243919362927172857183b2638132))).map Grid.toRows)
private def box12112_28_gram945_run0 : Option (Grid 12) := box12112_28_gram945_run0Rows.map Grid.ofRows
private theorem box12112_28_gram945_run0_eq : (box12112_28_gram943_right.bind (run row12112Orientation.signs 15 0xb263b3724210b263b3724031b263b37243919362927172857183b2638132)) = box12112_28_gram945_run0 := by decide +kernel

private theorem box12112_28_gram945_run : box12112_28_gram943_right.bind (run row12112Orientation.signs 15 0xb263b3724210b263b3724031b263b37243919362927172857183b2638132) = box12112_28_gram945_run0 :=
  box12112_28_gram945_run0_eq

private def box12112_28_gram945_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram945_run0 0 0 3 6 (103288366973610) false).map Grid.toRows)
private def box12112_28_gram945_left : Option (Grid 12) := box12112_28_gram945_leftRows.map Grid.ofRows
private theorem box12112_28_gram945_left_eq : splitChild? row12112Orientation.signs box12112_28_gram945_run0 0 0 3 6 (103288366973610) false = box12112_28_gram945_left := by decide +kernel

private def box12112_28_gram945_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram945_run0 0 0 3 6 (103288366973610) true).map Grid.toRows)
private def box12112_28_gram945_right : Option (Grid 12) := box12112_28_gram945_rightRows.map Grid.ofRows
private theorem box12112_28_gram945_right_eq : splitChild? row12112Orientation.signs box12112_28_gram945_run0 0 0 3 6 (103288366973610) true = box12112_28_gram945_right := by decide +kernel

private def box12112_28_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram945_left.bind (run row12112Orientation.signs 32 0x21b3b372b342b1424271b24143214230429674b2b172b2414031b42143216430423042967483b17240314321643042304296b263b372b362b43240314321643042304210b263b372b36240314321b263b372b3624391b263b372b3629362916261326032))).map Grid.toRows)
private def box12112_28_gram946_run0 : Option (Grid 12) := box12112_28_gram946_run0Rows.map Grid.ofRows
private theorem box12112_28_gram946_run0_eq : (box12112_28_gram945_left.bind (run row12112Orientation.signs 32 0x21b3b372b342b1424271b24143214230429674b2b172b2414031b42143216430423042967483b17240314321643042304296b263b372b362b43240314321643042304210b263b372b36240314321b263b372b3624391b263b372b3629362916261326032)) = box12112_28_gram946_run0 := by decide +kernel

private def box12112_28_gram946_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram946_run0.bind (run row12112Orientation.signs 18 0x21b3b372b342b1424271b24143214230429674b2b172b2414031b4214321643042304296))).map Grid.toRows)
private def box12112_28_gram946_run32 : Option (Grid 12) := box12112_28_gram946_run32Rows.map Grid.ofRows
private theorem box12112_28_gram946_run32_eq : (box12112_28_gram946_run0.bind (run row12112Orientation.signs 18 0x21b3b372b342b1424271b24143214230429674b2b172b2414031b4214321643042304296)) = box12112_28_gram946_run32 := by decide +kernel

private theorem box12112_28_gram946_run : box12112_28_gram945_left.bind (run row12112Orientation.signs 50 0x21b3b372b342b1424271b24143214230429674b2b172b2414031b42143216430423042967483b17240314321643042304296b263b372b362b43240314321643042304210b263b372b36240314321b263b372b3624391b263b372b3629362916261326032) = box12112_28_gram946_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0x21b3b372b342b1424271b24143214230429674b2b172b2414031b42143216430423042967483b17240314321643042304296b263b372b362b43240314321643042304210b263b372b36240314321b263b372b3624391b263b372b3629362916261326032 box12112_28_gram946_run0_eq (box12112_28_gram946_run32_eq)

def box12112_28_gram946 : Tree 12 := .close 50 0x21b3b372b342b1424271b24143214230429674b2b172b2414031b42143216430423042967483b17240314321643042304296b263b372b362b43240314321643042304210b263b372b36240314321b263b372b3624391b263b372b3629362916261326032
private theorem box12112_28_gram946_checked : box12112_28_gram946.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram945_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram946_run (by decide +kernel)

private def box12112_28_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram945_right.bind (run row12112Orientation.signs 32 0xb1a4a1545183817371b2b172b142a142a2b142b1b241b421423054ba4296b194b982b1726451b42154ba4296b873b263b582b372b172b362b432b13264514321423054bab873b263b582b372b362b4324031432142304210b873b263b372b36240314321b263b372b36243919271b986a1948673b263b372b36293629162763265326132))).map Grid.toRows)
private def box12112_28_gram947_run0 : Option (Grid 12) := box12112_28_gram947_run0Rows.map Grid.ofRows
private theorem box12112_28_gram947_run0_eq : (box12112_28_gram945_right.bind (run row12112Orientation.signs 32 0xb1a4a1545183817371b2b172b142a142a2b142b1b241b421423054ba4296b194b982b1726451b42154ba4296b873b263b582b372b172b362b432b13264514321423054bab873b263b582b372b362b4324031432142304210b873b263b372b36240314321b263b372b36243919271b986a1948673b263b372b36293629162763265326132)) = box12112_28_gram947_run0 := by decide +kernel

private def box12112_28_gram947_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram947_run0.bind (run row12112Orientation.signs 32 0xb1a4a1545183817371b2b172b142a142a2b142b1b241b421423054ba4296b194b982b1726451b42154ba4296b873b263b582b372b172b362b432b13264514321423054ba))).map Grid.toRows)
private def box12112_28_gram947_run32 : Option (Grid 12) := box12112_28_gram947_run32Rows.map Grid.ofRows
private theorem box12112_28_gram947_run32_eq : (box12112_28_gram947_run0.bind (run row12112Orientation.signs 32 0xb1a4a1545183817371b2b172b142a142a2b142b1b241b421423054ba4296b194b982b1726451b42154ba4296b873b263b582b372b172b362b432b13264514321423054ba)) = box12112_28_gram947_run32 := by decide +kernel

private def box12112_28_gram947_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram947_run32.bind (run row12112Orientation.signs 2 0xb1a4a154))).map Grid.toRows)
private def box12112_28_gram947_run64 : Option (Grid 12) := box12112_28_gram947_run64Rows.map Grid.ofRows
private theorem box12112_28_gram947_run64_eq : (box12112_28_gram947_run32.bind (run row12112Orientation.signs 2 0xb1a4a154)) = box12112_28_gram947_run64 := by decide +kernel

private theorem box12112_28_gram947_run : box12112_28_gram945_right.bind (run row12112Orientation.signs 66 0xb1a4a1545183817371b2b172b142a142a2b142b1b241b421423054ba4296b194b982b1726451b42154ba4296b873b263b582b372b172b362b432b13264514321423054bab873b263b582b372b362b4324031432142304210b873b263b372b36240314321b263b372b36243919271b986a1948673b263b372b36293629162763265326132) = box12112_28_gram947_run64 :=
  run_from_eq row12112Orientation.signs 32 34 0xb1a4a1545183817371b2b172b142a142a2b142b1b241b421423054ba4296b194b982b1726451b42154ba4296b873b263b582b372b172b362b432b13264514321423054bab873b263b582b372b362b4324031432142304210b873b263b372b36240314321b263b372b36243919271b986a1948673b263b372b36293629162763265326132 box12112_28_gram947_run0_eq (run_from_eq row12112Orientation.signs 32 2 0xb1a4a1545183817371b2b172b142a142a2b142b1b241b421423054ba4296b194b982b1726451b42154ba4296b873b263b582b372b172b362b432b13264514321423054ba box12112_28_gram947_run32_eq (box12112_28_gram947_run64_eq))

def box12112_28_gram947 : Tree 12 := .close 66 0xb1a4a1545183817371b2b172b142a142a2b142b1b241b421423054ba4296b194b982b1726451b42154ba4296b873b263b582b372b172b362b432b13264514321423054bab873b263b582b372b362b4324031432142304210b873b263b372b36240314321b263b372b36243919271b986a1948673b263b372b36293629162763265326132
private theorem box12112_28_gram947_checked : box12112_28_gram947.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram945_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram947_run (by decide +kernel)

def box12112_28_gram945 : Tree 12 := .split 15 0xb263b3724210b263b3724031b263b37243919362927172857183b2638132 3 6 (103288366973610) box12112_28_gram946 box12112_28_gram947
private theorem box12112_28_gram945_checked : box12112_28_gram945.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram943_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram945_run box12112_28_gram945_left_eq box12112_28_gram945_right_eq box12112_28_gram946_checked box12112_28_gram947_checked

def box12112_28_gram943 : Tree 12 := .split 9 0x752151327283916251626532613292712130 2 8 (-132803403636553) box12112_28_gram944 box12112_28_gram945
private theorem box12112_28_gram943_checked : box12112_28_gram943.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram942_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram943_run box12112_28_gram943_left_eq box12112_28_gram943_right_eq box12112_28_gram944_checked box12112_28_gram945_checked

private def box12112_28_gram948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram942_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_28_gram948_run0 : Option (Grid 12) := box12112_28_gram948_run0Rows.map Grid.ofRows
private theorem box12112_28_gram948_run0_eq : (box12112_28_gram942_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_28_gram948_run0 := by decide +kernel

private theorem box12112_28_gram948_run : box12112_28_gram942_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_28_gram948_run0 :=
  box12112_28_gram948_run0_eq

def box12112_28_gram948 : Tree 12 := .close 1 0x8032
private theorem box12112_28_gram948_checked : box12112_28_gram948.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram942_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram948_run (by decide +kernel)

def box12112_28_gram942 : Tree 12 := .split 2 0xb120b063 2 3 (93535722564008) box12112_28_gram943 box12112_28_gram948
private theorem box12112_28_gram942_checked : box12112_28_gram942.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram930_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram942_run box12112_28_gram942_left_eq box12112_28_gram942_right_eq box12112_28_gram943_checked box12112_28_gram948_checked

def box12112_28_gram930 : Tree 12 := .split 0 0x0 3 6 (91526551771896) box12112_28_gram931 box12112_28_gram942
private theorem box12112_28_gram930_checked : box12112_28_gram930.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram914_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram930_run box12112_28_gram930_left_eq box12112_28_gram930_right_eq box12112_28_gram931_checked box12112_28_gram942_checked

def box12112_28_gram914 : Tree 12 := .split 12 0x321082316130213032107283425365828132603282312130 3 6 (68002921368468) box12112_28_gram915 box12112_28_gram930
theorem box12112_28_gram914_checked : box12112_28_gram914.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram656_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram914_run box12112_28_gram914_left_eq box12112_28_gram914_right_eq box12112_28_gram915_checked box12112_28_gram930_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
