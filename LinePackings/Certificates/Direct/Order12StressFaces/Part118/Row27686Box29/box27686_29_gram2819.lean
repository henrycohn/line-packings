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
private def box27686_29_gram2819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2807_right.bind (run row27686Orientation.signs 4 0x43a754a1a471a371))).map Grid.toRows)
private def box27686_29_gram2819_run0 : Option (Grid 12) := box27686_29_gram2819_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2819_run0_eq : (box27686_29_gram2807_right.bind (run row27686Orientation.signs 4 0x43a754a1a471a371)) = box27686_29_gram2819_run0 := by decide +kernel

private theorem box27686_29_gram2819_run : box27686_29_gram2807_right.bind (run row27686Orientation.signs 4 0x43a754a1a471a371) = box27686_29_gram2819_run0 :=
  box27686_29_gram2819_run0_eq

private def box27686_29_gram2819_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2819_run0 0 0 1 7 (-40357871039510) false).map Grid.toRows)
private def box27686_29_gram2819_left : Option (Grid 12) := box27686_29_gram2819_leftRows.map Grid.ofRows
private theorem box27686_29_gram2819_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2819_run0 0 0 1 7 (-40357871039510) false = box27686_29_gram2819_left := by decide +kernel

private def box27686_29_gram2819_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2819_run0 0 0 1 7 (-40357871039510) true).map Grid.toRows)
private def box27686_29_gram2819_right : Option (Grid 12) := box27686_29_gram2819_rightRows.map Grid.ofRows
private theorem box27686_29_gram2819_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2819_run0 0 0 1 7 (-40357871039510) true = box27686_29_gram2819_right := by decide +kernel

private def box27686_29_gram2820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2819_left.bind (run row27686Orientation.signs 5 0x50736372327075a17031))).map Grid.toRows)
private def box27686_29_gram2820_run0 : Option (Grid 12) := box27686_29_gram2820_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2820_run0_eq : (box27686_29_gram2819_left.bind (run row27686Orientation.signs 5 0x50736372327075a17031)) = box27686_29_gram2820_run0 := by decide +kernel

private theorem box27686_29_gram2820_run : box27686_29_gram2819_left.bind (run row27686Orientation.signs 5 0x50736372327075a17031) = box27686_29_gram2820_run0 :=
  box27686_29_gram2820_run0_eq

private def box27686_29_gram2820_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2820_run0 0 0 3 7 (74241901894555) false).map Grid.toRows)
private def box27686_29_gram2820_left : Option (Grid 12) := box27686_29_gram2820_leftRows.map Grid.ofRows
private theorem box27686_29_gram2820_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2820_run0 0 0 3 7 (74241901894555) false = box27686_29_gram2820_left := by decide +kernel

private def box27686_29_gram2820_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2820_run0 0 0 3 7 (74241901894555) true).map Grid.toRows)
private def box27686_29_gram2820_right : Option (Grid 12) := box27686_29_gram2820_rightRows.map Grid.ofRows
private theorem box27686_29_gram2820_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2820_run0 0 0 3 7 (74241901894555) true = box27686_29_gram2820_right := by decide +kernel

private def box27686_29_gram2821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2820_left.bind (run row27686Orientation.signs 28 0x7621617582732173762132a0a27332a061a5a2732173a073a65376536352705197315031403187a352739143a072a3715371437170313270))).map Grid.toRows)
private def box27686_29_gram2821_run0 : Option (Grid 12) := box27686_29_gram2821_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2821_run0_eq : (box27686_29_gram2820_left.bind (run row27686Orientation.signs 28 0x7621617582732173762132a0a27332a061a5a2732173a073a65376536352705197315031403187a352739143a072a3715371437170313270)) = box27686_29_gram2821_run0 := by decide +kernel

private theorem box27686_29_gram2821_run : box27686_29_gram2820_left.bind (run row27686Orientation.signs 28 0x7621617582732173762132a0a27332a061a5a2732173a073a65376536352705197315031403187a352739143a072a3715371437170313270) = box27686_29_gram2821_run0 :=
  box27686_29_gram2821_run0_eq

private def box27686_29_gram2821_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2821_run0 0 0 1 10 (136203488554297) false).map Grid.toRows)
private def box27686_29_gram2821_left : Option (Grid 12) := box27686_29_gram2821_leftRows.map Grid.ofRows
private theorem box27686_29_gram2821_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2821_run0 0 0 1 10 (136203488554297) false = box27686_29_gram2821_left := by decide +kernel

private def box27686_29_gram2821_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2821_run0 0 0 1 10 (136203488554297) true).map Grid.toRows)
private def box27686_29_gram2821_right : Option (Grid 12) := box27686_29_gram2821_rightRows.map Grid.ofRows
private theorem box27686_29_gram2821_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2821_run0 0 0 1 10 (136203488554297) true = box27686_29_gram2821_right := by decide +kernel

private def box27686_29_gram2822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2821_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967197318621762198a0a94086b996b821a798b66175a273827381732173a07380739753914382a1967153717051954140318621762132a0984084a743a721a7617587a382a380a3a2738173a073807387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_29_gram2822_run0 : Option (Grid 12) := box27686_29_gram2822_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2822_run0_eq : (box27686_29_gram2821_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967197318621762198a0a94086b996b821a798b66175a273827381732173a07380739753914382a1967153717051954140318621762132a0984084a743a721a7617587a382a380a3a2738173a073807387a175a154a182a1a471a371)) = box27686_29_gram2822_run0 := by decide +kernel

private def box27686_29_gram2822_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2822_run0.bind (run row27686Orientation.signs 17 0x86b996b898b6967197318621762198a0a94086b996b821a798b66175a27382738173))).map Grid.toRows)
private def box27686_29_gram2822_run32 : Option (Grid 12) := box27686_29_gram2822_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2822_run32_eq : (box27686_29_gram2822_run0.bind (run row27686Orientation.signs 17 0x86b996b898b6967197318621762198a0a94086b996b821a798b66175a27382738173)) = box27686_29_gram2822_run32 := by decide +kernel

private theorem box27686_29_gram2822_run : box27686_29_gram2821_left.bind (run row27686Orientation.signs 49 0x86b996b898b6967197318621762198a0a94086b996b821a798b66175a273827381732173a07380739753914382a1967153717051954140318621762132a0984084a743a721a7617587a382a380a3a2738173a073807387a175a154a182a1a471a371) = box27686_29_gram2822_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x86b996b898b6967197318621762198a0a94086b996b821a798b66175a273827381732173a07380739753914382a1967153717051954140318621762132a0984084a743a721a7617587a382a380a3a2738173a073807387a175a154a182a1a471a371 box27686_29_gram2822_run0_eq (box27686_29_gram2822_run32_eq)

def box27686_29_gram2822 : Tree 12 := .close 49 0x86b996b898b6967197318621762198a0a94086b996b821a798b66175a273827381732173a07380739753914382a1967153717051954140318621762132a0984084a743a721a7617587a382a380a3a2738173a073807387a175a154a182a1a471a371
private theorem box27686_29_gram2822_checked : box27686_29_gram2822.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2821_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2822_run (by decide +kernel)

private def box27686_29_gram2823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2821_right.bind (run row27686Orientation.signs 32 0x763263713261763132a063b996b8b39898b6617596718621762198a0a94086b996b898b6617582a3a2738173217387a182a19671a05150318621762198a032a0a94021a7617582a3a273827381732173a0738073975387a182a1537170519541762132a032a721a7617587a3a2738173a07387a175a154a1a471a371))).map Grid.toRows)
private def box27686_29_gram2823_run0 : Option (Grid 12) := box27686_29_gram2823_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2823_run0_eq : (box27686_29_gram2821_right.bind (run row27686Orientation.signs 32 0x763263713261763132a063b996b8b39898b6617596718621762198a0a94086b996b898b6617582a3a2738173217387a182a19671a05150318621762198a032a0a94021a7617582a3a273827381732173a0738073975387a182a1537170519541762132a032a721a7617587a3a2738173a07387a175a154a1a471a371)) = box27686_29_gram2823_run0 := by decide +kernel

private def box27686_29_gram2823_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2823_run0.bind (run row27686Orientation.signs 30 0x763263713261763132a063b996b8b39898b6617596718621762198a0a94086b996b898b6617582a3a2738173217387a182a19671a051503186217621))).map Grid.toRows)
private def box27686_29_gram2823_run32 : Option (Grid 12) := box27686_29_gram2823_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2823_run32_eq : (box27686_29_gram2823_run0.bind (run row27686Orientation.signs 30 0x763263713261763132a063b996b8b39898b6617596718621762198a0a94086b996b898b6617582a3a2738173217387a182a19671a051503186217621)) = box27686_29_gram2823_run32 := by decide +kernel

private theorem box27686_29_gram2823_run : box27686_29_gram2821_right.bind (run row27686Orientation.signs 62 0x763263713261763132a063b996b8b39898b6617596718621762198a0a94086b996b898b6617582a3a2738173217387a182a19671a05150318621762198a032a0a94021a7617582a3a273827381732173a0738073975387a182a1537170519541762132a032a721a7617587a3a2738173a07387a175a154a1a471a371) = box27686_29_gram2823_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x763263713261763132a063b996b8b39898b6617596718621762198a0a94086b996b898b6617582a3a2738173217387a182a19671a05150318621762198a032a0a94021a7617582a3a273827381732173a0738073975387a182a1537170519541762132a032a721a7617587a3a2738173a07387a175a154a1a471a371 box27686_29_gram2823_run0_eq (box27686_29_gram2823_run32_eq)

def box27686_29_gram2823 : Tree 12 := .close 62 0x763263713261763132a063b996b8b39898b6617596718621762198a0a94086b996b898b6617582a3a2738173217387a182a19671a05150318621762198a032a0a94021a7617582a3a273827381732173a0738073975387a182a1537170519541762132a032a721a7617587a3a2738173a07387a175a154a1a471a371
private theorem box27686_29_gram2823_checked : box27686_29_gram2823.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2821_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2823_run (by decide +kernel)

def box27686_29_gram2821 : Tree 12 := .split 28 0x7621617582732173762132a0a27332a061a5a2732173a073a65376536352705197315031403187a352739143a072a3715371437170313270 1 10 (136203488554297) box27686_29_gram2822 box27686_29_gram2823
private theorem box27686_29_gram2821_checked : box27686_29_gram2821.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2820_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2821_run box27686_29_gram2821_left_eq box27686_29_gram2821_right_eq box27686_29_gram2822_checked box27686_29_gram2823_checked

private def box27686_29_gram2824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2820_right.bind (run row27686Orientation.signs 31 0x7621617582732173762132a0974021a761a5a2732173a073a65376536352705195415031403132a032a787a3a2735273a0739143a072a371537143717031))).map Grid.toRows)
private def box27686_29_gram2824_run0 : Option (Grid 12) := box27686_29_gram2824_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2824_run0_eq : (box27686_29_gram2820_right.bind (run row27686Orientation.signs 31 0x7621617582732173762132a0974021a761a5a2732173a073a65376536352705195415031403132a032a787a3a2735273a0739143a072a371537143717031)) = box27686_29_gram2824_run0 := by decide +kernel

private theorem box27686_29_gram2824_run : box27686_29_gram2820_right.bind (run row27686Orientation.signs 31 0x7621617582732173762132a0974021a761a5a2732173a073a65376536352705195415031403132a032a787a3a2735273a0739143a072a371537143717031) = box27686_29_gram2824_run0 :=
  box27686_29_gram2824_run0_eq

private def box27686_29_gram2824_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2824_run0 0 0 1 10 (136203488554297) false).map Grid.toRows)
private def box27686_29_gram2824_left : Option (Grid 12) := box27686_29_gram2824_leftRows.map Grid.ofRows
private theorem box27686_29_gram2824_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2824_run0 0 0 1 10 (136203488554297) false = box27686_29_gram2824_left := by decide +kernel

private def box27686_29_gram2824_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2824_run0 0 0 1 10 (136203488554297) true).map Grid.toRows)
private def box27686_29_gram2824_right : Option (Grid 12) := box27686_29_gram2824_rightRows.map Grid.ofRows
private theorem box27686_29_gram2824_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2824_run0 0 0 1 10 (136203488554297) true = box27686_29_gram2824_right := by decide +kernel

private def box27686_29_gram2825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2824_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967163718621762198a086b996b898b66175827381732173807397539143967195418621762198a032a0a94043a721a7617587a382a380a3a2738173a0738073975387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_29_gram2825_run0 : Option (Grid 12) := box27686_29_gram2825_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2825_run0_eq : (box27686_29_gram2824_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967163718621762198a086b996b898b66175827381732173807397539143967195418621762198a032a0a94043a721a7617587a382a380a3a2738173a0738073975387a175a154a182a1a471a371)) = box27686_29_gram2825_run0 := by decide +kernel

private def box27686_29_gram2825_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2825_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b6967163718621762198a086b996b8))).map Grid.toRows)
private def box27686_29_gram2825_run32 : Option (Grid 12) := box27686_29_gram2825_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2825_run32_eq : (box27686_29_gram2825_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b6967163718621762198a086b996b8)) = box27686_29_gram2825_run32 := by decide +kernel

private theorem box27686_29_gram2825_run : box27686_29_gram2824_left.bind (run row27686Orientation.signs 43 0x63b996b8b39898b6967163718621762198a086b996b898b66175827381732173807397539143967195418621762198a032a0a94043a721a7617587a382a380a3a2738173a0738073975387a175a154a182a1a471a371) = box27686_29_gram2825_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x63b996b8b39898b6967163718621762198a086b996b898b66175827381732173807397539143967195418621762198a032a0a94043a721a7617587a382a380a3a2738173a0738073975387a175a154a182a1a471a371 box27686_29_gram2825_run0_eq (box27686_29_gram2825_run32_eq)

def box27686_29_gram2825 : Tree 12 := .close 43 0x63b996b8b39898b6967163718621762198a086b996b898b66175827381732173807397539143967195418621762198a032a0a94043a721a7617587a382a380a3a2738173a0738073975387a175a154a182a1a471a371
private theorem box27686_29_gram2825_checked : box27686_29_gram2825.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2824_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2825_run (by decide +kernel)

private def box27686_29_gram2826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2824_right.bind (run row27686Orientation.signs 32 0x82612130321086b996b821a798b661a582a3a2738173a37287a1a67196718621762198a032a0a940213021a7617587a382a3a2738173a07380739753a37287a182a1537170519541762132a0213032a721a7617587a3a2738173a07387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_29_gram2826_run0 : Option (Grid 12) := box27686_29_gram2826_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2826_run0_eq : (box27686_29_gram2824_right.bind (run row27686Orientation.signs 32 0x82612130321086b996b821a798b661a582a3a2738173a37287a1a67196718621762198a032a0a940213021a7617587a382a3a2738173a07380739753a37287a182a1537170519541762132a0213032a721a7617587a3a2738173a07387a175a154a150a1a471a371)) = box27686_29_gram2826_run0 := by decide +kernel

private def box27686_29_gram2826_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2826_run0.bind (run row27686Orientation.signs 20 0x82612130321086b996b821a798b661a582a3a2738173a37287a1a67196718621762198a032a0a940))).map Grid.toRows)
private def box27686_29_gram2826_run32 : Option (Grid 12) := box27686_29_gram2826_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2826_run32_eq : (box27686_29_gram2826_run0.bind (run row27686Orientation.signs 20 0x82612130321086b996b821a798b661a582a3a2738173a37287a1a67196718621762198a032a0a940)) = box27686_29_gram2826_run32 := by decide +kernel

private theorem box27686_29_gram2826_run : box27686_29_gram2824_right.bind (run row27686Orientation.signs 52 0x82612130321086b996b821a798b661a582a3a2738173a37287a1a67196718621762198a032a0a940213021a7617587a382a3a2738173a07380739753a37287a182a1537170519541762132a0213032a721a7617587a3a2738173a07387a175a154a150a1a471a371) = box27686_29_gram2826_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x82612130321086b996b821a798b661a582a3a2738173a37287a1a67196718621762198a032a0a940213021a7617587a382a3a2738173a07380739753a37287a182a1537170519541762132a0213032a721a7617587a3a2738173a07387a175a154a150a1a471a371 box27686_29_gram2826_run0_eq (box27686_29_gram2826_run32_eq)

def box27686_29_gram2826 : Tree 12 := .close 52 0x82612130321086b996b821a798b661a582a3a2738173a37287a1a67196718621762198a032a0a940213021a7617587a382a3a2738173a07380739753a37287a182a1537170519541762132a0213032a721a7617587a3a2738173a07387a175a154a150a1a471a371
private theorem box27686_29_gram2826_checked : box27686_29_gram2826.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2824_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2826_run (by decide +kernel)

def box27686_29_gram2824 : Tree 12 := .split 31 0x7621617582732173762132a0974021a761a5a2732173a073a65376536352705195415031403132a032a787a3a2735273a0739143a072a371537143717031 1 10 (136203488554297) box27686_29_gram2825 box27686_29_gram2826
private theorem box27686_29_gram2824_checked : box27686_29_gram2824.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2820_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2824_run box27686_29_gram2824_left_eq box27686_29_gram2824_right_eq box27686_29_gram2825_checked box27686_29_gram2826_checked

def box27686_29_gram2820 : Tree 12 := .split 5 0x50736372327075a17031 3 7 (74241901894555) box27686_29_gram2821 box27686_29_gram2824
private theorem box27686_29_gram2820_checked : box27686_29_gram2820.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2819_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2820_run box27686_29_gram2820_left_eq box27686_29_gram2820_right_eq box27686_29_gram2821_checked box27686_29_gram2824_checked

private def box27686_29_gram2827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2819_right.bind (run row27686Orientation.signs 32 0x6175a2732173a372762132a061a5a2732173a65376536352a051503132a0a2735273537153414031327043a7a07350736372a07287a175a1a4715471a371437176517031))).map Grid.toRows)
private def box27686_29_gram2827_run0 : Option (Grid 12) := box27686_29_gram2827_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2827_run0_eq : (box27686_29_gram2819_right.bind (run row27686Orientation.signs 32 0x6175a2732173a372762132a061a5a2732173a65376536352a051503132a0a2735273537153414031327043a7a07350736372a07287a175a1a4715471a371437176517031)) = box27686_29_gram2827_run0 := by decide +kernel

private def box27686_29_gram2827_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2827_run0.bind (run row27686Orientation.signs 2 0x6175a273))).map Grid.toRows)
private def box27686_29_gram2827_run32 : Option (Grid 12) := box27686_29_gram2827_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2827_run32_eq : (box27686_29_gram2827_run0.bind (run row27686Orientation.signs 2 0x6175a273)) = box27686_29_gram2827_run32 := by decide +kernel

private theorem box27686_29_gram2827_run : box27686_29_gram2819_right.bind (run row27686Orientation.signs 34 0x6175a2732173a372762132a061a5a2732173a65376536352a051503132a0a2735273537153414031327043a7a07350736372a07287a175a1a4715471a371437176517031) = box27686_29_gram2827_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x6175a2732173a372762132a061a5a2732173a65376536352a051503132a0a2735273537153414031327043a7a07350736372a07287a175a1a4715471a371437176517031 box27686_29_gram2827_run0_eq (box27686_29_gram2827_run32_eq)

private def box27686_29_gram2827_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2827_run32 0 0 3 7 (74241901894555) false).map Grid.toRows)
private def box27686_29_gram2827_left : Option (Grid 12) := box27686_29_gram2827_leftRows.map Grid.ofRows
private theorem box27686_29_gram2827_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2827_run32 0 0 3 7 (74241901894555) false = box27686_29_gram2827_left := by decide +kernel

private def box27686_29_gram2827_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2827_run32 0 0 3 7 (74241901894555) true).map Grid.toRows)
private def box27686_29_gram2827_right : Option (Grid 12) := box27686_29_gram2827_rightRows.map Grid.ofRows
private theorem box27686_29_gram2827_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2827_run32 0 0 3 7 (74241901894555) true = box27686_29_gram2827_right := by decide +kernel

private def box27686_29_gram2828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2827_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b69675617586217621984084a721a7617587a382a3a27382738173217380739753a37282a195419731762132a087a3a2732173a0739143a372403132a043a732a721a7a273a073a072a37153717031))).map Grid.toRows)
private def box27686_29_gram2828_run0 : Option (Grid 12) := box27686_29_gram2828_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2828_run0_eq : (box27686_29_gram2827_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b69675617586217621984084a721a7617587a382a3a27382738173217380739753a37282a195419731762132a087a3a2732173a0739143a372403132a043a732a721a7a273a073a072a37153717031)) = box27686_29_gram2828_run0 := by decide +kernel

private def box27686_29_gram2828_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2828_run0.bind (run row27686Orientation.signs 13 0x81628132826186b996b898b69675617586217621984084a721a7))).map Grid.toRows)
private def box27686_29_gram2828_run32 : Option (Grid 12) := box27686_29_gram2828_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2828_run32_eq : (box27686_29_gram2828_run0.bind (run row27686Orientation.signs 13 0x81628132826186b996b898b69675617586217621984084a721a7)) = box27686_29_gram2828_run32 := by decide +kernel

private theorem box27686_29_gram2828_run : box27686_29_gram2827_left.bind (run row27686Orientation.signs 45 0x81628132826186b996b898b69675617586217621984084a721a7617587a382a3a27382738173217380739753a37282a195419731762132a087a3a2732173a0739143a372403132a043a732a721a7a273a073a072a37153717031) = box27686_29_gram2828_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x81628132826186b996b898b69675617586217621984084a721a7617587a382a3a27382738173217380739753a37282a195419731762132a087a3a2732173a0739143a372403132a043a732a721a7a273a073a072a37153717031 box27686_29_gram2828_run0_eq (box27686_29_gram2828_run32_eq)

def box27686_29_gram2828 : Tree 12 := .close 45 0x81628132826186b996b898b69675617586217621984084a721a7617587a382a3a27382738173217380739753a37282a195419731762132a087a3a2732173a0739143a372403132a043a732a721a7a273a073a072a37153717031
private theorem box27686_29_gram2828_checked : box27686_29_gram2828.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2827_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2828_run (by decide +kernel)

private def box27686_29_gram2829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2827_right.bind (run row27686Orientation.signs 32 0x98b698a3a98398a2a372826192318621a321a9402130321086b996b821a798b696758675617587a385a382a38573a27382738173a073975395439143a37270329541854153414031762198a032a0a9409740213084a743a732a721a7617587a380a3a273a07380739143a372a072a37143717031762132a0))).map Grid.toRows)
private def box27686_29_gram2829_run0 : Option (Grid 12) := box27686_29_gram2829_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2829_run0_eq : (box27686_29_gram2827_right.bind (run row27686Orientation.signs 32 0x98b698a3a98398a2a372826192318621a321a9402130321086b996b821a798b696758675617587a385a382a38573a27382738173a073975395439143a37270329541854153414031762198a032a0a9409740213084a743a732a721a7617587a380a3a273a07380739143a372a072a37143717031762132a0)) = box27686_29_gram2829_run0 := by decide +kernel

private def box27686_29_gram2829_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2829_run0.bind (run row27686Orientation.signs 28 0x98b698a3a98398a2a372826192318621a321a9402130321086b996b821a798b696758675617587a385a382a38573a27382738173a0739753))).map Grid.toRows)
private def box27686_29_gram2829_run32 : Option (Grid 12) := box27686_29_gram2829_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2829_run32_eq : (box27686_29_gram2829_run0.bind (run row27686Orientation.signs 28 0x98b698a3a98398a2a372826192318621a321a9402130321086b996b821a798b696758675617587a385a382a38573a27382738173a0739753)) = box27686_29_gram2829_run32 := by decide +kernel

private theorem box27686_29_gram2829_run : box27686_29_gram2827_right.bind (run row27686Orientation.signs 60 0x98b698a3a98398a2a372826192318621a321a9402130321086b996b821a798b696758675617587a385a382a38573a27382738173a073975395439143a37270329541854153414031762198a032a0a9409740213084a743a732a721a7617587a380a3a273a07380739143a372a072a37143717031762132a0) = box27686_29_gram2829_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x98b698a3a98398a2a372826192318621a321a9402130321086b996b821a798b696758675617587a385a382a38573a27382738173a073975395439143a37270329541854153414031762198a032a0a9409740213084a743a732a721a7617587a380a3a273a07380739143a372a072a37143717031762132a0 box27686_29_gram2829_run0_eq (box27686_29_gram2829_run32_eq)

def box27686_29_gram2829 : Tree 12 := .close 60 0x98b698a3a98398a2a372826192318621a321a9402130321086b996b821a798b696758675617587a385a382a38573a27382738173a073975395439143a37270329541854153414031762198a032a0a9409740213084a743a732a721a7617587a380a3a273a07380739143a372a072a37143717031762132a0
private theorem box27686_29_gram2829_checked : box27686_29_gram2829.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2827_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2829_run (by decide +kernel)

def box27686_29_gram2827 : Tree 12 := .split 34 0x6175a2732173a372762132a061a5a2732173a65376536352a051503132a0a2735273537153414031327043a7a07350736372a07287a175a1a4715471a371437176517031 3 7 (74241901894555) box27686_29_gram2828 box27686_29_gram2829
private theorem box27686_29_gram2827_checked : box27686_29_gram2827.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2819_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2827_run box27686_29_gram2827_left_eq box27686_29_gram2827_right_eq box27686_29_gram2828_checked box27686_29_gram2829_checked

def box27686_29_gram2819 : Tree 12 := .split 4 0x43a754a1a471a371 1 7 (-40357871039510) box27686_29_gram2820 box27686_29_gram2827
theorem box27686_29_gram2819_checked : box27686_29_gram2819.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2807_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2819_run box27686_29_gram2819_left_eq box27686_29_gram2819_right_eq box27686_29_gram2820_checked box27686_29_gram2827_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
