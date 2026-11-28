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
private def box27686_28_gram2647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2635_right.bind (run row27686Orientation.signs 5 0x637243a754a1a471a371))).map Grid.toRows)
private def box27686_28_gram2647_run0 : Option (Grid 12) := box27686_28_gram2647_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2647_run0_eq : (box27686_28_gram2635_right.bind (run row27686Orientation.signs 5 0x637243a754a1a471a371)) = box27686_28_gram2647_run0 := by decide +kernel

private theorem box27686_28_gram2647_run : box27686_28_gram2635_right.bind (run row27686Orientation.signs 5 0x637243a754a1a471a371) = box27686_28_gram2647_run0 :=
  box27686_28_gram2647_run0_eq

private def box27686_28_gram2647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2647_run0 0 0 1 7 (-39887057426491) false).map Grid.toRows)
private def box27686_28_gram2647_left : Option (Grid 12) := box27686_28_gram2647_leftRows.map Grid.ofRows
private theorem box27686_28_gram2647_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2647_run0 0 0 1 7 (-39887057426491) false = box27686_28_gram2647_left := by decide +kernel

private def box27686_28_gram2647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2647_run0 0 0 1 7 (-39887057426491) true).map Grid.toRows)
private def box27686_28_gram2647_right : Option (Grid 12) := box27686_28_gram2647_rightRows.map Grid.ofRows
private theorem box27686_28_gram2647_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2647_run0 0 0 1 7 (-39887057426491) true = box27686_28_gram2647_right := by decide +kernel

private def box27686_28_gram2648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2647_left.bind (run row27686Orientation.signs 14 0x32a0a27352736372547153713270a07376535043a07275a1a3717031))).map Grid.toRows)
private def box27686_28_gram2648_run0 : Option (Grid 12) := box27686_28_gram2648_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2648_run0_eq : (box27686_28_gram2647_left.bind (run row27686Orientation.signs 14 0x32a0a27352736372547153713270a07376535043a07275a1a3717031)) = box27686_28_gram2648_run0 := by decide +kernel

private theorem box27686_28_gram2648_run : box27686_28_gram2647_left.bind (run row27686Orientation.signs 14 0x32a0a27352736372547153713270a07376535043a07275a1a3717031) = box27686_28_gram2648_run0 :=
  box27686_28_gram2648_run0_eq

private def box27686_28_gram2648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2648_run0 0 0 3 7 (73883828969325) false).map Grid.toRows)
private def box27686_28_gram2648_left : Option (Grid 12) := box27686_28_gram2648_leftRows.map Grid.ofRows
private theorem box27686_28_gram2648_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2648_run0 0 0 3 7 (73883828969325) false = box27686_28_gram2648_left := by decide +kernel

private def box27686_28_gram2648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2648_run0 0 0 3 7 (73883828969325) true).map Grid.toRows)
private def box27686_28_gram2648_right : Option (Grid 12) := box27686_28_gram2648_rightRows.map Grid.ofRows
private theorem box27686_28_gram2648_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2648_run0 0 0 3 7 (73883828969325) true = box27686_28_gram2648_right := by decide +kernel

private def box27686_28_gram2649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2648_left.bind (run row27686Orientation.signs 32 0x7621617582732173762132a06175a2732173817387a1762132a06175a2738173217387a1762132a061a5a2732173a0739753a653765363527051954197315031403132a087a39143a072a371537143717031))).map Grid.toRows)
private def box27686_28_gram2649_run0 : Option (Grid 12) := box27686_28_gram2649_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2649_run0_eq : (box27686_28_gram2648_left.bind (run row27686Orientation.signs 32 0x7621617582732173762132a06175a2732173817387a1762132a06175a2738173217387a1762132a061a5a2732173a0739753a653765363527051954197315031403132a087a39143a072a371537143717031)) = box27686_28_gram2649_run0 := by decide +kernel

private def box27686_28_gram2649_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2649_run0.bind (run row27686Orientation.signs 9 0x7621617582732173762132a06175a2732173))).map Grid.toRows)
private def box27686_28_gram2649_run32 : Option (Grid 12) := box27686_28_gram2649_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2649_run32_eq : (box27686_28_gram2649_run0.bind (run row27686Orientation.signs 9 0x7621617582732173762132a06175a2732173)) = box27686_28_gram2649_run32 := by decide +kernel

private theorem box27686_28_gram2649_run : box27686_28_gram2648_left.bind (run row27686Orientation.signs 41 0x7621617582732173762132a06175a2732173817387a1762132a06175a2738173217387a1762132a061a5a2732173a0739753a653765363527051954197315031403132a087a39143a072a371537143717031) = box27686_28_gram2649_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x7621617582732173762132a06175a2732173817387a1762132a06175a2738173217387a1762132a061a5a2732173a0739753a653765363527051954197315031403132a087a39143a072a371537143717031 box27686_28_gram2649_run0_eq (box27686_28_gram2649_run32_eq)

private def box27686_28_gram2649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2649_run32 0 0 1 10 (135870877542342) false).map Grid.toRows)
private def box27686_28_gram2649_left : Option (Grid 12) := box27686_28_gram2649_leftRows.map Grid.ofRows
private theorem box27686_28_gram2649_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2649_run32 0 0 1 10 (135870877542342) false = box27686_28_gram2649_left := by decide +kernel

private def box27686_28_gram2649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2649_run32 0 0 1 10 (135870877542342) true).map Grid.toRows)
private def box27686_28_gram2649_right : Option (Grid 12) := box27686_28_gram2649_rightRows.map Grid.ofRows
private theorem box27686_28_gram2649_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2649_run32 0 0 1 10 (135870877542342) true = box27686_28_gram2649_right := by decide +kernel

private def box27686_28_gram2650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2649_left.bind (run row27686Orientation.signs 32 0x21a72186617582a371a3a2738173a3828732768182618621762132a086b996b821a798b66175a273827381732173a07387a1967170518621762132a0984084a721a7617587a382a380a3a2738173a073807387a175a182a1a471a371))).map Grid.toRows)
private def box27686_28_gram2650_run0 : Option (Grid 12) := box27686_28_gram2650_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2650_run0_eq : (box27686_28_gram2649_left.bind (run row27686Orientation.signs 32 0x21a72186617582a371a3a2738173a3828732768182618621762132a086b996b821a798b66175a273827381732173a07387a1967170518621762132a0984084a721a7617587a382a380a3a2738173a073807387a175a182a1a471a371)) = box27686_28_gram2650_run0 := by decide +kernel

private def box27686_28_gram2650_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2650_run0.bind (run row27686Orientation.signs 14 0x21a72186617582a371a3a2738173a3828732768182618621762132a0))).map Grid.toRows)
private def box27686_28_gram2650_run32 : Option (Grid 12) := box27686_28_gram2650_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2650_run32_eq : (box27686_28_gram2650_run0.bind (run row27686Orientation.signs 14 0x21a72186617582a371a3a2738173a3828732768182618621762132a0)) = box27686_28_gram2650_run32 := by decide +kernel

private theorem box27686_28_gram2650_run : box27686_28_gram2649_left.bind (run row27686Orientation.signs 46 0x21a72186617582a371a3a2738173a3828732768182618621762132a086b996b821a798b66175a273827381732173a07387a1967170518621762132a0984084a721a7617587a382a380a3a2738173a073807387a175a182a1a471a371) = box27686_28_gram2650_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x21a72186617582a371a3a2738173a3828732768182618621762132a086b996b821a798b66175a273827381732173a07387a1967170518621762132a0984084a721a7617587a382a380a3a2738173a073807387a175a182a1a471a371 box27686_28_gram2650_run0_eq (box27686_28_gram2650_run32_eq)

def box27686_28_gram2650 : Tree 12 := .close 46 0x21a72186617582a371a3a2738173a3828732768182618621762132a086b996b821a798b66175a273827381732173a07387a1967170518621762132a0984084a721a7617587a382a380a3a2738173a073807387a175a182a1a471a371
private theorem box27686_28_gram2650_checked : box27686_28_gram2650.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2649_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2650_run (by decide +kernel)

private def box27686_28_gram2651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2649_right.bind (run row27686Orientation.signs 32 0x409884a798b687a390a380a3a07380a2a3828732967182618621762186b996b898b6617582a3a2738173217387a196718621762198a032a0a94021a7617582a3a273827381732173a0738073975387a182a1537170519541762132a032a721a787a3a27375a154a1a471a371a051))).map Grid.toRows)
private def box27686_28_gram2651_run0 : Option (Grid 12) := box27686_28_gram2651_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2651_run0_eq : (box27686_28_gram2649_right.bind (run row27686Orientation.signs 32 0x409884a798b687a390a380a3a07380a2a3828732967182618621762186b996b898b6617582a3a2738173217387a196718621762198a032a0a94021a7617582a3a273827381732173a0738073975387a182a1537170519541762132a032a721a787a3a27375a154a1a471a371a051)) = box27686_28_gram2651_run0 := by decide +kernel

private def box27686_28_gram2651_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2651_run0.bind (run row27686Orientation.signs 23 0x409884a798b687a390a380a3a07380a2a3828732967182618621762186b996b898b6617582a3a2738173217387a1))).map Grid.toRows)
private def box27686_28_gram2651_run32 : Option (Grid 12) := box27686_28_gram2651_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2651_run32_eq : (box27686_28_gram2651_run0.bind (run row27686Orientation.signs 23 0x409884a798b687a390a380a3a07380a2a3828732967182618621762186b996b898b6617582a3a2738173217387a1)) = box27686_28_gram2651_run32 := by decide +kernel

private theorem box27686_28_gram2651_run : box27686_28_gram2649_right.bind (run row27686Orientation.signs 55 0x409884a798b687a390a380a3a07380a2a3828732967182618621762186b996b898b6617582a3a2738173217387a196718621762198a032a0a94021a7617582a3a273827381732173a0738073975387a182a1537170519541762132a032a721a787a3a27375a154a1a471a371a051) = box27686_28_gram2651_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x409884a798b687a390a380a3a07380a2a3828732967182618621762186b996b898b6617582a3a2738173217387a196718621762198a032a0a94021a7617582a3a273827381732173a0738073975387a182a1537170519541762132a032a721a787a3a27375a154a1a471a371a051 box27686_28_gram2651_run0_eq (box27686_28_gram2651_run32_eq)

def box27686_28_gram2651 : Tree 12 := .close 55 0x409884a798b687a390a380a3a07380a2a3828732967182618621762186b996b898b6617582a3a2738173217387a196718621762198a032a0a94021a7617582a3a273827381732173a0738073975387a182a1537170519541762132a032a721a787a3a27375a154a1a471a371a051
private theorem box27686_28_gram2651_checked : box27686_28_gram2651.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2649_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2651_run (by decide +kernel)

def box27686_28_gram2649 : Tree 12 := .split 41 0x7621617582732173762132a06175a2732173817387a1762132a06175a2738173217387a1762132a061a5a2732173a0739753a653765363527051954197315031403132a087a39143a072a371537143717031 1 10 (135870877542342) box27686_28_gram2650 box27686_28_gram2651
private theorem box27686_28_gram2649_checked : box27686_28_gram2649.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2648_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2649_run box27686_28_gram2649_left_eq box27686_28_gram2649_right_eq box27686_28_gram2650_checked box27686_28_gram2651_checked

private def box27686_28_gram2652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2648_right.bind (run row27686Orientation.signs 32 0x7621617582732173762132a021a76175a2732173762132a021a7a2732173a0737051954197315031403132a032a761a587a3a273a073a65376539143a0726352a371537143717031))).map Grid.toRows)
private def box27686_28_gram2652_run0 : Option (Grid 12) := box27686_28_gram2652_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2652_run0_eq : (box27686_28_gram2648_right.bind (run row27686Orientation.signs 32 0x7621617582732173762132a021a76175a2732173762132a021a7a2732173a0737051954197315031403132a032a761a587a3a273a073a65376539143a0726352a371537143717031)) = box27686_28_gram2652_run0 := by decide +kernel

private def box27686_28_gram2652_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2652_run0.bind (run row27686Orientation.signs 4 0x7621617582732173))).map Grid.toRows)
private def box27686_28_gram2652_run32 : Option (Grid 12) := box27686_28_gram2652_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2652_run32_eq : (box27686_28_gram2652_run0.bind (run row27686Orientation.signs 4 0x7621617582732173)) = box27686_28_gram2652_run32 := by decide +kernel

private theorem box27686_28_gram2652_run : box27686_28_gram2648_right.bind (run row27686Orientation.signs 36 0x7621617582732173762132a021a76175a2732173762132a021a7a2732173a0737051954197315031403132a032a761a587a3a273a073a65376539143a0726352a371537143717031) = box27686_28_gram2652_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x7621617582732173762132a021a76175a2732173762132a021a7a2732173a0737051954197315031403132a032a761a587a3a273a073a65376539143a0726352a371537143717031 box27686_28_gram2652_run0_eq (box27686_28_gram2652_run32_eq)

private def box27686_28_gram2652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2652_run32 0 0 1 10 (135870877542342) false).map Grid.toRows)
private def box27686_28_gram2652_left : Option (Grid 12) := box27686_28_gram2652_leftRows.map Grid.ofRows
private theorem box27686_28_gram2652_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2652_run32 0 0 1 10 (135870877542342) false = box27686_28_gram2652_left := by decide +kernel

private def box27686_28_gram2652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2652_run32 0 0 1 10 (135870877542342) true).map Grid.toRows)
private def box27686_28_gram2652_right : Option (Grid 12) := box27686_28_gram2652_rightRows.map Grid.ofRows
private theorem box27686_28_gram2652_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2652_run32 0 0 1 10 (135870877542342) true = box27686_28_gram2652_right := by decide +kernel

private def box27686_28_gram2653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2652_left.bind (run row27686Orientation.signs 32 0x71a3a382826132a086b996b821a798b66175a273827381732173a07387a1967170518621762198a032a0a94021a7617587a382a380a3a2738173a0738073975387a175a182a150a1a471a371))).map Grid.toRows)
private def box27686_28_gram2653_run0 : Option (Grid 12) := box27686_28_gram2653_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2653_run0_eq : (box27686_28_gram2652_left.bind (run row27686Orientation.signs 32 0x71a3a382826132a086b996b821a798b66175a273827381732173a07387a1967170518621762198a032a0a94021a7617587a382a380a3a2738173a0738073975387a175a182a150a1a471a371)) = box27686_28_gram2653_run0 := by decide +kernel

private def box27686_28_gram2653_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2653_run0.bind (run row27686Orientation.signs 6 0x71a3a382826132a086b996b8))).map Grid.toRows)
private def box27686_28_gram2653_run32 : Option (Grid 12) := box27686_28_gram2653_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2653_run32_eq : (box27686_28_gram2653_run0.bind (run row27686Orientation.signs 6 0x71a3a382826132a086b996b8)) = box27686_28_gram2653_run32 := by decide +kernel

private theorem box27686_28_gram2653_run : box27686_28_gram2652_left.bind (run row27686Orientation.signs 38 0x71a3a382826132a086b996b821a798b66175a273827381732173a07387a1967170518621762198a032a0a94021a7617587a382a380a3a2738173a0738073975387a175a182a150a1a471a371) = box27686_28_gram2653_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x71a3a382826132a086b996b821a798b66175a273827381732173a07387a1967170518621762198a032a0a94021a7617587a382a380a3a2738173a0738073975387a175a182a150a1a471a371 box27686_28_gram2653_run0_eq (box27686_28_gram2653_run32_eq)

def box27686_28_gram2653 : Tree 12 := .close 38 0x71a3a382826132a086b996b821a798b66175a273827381732173a07387a1967170518621762198a032a0a94021a7617587a382a380a3a2738173a0738073975387a175a182a150a1a471a371
private theorem box27686_28_gram2653_checked : box27686_28_gram2653.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2652_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2653_run (by decide +kernel)

private def box27686_28_gram2654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2652_right.bind (run row27686Orientation.signs 32 0x218661a582a3a273a382a3728261a62132a0213086b996b821a798b6617582a3a2738173a37296718621762198a032a0a940213082a732a721a7617587a382a3a2738173a07380739753954387a175a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram2654_run0 : Option (Grid 12) := box27686_28_gram2654_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2654_run0_eq : (box27686_28_gram2652_right.bind (run row27686Orientation.signs 32 0x218661a582a3a273a382a3728261a62132a0213086b996b821a798b6617582a3a2738173a37296718621762198a032a0a940213082a732a721a7617587a382a3a2738173a07380739753954387a175a154a1a471a371)) = box27686_28_gram2654_run0 := by decide +kernel

private def box27686_28_gram2654_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2654_run0.bind (run row27686Orientation.signs 11 0x218661a582a3a273a382a3728261a62132a0213086b9))).map Grid.toRows)
private def box27686_28_gram2654_run32 : Option (Grid 12) := box27686_28_gram2654_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2654_run32_eq : (box27686_28_gram2654_run0.bind (run row27686Orientation.signs 11 0x218661a582a3a273a382a3728261a62132a0213086b9)) = box27686_28_gram2654_run32 := by decide +kernel

private theorem box27686_28_gram2654_run : box27686_28_gram2652_right.bind (run row27686Orientation.signs 43 0x218661a582a3a273a382a3728261a62132a0213086b996b821a798b6617582a3a2738173a37296718621762198a032a0a940213082a732a721a7617587a382a3a2738173a07380739753954387a175a154a1a471a371) = box27686_28_gram2654_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x218661a582a3a273a382a3728261a62132a0213086b996b821a798b6617582a3a2738173a37296718621762198a032a0a940213082a732a721a7617587a382a3a2738173a07380739753954387a175a154a1a471a371 box27686_28_gram2654_run0_eq (box27686_28_gram2654_run32_eq)

def box27686_28_gram2654 : Tree 12 := .close 43 0x218661a582a3a273a382a3728261a62132a0213086b996b821a798b6617582a3a2738173a37296718621762198a032a0a940213082a732a721a7617587a382a3a2738173a07380739753954387a175a154a1a471a371
private theorem box27686_28_gram2654_checked : box27686_28_gram2654.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2652_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2654_run (by decide +kernel)

def box27686_28_gram2652 : Tree 12 := .split 36 0x7621617582732173762132a021a76175a2732173762132a021a7a2732173a0737051954197315031403132a032a761a587a3a273a073a65376539143a0726352a371537143717031 1 10 (135870877542342) box27686_28_gram2653 box27686_28_gram2654
private theorem box27686_28_gram2652_checked : box27686_28_gram2652.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2648_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2652_run box27686_28_gram2652_left_eq box27686_28_gram2652_right_eq box27686_28_gram2653_checked box27686_28_gram2654_checked

def box27686_28_gram2648 : Tree 12 := .split 14 0x32a0a27352736372547153713270a07376535043a07275a1a3717031 3 7 (73883828969325) box27686_28_gram2649 box27686_28_gram2652
private theorem box27686_28_gram2648_checked : box27686_28_gram2648.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2647_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2648_run box27686_28_gram2648_left_eq box27686_28_gram2648_right_eq box27686_28_gram2649_checked box27686_28_gram2652_checked

private def box27686_28_gram2655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2647_right.bind (run row27686Orientation.signs 32 0x21a7a37232a06175a273a372762132a0a273a37232a0a273a372403132a043a7a273765363526152a051503152732173507363725371534132a0a273a073a07287a175a1a4715471a37143717031))).map Grid.toRows)
private def box27686_28_gram2655_run0 : Option (Grid 12) := box27686_28_gram2655_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2655_run0_eq : (box27686_28_gram2647_right.bind (run row27686Orientation.signs 32 0x21a7a37232a06175a273a372762132a0a273a37232a0a273a372403132a043a7a273765363526152a051503152732173507363725371534132a0a273a073a07287a175a1a4715471a37143717031)) = box27686_28_gram2655_run0 := by decide +kernel

private def box27686_28_gram2655_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2655_run0.bind (run row27686Orientation.signs 7 0x21a7a37232a06175a273a3727621))).map Grid.toRows)
private def box27686_28_gram2655_run32 : Option (Grid 12) := box27686_28_gram2655_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2655_run32_eq : (box27686_28_gram2655_run0.bind (run row27686Orientation.signs 7 0x21a7a37232a06175a273a3727621)) = box27686_28_gram2655_run32 := by decide +kernel

private theorem box27686_28_gram2655_run : box27686_28_gram2647_right.bind (run row27686Orientation.signs 39 0x21a7a37232a06175a273a372762132a0a273a37232a0a273a372403132a043a7a273765363526152a051503152732173507363725371534132a0a273a073a07287a175a1a4715471a37143717031) = box27686_28_gram2655_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x21a7a37232a06175a273a372762132a0a273a37232a0a273a372403132a043a7a273765363526152a051503152732173507363725371534132a0a273a073a07287a175a1a4715471a37143717031 box27686_28_gram2655_run0_eq (box27686_28_gram2655_run32_eq)

private def box27686_28_gram2655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2655_run32 0 0 3 7 (73883828969325) false).map Grid.toRows)
private def box27686_28_gram2655_left : Option (Grid 12) := box27686_28_gram2655_leftRows.map Grid.ofRows
private theorem box27686_28_gram2655_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2655_run32 0 0 3 7 (73883828969325) false = box27686_28_gram2655_left := by decide +kernel

private def box27686_28_gram2655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2655_run32 0 0 3 7 (73883828969325) true).map Grid.toRows)
private def box27686_28_gram2655_right : Option (Grid 12) := box27686_28_gram2655_rightRows.map Grid.ofRows
private theorem box27686_28_gram2655_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2655_run32 0 0 3 7 (73883828969325) true = box27686_28_gram2655_right := by decide +kernel

private def box27686_28_gram2656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2655_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637186217621984086b996b884a798b69675617587a382a3a2738173217380739753a37282a1954197318621762132a0984084a781a721a7617587a382a380a3a27382732173a07380739143a37232a043a732a787a3a273a073a072a371537170317621))).map Grid.toRows)
private def box27686_28_gram2656_run0 : Option (Grid 12) := box27686_28_gram2656_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2656_run0_eq : (box27686_28_gram2655_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637186217621984086b996b884a798b69675617587a382a3a2738173217380739753a37282a1954197318621762132a0984084a781a721a7617587a382a380a3a27382732173a07380739143a37232a043a732a787a3a273a073a072a371537170317621)) = box27686_28_gram2656_run0 := by decide +kernel

private def box27686_28_gram2656_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2656_run0.bind (run row27686Orientation.signs 23 0x63b996b8b39898b69675637186217621984086b996b884a798b69675617587a382a3a2738173217380739753a372))).map Grid.toRows)
private def box27686_28_gram2656_run32 : Option (Grid 12) := box27686_28_gram2656_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2656_run32_eq : (box27686_28_gram2656_run0.bind (run row27686Orientation.signs 23 0x63b996b8b39898b69675637186217621984086b996b884a798b69675617587a382a3a2738173217380739753a372)) = box27686_28_gram2656_run32 := by decide +kernel

private theorem box27686_28_gram2656_run : box27686_28_gram2655_left.bind (run row27686Orientation.signs 55 0x63b996b8b39898b69675637186217621984086b996b884a798b69675617587a382a3a2738173217380739753a37282a1954197318621762132a0984084a781a721a7617587a382a380a3a27382732173a07380739143a37232a043a732a787a3a273a073a072a371537170317621) = box27686_28_gram2656_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x63b996b8b39898b69675637186217621984086b996b884a798b69675617587a382a3a2738173217380739753a37282a1954197318621762132a0984084a781a721a7617587a382a380a3a27382732173a07380739143a37232a043a732a787a3a273a073a072a371537170317621 box27686_28_gram2656_run0_eq (box27686_28_gram2656_run32_eq)

def box27686_28_gram2656 : Tree 12 := .close 55 0x63b996b8b39898b69675637186217621984086b996b884a798b69675617587a382a3a2738173217380739753a37282a1954197318621762132a0984084a781a721a7617587a382a380a3a27382732173a07380739143a37232a043a732a787a3a273a073a072a371537170317621
private theorem box27686_28_gram2656_checked : box27686_28_gram2656.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2655_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2656_run (by decide +kernel)

private def box27686_28_gram2657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2655_right.bind (run row27686Orientation.signs 32 0x8162813282612130321086b996b821a798b696758675617587a385a382a38573a2738273817397539543a372954185415341762198a032a0a94097402130321084a743a732a721a7617587a380a3a2732173a07380739143a372a072a371437170317621))).map Grid.toRows)
private def box27686_28_gram2657_run0 : Option (Grid 12) := box27686_28_gram2657_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2657_run0_eq : (box27686_28_gram2655_right.bind (run row27686Orientation.signs 32 0x8162813282612130321086b996b821a798b696758675617587a385a382a38573a2738273817397539543a372954185415341762198a032a0a94097402130321084a743a732a721a7617587a380a3a2732173a07380739143a372a072a371437170317621)) = box27686_28_gram2657_run0 := by decide +kernel

private def box27686_28_gram2657_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2657_run0.bind (run row27686Orientation.signs 18 0x8162813282612130321086b996b821a798b696758675617587a385a382a38573a2738273))).map Grid.toRows)
private def box27686_28_gram2657_run32 : Option (Grid 12) := box27686_28_gram2657_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2657_run32_eq : (box27686_28_gram2657_run0.bind (run row27686Orientation.signs 18 0x8162813282612130321086b996b821a798b696758675617587a385a382a38573a2738273)) = box27686_28_gram2657_run32 := by decide +kernel

private theorem box27686_28_gram2657_run : box27686_28_gram2655_right.bind (run row27686Orientation.signs 50 0x8162813282612130321086b996b821a798b696758675617587a385a382a38573a2738273817397539543a372954185415341762198a032a0a94097402130321084a743a732a721a7617587a380a3a2732173a07380739143a372a072a371437170317621) = box27686_28_gram2657_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x8162813282612130321086b996b821a798b696758675617587a385a382a38573a2738273817397539543a372954185415341762198a032a0a94097402130321084a743a732a721a7617587a380a3a2732173a07380739143a372a072a371437170317621 box27686_28_gram2657_run0_eq (box27686_28_gram2657_run32_eq)

def box27686_28_gram2657 : Tree 12 := .close 50 0x8162813282612130321086b996b821a798b696758675617587a385a382a38573a2738273817397539543a372954185415341762198a032a0a94097402130321084a743a732a721a7617587a380a3a2732173a07380739143a372a072a371437170317621
private theorem box27686_28_gram2657_checked : box27686_28_gram2657.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2655_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2657_run (by decide +kernel)

def box27686_28_gram2655 : Tree 12 := .split 39 0x21a7a37232a06175a273a372762132a0a273a37232a0a273a372403132a043a7a273765363526152a051503152732173507363725371534132a0a273a073a07287a175a1a4715471a37143717031 3 7 (73883828969325) box27686_28_gram2656 box27686_28_gram2657
private theorem box27686_28_gram2655_checked : box27686_28_gram2655.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2647_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2655_run box27686_28_gram2655_left_eq box27686_28_gram2655_right_eq box27686_28_gram2656_checked box27686_28_gram2657_checked

def box27686_28_gram2647 : Tree 12 := .split 5 0x637243a754a1a471a371 1 7 (-39887057426491) box27686_28_gram2648 box27686_28_gram2655
theorem box27686_28_gram2647_checked : box27686_28_gram2647.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2635_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2647_run box27686_28_gram2647_left_eq box27686_28_gram2647_right_eq box27686_28_gram2648_checked box27686_28_gram2655_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
