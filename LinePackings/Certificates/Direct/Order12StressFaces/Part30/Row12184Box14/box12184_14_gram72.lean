module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box14.Bounds

/-! # Gram checks for row 12184 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12184_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram71_left.bind (run row12184Orientation.signs 19 0x53b7b3a5532032a0a25332a05320a25332a0a25332a05320a25332a0a253532032a0a250a075))).map Grid.toRows)
private def box12184_14_gram72_run0 : Option (Grid 12) := box12184_14_gram72_run0Rows.map Grid.ofRows
private theorem box12184_14_gram72_run0_eq : (box12184_14_gram71_left.bind (run row12184Orientation.signs 19 0x53b7b3a5532032a0a25332a05320a25332a0a25332a05320a25332a0a253532032a0a250a075)) = box12184_14_gram72_run0 := by decide +kernel

private theorem box12184_14_gram72_run : box12184_14_gram71_left.bind (run row12184Orientation.signs 19 0x53b7b3a5532032a0a25332a05320a25332a0a25332a05320a25332a0a253532032a0a250a075) = box12184_14_gram72_run0 :=
  box12184_14_gram72_run0_eq

private def box12184_14_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram72_run0 0 0 0 7 (187252933878527) false).map Grid.toRows)
private def box12184_14_gram72_left : Option (Grid 12) := box12184_14_gram72_leftRows.map Grid.ofRows
private theorem box12184_14_gram72_left_eq : splitChild? row12184Orientation.signs box12184_14_gram72_run0 0 0 0 7 (187252933878527) false = box12184_14_gram72_left := by decide +kernel

private def box12184_14_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram72_run0 0 0 0 7 (187252933878527) true).map Grid.toRows)
private def box12184_14_gram72_right : Option (Grid 12) := box12184_14_gram72_rightRows.map Grid.ofRows
private theorem box12184_14_gram72_right_eq : splitChild? row12184Orientation.signs box12184_14_gram72_run0 0 0 0 7 (187252933878527) true = box12184_14_gram72_right := by decide +kernel

private def box12184_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram72_left.bind (run row12184Orientation.signs 1 0x7130))).map Grid.toRows)
private def box12184_14_gram73_run0 : Option (Grid 12) := box12184_14_gram73_run0Rows.map Grid.ofRows
private theorem box12184_14_gram73_run0_eq : (box12184_14_gram72_left.bind (run row12184Orientation.signs 1 0x7130)) = box12184_14_gram73_run0 := by decide +kernel

private theorem box12184_14_gram73_run : box12184_14_gram72_left.bind (run row12184Orientation.signs 1 0x7130) = box12184_14_gram73_run0 :=
  box12184_14_gram73_run0_eq

private def box12184_14_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram73_run0 0 0 0 5 (130338333218345) false).map Grid.toRows)
private def box12184_14_gram73_left : Option (Grid 12) := box12184_14_gram73_leftRows.map Grid.ofRows
private theorem box12184_14_gram73_left_eq : splitChild? row12184Orientation.signs box12184_14_gram73_run0 0 0 0 5 (130338333218345) false = box12184_14_gram73_left := by decide +kernel

private def box12184_14_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram73_run0 0 0 0 5 (130338333218345) true).map Grid.toRows)
private def box12184_14_gram73_right : Option (Grid 12) := box12184_14_gram73_rightRows.map Grid.ofRows
private theorem box12184_14_gram73_right_eq : splitChild? row12184Orientation.signs box12184_14_gram73_run0 0 0 0 5 (130338333218345) true = box12184_14_gram73_right := by decide +kernel

private def box12184_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram73_left.bind (run row12184Orientation.signs 2 0x73505370))).map Grid.toRows)
private def box12184_14_gram74_run0 : Option (Grid 12) := box12184_14_gram74_run0Rows.map Grid.ofRows
private theorem box12184_14_gram74_run0_eq : (box12184_14_gram73_left.bind (run row12184Orientation.signs 2 0x73505370)) = box12184_14_gram74_run0 := by decide +kernel

private theorem box12184_14_gram74_run : box12184_14_gram73_left.bind (run row12184Orientation.signs 2 0x73505370) = box12184_14_gram74_run0 :=
  box12184_14_gram74_run0_eq

def box12184_14_gram74 : Tree 12 := .close 2 0x73505370
private theorem box12184_14_gram74_checked : box12184_14_gram74.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram73_left = true :=
  Tree.checkToFrom_close_eq box12184_14_gram74_run (by decide +kernel)

private def box12184_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram73_right.bind (run row12184Orientation.signs 32 0x86b9b6a754b6b986a6756375653286b086b9b6a7b986a67563756053653286b063756532512063756532a8b054a032a0213086b9637580a3a253653240b1a8b032a0b1706375b175b075b173b073a25340a1a6b032a0a1305130a3b7b0a5b375a0756075b0736052637053705170))).map Grid.toRows)
private def box12184_14_gram75_run0 : Option (Grid 12) := box12184_14_gram75_run0Rows.map Grid.ofRows
private theorem box12184_14_gram75_run0_eq : (box12184_14_gram73_right.bind (run row12184Orientation.signs 32 0x86b9b6a754b6b986a6756375653286b086b9b6a7b986a67563756053653286b063756532512063756532a8b054a032a0213086b9637580a3a253653240b1a8b032a0b1706375b175b075b173b073a25340a1a6b032a0a1305130a3b7b0a5b375a0756075b0736052637053705170)) = box12184_14_gram75_run0 := by decide +kernel

private def box12184_14_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram75_run0.bind (run row12184Orientation.signs 23 0x86b9b6a754b6b986a6756375653286b086b9b6a7b986a67563756053653286b063756532512063756532a8b054a0))).map Grid.toRows)
private def box12184_14_gram75_run32 : Option (Grid 12) := box12184_14_gram75_run32Rows.map Grid.ofRows
private theorem box12184_14_gram75_run32_eq : (box12184_14_gram75_run0.bind (run row12184Orientation.signs 23 0x86b9b6a754b6b986a6756375653286b086b9b6a7b986a67563756053653286b063756532512063756532a8b054a0)) = box12184_14_gram75_run32 := by decide +kernel

private theorem box12184_14_gram75_run : box12184_14_gram73_right.bind (run row12184Orientation.signs 55 0x86b9b6a754b6b986a6756375653286b086b9b6a7b986a67563756053653286b063756532512063756532a8b054a032a0213086b9637580a3a253653240b1a8b032a0b1706375b175b075b173b073a25340a1a6b032a0a1305130a3b7b0a5b375a0756075b0736052637053705170) = box12184_14_gram75_run32 :=
  run_from_eq row12184Orientation.signs 32 23 0x86b9b6a754b6b986a6756375653286b086b9b6a7b986a67563756053653286b063756532512063756532a8b054a032a0213086b9637580a3a253653240b1a8b032a0b1706375b175b075b173b073a25340a1a6b032a0a1305130a3b7b0a5b375a0756075b0736052637053705170 box12184_14_gram75_run0_eq (box12184_14_gram75_run32_eq)

private def box12184_14_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram75_run32 0 0 0 7 (176214689946537) false).map Grid.toRows)
private def box12184_14_gram75_left : Option (Grid 12) := box12184_14_gram75_leftRows.map Grid.ofRows
private theorem box12184_14_gram75_left_eq : splitChild? row12184Orientation.signs box12184_14_gram75_run32 0 0 0 7 (176214689946537) false = box12184_14_gram75_left := by decide +kernel

private def box12184_14_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram75_run32 0 0 0 7 (176214689946537) true).map Grid.toRows)
private def box12184_14_gram75_right : Option (Grid 12) := box12184_14_gram75_rightRows.map Grid.ofRows
private theorem box12184_14_gram75_right_eq : splitChild? row12184Orientation.signs box12184_14_gram75_run32 0 0 0 7 (176214689946537) true = box12184_14_gram75_right := by decide +kernel

private def box12184_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram75_left.bind (run row12184Orientation.signs 1 0x7350))).map Grid.toRows)
private def box12184_14_gram76_run0 : Option (Grid 12) := box12184_14_gram76_run0Rows.map Grid.ofRows
private theorem box12184_14_gram76_run0_eq : (box12184_14_gram75_left.bind (run row12184Orientation.signs 1 0x7350)) = box12184_14_gram76_run0 := by decide +kernel

private theorem box12184_14_gram76_run : box12184_14_gram75_left.bind (run row12184Orientation.signs 1 0x7350) = box12184_14_gram76_run0 :=
  box12184_14_gram76_run0_eq

def box12184_14_gram76 : Tree 12 := .close 1 0x7350
private theorem box12184_14_gram76_checked : box12184_14_gram76.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram75_left = true :=
  Tree.checkToFrom_close_eq box12184_14_gram76_run (by decide +kernel)

private def box12184_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram75_right.bind (run row12184Orientation.signs 32 0xb08660758694653264b0b4a084a032a06498b6a78496a675637580a3b073a253653264b140b1a8b086b061b0b4a084a032a086b9a3b7b6a7b986a675b3756375b1756175b075a07580a3b173a073a253605365324051537051707130))).map Grid.toRows)
private def box12184_14_gram77_run0 : Option (Grid 12) := box12184_14_gram77_run0Rows.map Grid.ofRows
private theorem box12184_14_gram77_run0_eq : (box12184_14_gram75_right.bind (run row12184Orientation.signs 32 0xb08660758694653264b0b4a084a032a06498b6a78496a675637580a3b073a253653264b140b1a8b086b061b0b4a084a032a086b9a3b7b6a7b986a675b3756375b1756175b075a07580a3b173a073a253605365324051537051707130)) = box12184_14_gram77_run0 := by decide +kernel

private def box12184_14_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram77_run0.bind (run row12184Orientation.signs 14 0xb08660758694653264b0b4a084a032a06498b6a78496a675637580a3))).map Grid.toRows)
private def box12184_14_gram77_run32 : Option (Grid 12) := box12184_14_gram77_run32Rows.map Grid.ofRows
private theorem box12184_14_gram77_run32_eq : (box12184_14_gram77_run0.bind (run row12184Orientation.signs 14 0xb08660758694653264b0b4a084a032a06498b6a78496a675637580a3)) = box12184_14_gram77_run32 := by decide +kernel

private theorem box12184_14_gram77_run : box12184_14_gram75_right.bind (run row12184Orientation.signs 46 0xb08660758694653264b0b4a084a032a06498b6a78496a675637580a3b073a253653264b140b1a8b086b061b0b4a084a032a086b9a3b7b6a7b986a675b3756375b1756175b075a07580a3b173a073a253605365324051537051707130) = box12184_14_gram77_run32 :=
  run_from_eq row12184Orientation.signs 32 14 0xb08660758694653264b0b4a084a032a06498b6a78496a675637580a3b073a253653264b140b1a8b086b061b0b4a084a032a086b9a3b7b6a7b986a675b3756375b1756175b075a07580a3b173a073a253605365324051537051707130 box12184_14_gram77_run0_eq (box12184_14_gram77_run32_eq)

def box12184_14_gram77 : Tree 12 := .close 46 0xb08660758694653264b0b4a084a032a06498b6a78496a675637580a3b073a253653264b140b1a8b086b061b0b4a084a032a086b9a3b7b6a7b986a675b3756375b1756175b075a07580a3b173a073a253605365324051537051707130
private theorem box12184_14_gram77_checked : box12184_14_gram77.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram75_right = true :=
  Tree.checkToFrom_close_eq box12184_14_gram77_run (by decide +kernel)

def box12184_14_gram75 : Tree 12 := .split 55 0x86b9b6a754b6b986a6756375653286b086b9b6a7b986a67563756053653286b063756532512063756532a8b054a032a0213086b9637580a3a253653240b1a8b032a0b1706375b175b075b173b073a25340a1a6b032a0a1305130a3b7b0a5b375a0756075b0736052637053705170 0 7 (176214689946537) box12184_14_gram76 box12184_14_gram77
private theorem box12184_14_gram75_checked : box12184_14_gram75.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram73_right = true :=
  Tree.checkToFrom_split_eq box12184_14_gram75_run box12184_14_gram75_left_eq box12184_14_gram75_right_eq box12184_14_gram76_checked box12184_14_gram77_checked

def box12184_14_gram73 : Tree 12 := .split 1 0x7130 0 5 (130338333218345) box12184_14_gram74 box12184_14_gram75
private theorem box12184_14_gram73_checked : box12184_14_gram73.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram72_left = true :=
  Tree.checkToFrom_split_eq box12184_14_gram73_run box12184_14_gram73_left_eq box12184_14_gram73_right_eq box12184_14_gram74_checked box12184_14_gram75_checked

private def box12184_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram72_right.bind (run row12184Orientation.signs 32 0x86b9a3b7b6a7b986a675b3756375a253653286b032a0532086b9a3b7b6a7b986a675b375637580a3b073a253653232a0532086b9a3b7b3756375a253653232a05320a3b7b6a7a25332a05320a675b3756375a25332a05320a3b7b375a253653232a05320a3b7a25332a0b3756375b175a25332a05320a6b5a253653232a063705130a0756075a25351707130))).map Grid.toRows)
private def box12184_14_gram78_run0 : Option (Grid 12) := box12184_14_gram78_run0Rows.map Grid.ofRows
private theorem box12184_14_gram78_run0_eq : (box12184_14_gram72_right.bind (run row12184Orientation.signs 32 0x86b9a3b7b6a7b986a675b3756375a253653286b032a0532086b9a3b7b6a7b986a675b375637580a3b073a253653232a0532086b9a3b7b3756375a253653232a05320a3b7b6a7a25332a05320a675b3756375a25332a05320a3b7b375a253653232a05320a3b7a25332a0b3756375b175a25332a05320a6b5a253653232a063705130a0756075a25351707130)) = box12184_14_gram78_run0 := by decide +kernel

private def box12184_14_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram78_run0.bind (run row12184Orientation.signs 32 0x86b9a3b7b6a7b986a675b3756375a253653286b032a0532086b9a3b7b6a7b986a675b375637580a3b073a253653232a0532086b9a3b7b3756375a253653232a05320a3b7b6a7a25332a05320))).map Grid.toRows)
private def box12184_14_gram78_run32 : Option (Grid 12) := box12184_14_gram78_run32Rows.map Grid.ofRows
private theorem box12184_14_gram78_run32_eq : (box12184_14_gram78_run0.bind (run row12184Orientation.signs 32 0x86b9a3b7b6a7b986a675b3756375a253653286b032a0532086b9a3b7b6a7b986a675b375637580a3b073a253653232a0532086b9a3b7b3756375a253653232a05320a3b7b6a7a25332a05320)) = box12184_14_gram78_run32 := by decide +kernel

private def box12184_14_gram78_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram78_run32.bind (run row12184Orientation.signs 6 0x86b9a3b7b6a7b986a675b375))).map Grid.toRows)
private def box12184_14_gram78_run64 : Option (Grid 12) := box12184_14_gram78_run64Rows.map Grid.ofRows
private theorem box12184_14_gram78_run64_eq : (box12184_14_gram78_run32.bind (run row12184Orientation.signs 6 0x86b9a3b7b6a7b986a675b375)) = box12184_14_gram78_run64 := by decide +kernel

private theorem box12184_14_gram78_run : box12184_14_gram72_right.bind (run row12184Orientation.signs 70 0x86b9a3b7b6a7b986a675b3756375a253653286b032a0532086b9a3b7b6a7b986a675b375637580a3b073a253653232a0532086b9a3b7b3756375a253653232a05320a3b7b6a7a25332a05320a675b3756375a25332a05320a3b7b375a253653232a05320a3b7a25332a0b3756375b175a25332a05320a6b5a253653232a063705130a0756075a25351707130) = box12184_14_gram78_run64 :=
  run_from_eq row12184Orientation.signs 32 38 0x86b9a3b7b6a7b986a675b3756375a253653286b032a0532086b9a3b7b6a7b986a675b375637580a3b073a253653232a0532086b9a3b7b3756375a253653232a05320a3b7b6a7a25332a05320a675b3756375a25332a05320a3b7b375a253653232a05320a3b7a25332a0b3756375b175a25332a05320a6b5a253653232a063705130a0756075a25351707130 box12184_14_gram78_run0_eq (run_from_eq row12184Orientation.signs 32 6 0x86b9a3b7b6a7b986a675b3756375a253653286b032a0532086b9a3b7b6a7b986a675b375637580a3b073a253653232a0532086b9a3b7b3756375a253653232a05320a3b7b6a7a25332a05320 box12184_14_gram78_run32_eq (box12184_14_gram78_run64_eq))

private def box12184_14_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram78_run64 0 0 0 5 (130338333218345) false).map Grid.toRows)
private def box12184_14_gram78_left : Option (Grid 12) := box12184_14_gram78_leftRows.map Grid.ofRows
private theorem box12184_14_gram78_left_eq : splitChild? row12184Orientation.signs box12184_14_gram78_run64 0 0 0 5 (130338333218345) false = box12184_14_gram78_left := by decide +kernel

private def box12184_14_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram78_run64 0 0 0 5 (130338333218345) true).map Grid.toRows)
private def box12184_14_gram78_right : Option (Grid 12) := box12184_14_gram78_rightRows.map Grid.ofRows
private theorem box12184_14_gram78_right_eq : splitChild? row12184Orientation.signs box12184_14_gram78_run64 0 0 0 5 (130338333218345) true = box12184_14_gram78_right := by decide +kernel

private def box12184_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram78_left.bind (run row12184Orientation.signs 32 0xb073a25332a0213086b9a3b7b6a7b986a675b3756375b17580a3a2536053653240b1a8b086b053206120512032a021306375b17580a3b073a2536053653232a0532051203210a3b7b6a7a675b3756375a25365324051213053203210a3b7b0a5b3756375a075b1732150513021305320))).map Grid.toRows)
private def box12184_14_gram79_run0 : Option (Grid 12) := box12184_14_gram79_run0Rows.map Grid.ofRows
private theorem box12184_14_gram79_run0_eq : (box12184_14_gram78_left.bind (run row12184Orientation.signs 32 0xb073a25332a0213086b9a3b7b6a7b986a675b3756375b17580a3a2536053653240b1a8b086b053206120512032a021306375b17580a3b073a2536053653232a0532051203210a3b7b6a7a675b3756375a25365324051213053203210a3b7b0a5b3756375a075b1732150513021305320)) = box12184_14_gram79_run0 := by decide +kernel

private def box12184_14_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram79_run0.bind (run row12184Orientation.signs 24 0xb073a25332a0213086b9a3b7b6a7b986a675b3756375b17580a3a2536053653240b1a8b086b053206120512032a02130))).map Grid.toRows)
private def box12184_14_gram79_run32 : Option (Grid 12) := box12184_14_gram79_run32Rows.map Grid.ofRows
private theorem box12184_14_gram79_run32_eq : (box12184_14_gram79_run0.bind (run row12184Orientation.signs 24 0xb073a25332a0213086b9a3b7b6a7b986a675b3756375b17580a3a2536053653240b1a8b086b053206120512032a02130)) = box12184_14_gram79_run32 := by decide +kernel

private theorem box12184_14_gram79_run : box12184_14_gram78_left.bind (run row12184Orientation.signs 56 0xb073a25332a0213086b9a3b7b6a7b986a675b3756375b17580a3a2536053653240b1a8b086b053206120512032a021306375b17580a3b073a2536053653232a0532051203210a3b7b6a7a675b3756375a25365324051213053203210a3b7b0a5b3756375a075b1732150513021305320) = box12184_14_gram79_run32 :=
  run_from_eq row12184Orientation.signs 32 24 0xb073a25332a0213086b9a3b7b6a7b986a675b3756375b17580a3a2536053653240b1a8b086b053206120512032a021306375b17580a3b073a2536053653232a0532051203210a3b7b6a7a675b3756375a25365324051213053203210a3b7b0a5b3756375a075b1732150513021305320 box12184_14_gram79_run0_eq (box12184_14_gram79_run32_eq)

private def box12184_14_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram79_run32 0 0 0 7 (198291177810516) false).map Grid.toRows)
private def box12184_14_gram79_left : Option (Grid 12) := box12184_14_gram79_leftRows.map Grid.ofRows
private theorem box12184_14_gram79_left_eq : splitChild? row12184Orientation.signs box12184_14_gram79_run32 0 0 0 7 (198291177810516) false = box12184_14_gram79_left := by decide +kernel

private def box12184_14_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram79_run32 0 0 0 7 (198291177810516) true).map Grid.toRows)
private def box12184_14_gram79_right : Option (Grid 12) := box12184_14_gram79_rightRows.map Grid.ofRows
private theorem box12184_14_gram79_right_eq : splitChild? row12184Orientation.signs box12184_14_gram79_run32 0 0 0 7 (198291177810516) true = box12184_14_gram79_right := by decide +kernel

private def box12184_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram79_left.bind (run row12184Orientation.signs 32 0x869486b064b0b4a084a084906498b6a790b68496b986a675607580a3b07360539062653264b140b1a8b086b061b0b4a084a032a086b992b8a3b7b986b2a5b3756375b1756175b075a075607582a380a3b173b073a253537051707130))).map Grid.toRows)
private def box12184_14_gram80_run0 : Option (Grid 12) := box12184_14_gram80_run0Rows.map Grid.ofRows
private theorem box12184_14_gram80_run0_eq : (box12184_14_gram79_left.bind (run row12184Orientation.signs 32 0x869486b064b0b4a084a084906498b6a790b68496b986a675607580a3b07360539062653264b140b1a8b086b061b0b4a084a032a086b992b8a3b7b986b2a5b3756375b1756175b075a075607582a380a3b173b073a253537051707130)) = box12184_14_gram80_run0 := by decide +kernel

private def box12184_14_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram80_run0.bind (run row12184Orientation.signs 14 0x869486b064b0b4a084a084906498b6a790b68496b986a675607580a3))).map Grid.toRows)
private def box12184_14_gram80_run32 : Option (Grid 12) := box12184_14_gram80_run32Rows.map Grid.ofRows
private theorem box12184_14_gram80_run32_eq : (box12184_14_gram80_run0.bind (run row12184Orientation.signs 14 0x869486b064b0b4a084a084906498b6a790b68496b986a675607580a3)) = box12184_14_gram80_run32 := by decide +kernel

private theorem box12184_14_gram80_run : box12184_14_gram79_left.bind (run row12184Orientation.signs 46 0x869486b064b0b4a084a084906498b6a790b68496b986a675607580a3b07360539062653264b140b1a8b086b061b0b4a084a032a086b992b8a3b7b986b2a5b3756375b1756175b075a075607582a380a3b173b073a253537051707130) = box12184_14_gram80_run32 :=
  run_from_eq row12184Orientation.signs 32 14 0x869486b064b0b4a084a084906498b6a790b68496b986a675607580a3b07360539062653264b140b1a8b086b061b0b4a084a032a086b992b8a3b7b986b2a5b3756375b1756175b075a075607582a380a3b173b073a253537051707130 box12184_14_gram80_run0_eq (box12184_14_gram80_run32_eq)

def box12184_14_gram80 : Tree 12 := .close 46 0x869486b064b0b4a084a084906498b6a790b68496b986a675607580a3b07360539062653264b140b1a8b086b061b0b4a084a032a086b992b8a3b7b986b2a5b3756375b1756175b075a075607582a380a3b173b073a253537051707130
private theorem box12184_14_gram80_checked : box12184_14_gram80.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram79_left = true :=
  Tree.checkToFrom_close_eq box12184_14_gram80_run (by decide +kernel)

private def box12184_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram79_right.bind (run row12184Orientation.signs 32 0xb386b37563758694653264b1b4a084a032a053206498a3b7b6a78496a675b3756375b17561b4b073a2536532613264b140b1a8b086b0b4a084a032a021305320512086b96498a3b7b6a78496b986a675b3756375b17580a3b073a2536532613264b140b1a8b086b0b4a084a032a021305320512086b9a3b7b6a7b986b0a5a675b3756375b1756175a075607580a3b173a073a2536532613240b1a8b086b032a07130213053205120))).map Grid.toRows)
private def box12184_14_gram81_run0 : Option (Grid 12) := box12184_14_gram81_run0Rows.map Grid.ofRows
private theorem box12184_14_gram81_run0_eq : (box12184_14_gram79_right.bind (run row12184Orientation.signs 32 0xb386b37563758694653264b1b4a084a032a053206498a3b7b6a78496a675b3756375b17561b4b073a2536532613264b140b1a8b086b0b4a084a032a021305320512086b96498a3b7b6a78496b986a675b3756375b17580a3b073a2536532613264b140b1a8b086b0b4a084a032a021305320512086b9a3b7b6a7b986b0a5a675b3756375b1756175a075607580a3b173a073a2536532613240b1a8b086b032a07130213053205120)) = box12184_14_gram81_run0 := by decide +kernel

private def box12184_14_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram81_run0.bind (run row12184Orientation.signs 32 0xb386b37563758694653264b1b4a084a032a053206498a3b7b6a78496a675b3756375b17561b4b073a2536532613264b140b1a8b086b0b4a084a032a021305320512086b96498a3b7b6a78496b986a675b3756375b17580a3b073a2536532613264b140b1a8b086b0))).map Grid.toRows)
private def box12184_14_gram81_run32 : Option (Grid 12) := box12184_14_gram81_run32Rows.map Grid.ofRows
private theorem box12184_14_gram81_run32_eq : (box12184_14_gram81_run0.bind (run row12184Orientation.signs 32 0xb386b37563758694653264b1b4a084a032a053206498a3b7b6a78496a675b3756375b17561b4b073a2536532613264b140b1a8b086b0b4a084a032a021305320512086b96498a3b7b6a78496b986a675b3756375b17580a3b073a2536532613264b140b1a8b086b0)) = box12184_14_gram81_run32 := by decide +kernel

private def box12184_14_gram81_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram81_run32.bind (run row12184Orientation.signs 20 0xb386b37563758694653264b1b4a084a032a053206498a3b7b6a78496a675b3756375b17561b4b073))).map Grid.toRows)
private def box12184_14_gram81_run64 : Option (Grid 12) := box12184_14_gram81_run64Rows.map Grid.ofRows
private theorem box12184_14_gram81_run64_eq : (box12184_14_gram81_run32.bind (run row12184Orientation.signs 20 0xb386b37563758694653264b1b4a084a032a053206498a3b7b6a78496a675b3756375b17561b4b073)) = box12184_14_gram81_run64 := by decide +kernel

private theorem box12184_14_gram81_run : box12184_14_gram79_right.bind (run row12184Orientation.signs 84 0xb386b37563758694653264b1b4a084a032a053206498a3b7b6a78496a675b3756375b17561b4b073a2536532613264b140b1a8b086b0b4a084a032a021305320512086b96498a3b7b6a78496b986a675b3756375b17580a3b073a2536532613264b140b1a8b086b0b4a084a032a021305320512086b9a3b7b6a7b986b0a5a675b3756375b1756175a075607580a3b173a073a2536532613240b1a8b086b032a07130213053205120) = box12184_14_gram81_run64 :=
  run_from_eq row12184Orientation.signs 32 52 0xb386b37563758694653264b1b4a084a032a053206498a3b7b6a78496a675b3756375b17561b4b073a2536532613264b140b1a8b086b0b4a084a032a021305320512086b96498a3b7b6a78496b986a675b3756375b17580a3b073a2536532613264b140b1a8b086b0b4a084a032a021305320512086b9a3b7b6a7b986b0a5a675b3756375b1756175a075607580a3b173a073a2536532613240b1a8b086b032a07130213053205120 box12184_14_gram81_run0_eq (run_from_eq row12184Orientation.signs 32 20 0xb386b37563758694653264b1b4a084a032a053206498a3b7b6a78496a675b3756375b17561b4b073a2536532613264b140b1a8b086b0b4a084a032a021305320512086b96498a3b7b6a78496b986a675b3756375b17580a3b073a2536532613264b140b1a8b086b0 box12184_14_gram81_run32_eq (box12184_14_gram81_run64_eq))

def box12184_14_gram81 : Tree 12 := .close 84 0xb386b37563758694653264b1b4a084a032a053206498a3b7b6a78496a675b3756375b17561b4b073a2536532613264b140b1a8b086b0b4a084a032a021305320512086b96498a3b7b6a78496b986a675b3756375b17580a3b073a2536532613264b140b1a8b086b0b4a084a032a021305320512086b9a3b7b6a7b986b0a5a675b3756375b1756175a075607580a3b173a073a2536532613240b1a8b086b032a07130213053205120
private theorem box12184_14_gram81_checked : box12184_14_gram81.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram79_right = true :=
  Tree.checkToFrom_close_eq box12184_14_gram81_run (by decide +kernel)

def box12184_14_gram79 : Tree 12 := .split 56 0xb073a25332a0213086b9a3b7b6a7b986a675b3756375b17580a3a2536053653240b1a8b086b053206120512032a021306375b17580a3b073a2536053653232a0532051203210a3b7b6a7a675b3756375a25365324051213053203210a3b7b0a5b3756375a075b1732150513021305320 0 7 (198291177810516) box12184_14_gram80 box12184_14_gram81
private theorem box12184_14_gram79_checked : box12184_14_gram79.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram78_left = true :=
  Tree.checkToFrom_split_eq box12184_14_gram79_run box12184_14_gram79_left_eq box12184_14_gram79_right_eq box12184_14_gram80_checked box12184_14_gram81_checked

private def box12184_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram78_right.bind (run row12184Orientation.signs 32 0x403143a04310409890b680a340b1a8b0b4a084a0b980a3b7b6a790b6b986a675b375b17590a480a39062653240b1a8b086b0b4a053a032a0a980512086b992b8a3b7b6a790b6b986a675b3756375b17580a3a253b1a29062653240b1a8b086b0b4a053a082a032a02130512086b992b8a3b7b6a7b986b2a5a675b375637580a3a253b1a2653240b140a1a8b086b053a0b2a082a032a021a06370a250a130213086b9a3b7b6a7b986b2a5b0a5a675b375b075a075607582a380a3b173a253a0526052653286b032a051305320))).map Grid.toRows)
private def box12184_14_gram82_run0 : Option (Grid 12) := box12184_14_gram82_run0Rows.map Grid.ofRows
private theorem box12184_14_gram82_run0_eq : (box12184_14_gram78_right.bind (run row12184Orientation.signs 32 0x403143a04310409890b680a340b1a8b0b4a084a0b980a3b7b6a790b6b986a675b375b17590a480a39062653240b1a8b086b0b4a053a032a0a980512086b992b8a3b7b6a790b6b986a675b3756375b17580a3a253b1a29062653240b1a8b086b0b4a053a082a032a02130512086b992b8a3b7b6a7b986b2a5a675b375637580a3a253b1a2653240b140a1a8b086b053a0b2a082a032a021a06370a250a130213086b9a3b7b6a7b986b2a5b0a5a675b375b075a075607582a380a3b173a253a0526052653286b032a051305320)) = box12184_14_gram82_run0 := by decide +kernel

private def box12184_14_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram82_run0.bind (run row12184Orientation.signs 32 0x403143a04310409890b680a340b1a8b0b4a084a0b980a3b7b6a790b6b986a675b375b17590a480a39062653240b1a8b086b0b4a053a032a0a980512086b992b8a3b7b6a790b6b986a675b3756375b17580a3a253b1a29062653240b1a8b086b0b4a053a082a032a02130512086b992b8a3b7b6a7b986b2a5a675b375637580a3a253b1a2653240b140a1a8b0))).map Grid.toRows)
private def box12184_14_gram82_run32 : Option (Grid 12) := box12184_14_gram82_run32Rows.map Grid.ofRows
private theorem box12184_14_gram82_run32_eq : (box12184_14_gram82_run0.bind (run row12184Orientation.signs 32 0x403143a04310409890b680a340b1a8b0b4a084a0b980a3b7b6a790b6b986a675b375b17590a480a39062653240b1a8b086b0b4a053a032a0a980512086b992b8a3b7b6a790b6b986a675b3756375b17580a3a253b1a29062653240b1a8b086b0b4a053a082a032a02130512086b992b8a3b7b6a7b986b2a5a675b375637580a3a253b1a2653240b140a1a8b0)) = box12184_14_gram82_run32 := by decide +kernel

private def box12184_14_gram82_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram82_run32.bind (run row12184Orientation.signs 32 0x403143a04310409890b680a340b1a8b0b4a084a0b980a3b7b6a790b6b986a675b375b17590a480a39062653240b1a8b086b0b4a053a032a0a980512086b992b8a3b7b6a790b6b986a675b375))).map Grid.toRows)
private def box12184_14_gram82_run64 : Option (Grid 12) := box12184_14_gram82_run64Rows.map Grid.ofRows
private theorem box12184_14_gram82_run64_eq : (box12184_14_gram82_run32.bind (run row12184Orientation.signs 32 0x403143a04310409890b680a340b1a8b0b4a084a0b980a3b7b6a790b6b986a675b375b17590a480a39062653240b1a8b086b0b4a053a032a0a980512086b992b8a3b7b6a790b6b986a675b375)) = box12184_14_gram82_run64 := by decide +kernel

private def box12184_14_gram82_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram82_run64.bind (run row12184Orientation.signs 6 0x403143a04310409890b680a3))).map Grid.toRows)
private def box12184_14_gram82_run96 : Option (Grid 12) := box12184_14_gram82_run96Rows.map Grid.ofRows
private theorem box12184_14_gram82_run96_eq : (box12184_14_gram82_run64.bind (run row12184Orientation.signs 6 0x403143a04310409890b680a3)) = box12184_14_gram82_run96 := by decide +kernel

private theorem box12184_14_gram82_run : box12184_14_gram78_right.bind (run row12184Orientation.signs 102 0x403143a04310409890b680a340b1a8b0b4a084a0b980a3b7b6a790b6b986a675b375b17590a480a39062653240b1a8b086b0b4a053a032a0a980512086b992b8a3b7b6a790b6b986a675b3756375b17580a3a253b1a29062653240b1a8b086b0b4a053a082a032a02130512086b992b8a3b7b6a7b986b2a5a675b375637580a3a253b1a2653240b140a1a8b086b053a0b2a082a032a021a06370a250a130213086b9a3b7b6a7b986b2a5b0a5a675b375b075a075607582a380a3b173a253a0526052653286b032a051305320) = box12184_14_gram82_run96 :=
  run_from_eq row12184Orientation.signs 32 70 0x403143a04310409890b680a340b1a8b0b4a084a0b980a3b7b6a790b6b986a675b375b17590a480a39062653240b1a8b086b0b4a053a032a0a980512086b992b8a3b7b6a790b6b986a675b3756375b17580a3a253b1a29062653240b1a8b086b0b4a053a082a032a02130512086b992b8a3b7b6a7b986b2a5a675b375637580a3a253b1a2653240b140a1a8b086b053a0b2a082a032a021a06370a250a130213086b9a3b7b6a7b986b2a5b0a5a675b375b075a075607582a380a3b173a253a0526052653286b032a051305320 box12184_14_gram82_run0_eq (run_from_eq row12184Orientation.signs 32 38 0x403143a04310409890b680a340b1a8b0b4a084a0b980a3b7b6a790b6b986a675b375b17590a480a39062653240b1a8b086b0b4a053a032a0a980512086b992b8a3b7b6a790b6b986a675b3756375b17580a3a253b1a29062653240b1a8b086b0b4a053a082a032a02130512086b992b8a3b7b6a7b986b2a5a675b375637580a3a253b1a2653240b140a1a8b0 box12184_14_gram82_run32_eq (run_from_eq row12184Orientation.signs 32 6 0x403143a04310409890b680a340b1a8b0b4a084a0b980a3b7b6a790b6b986a675b375b17590a480a39062653240b1a8b086b0b4a053a032a0a980512086b992b8a3b7b6a790b6b986a675b375 box12184_14_gram82_run64_eq (box12184_14_gram82_run96_eq)))

def box12184_14_gram82 : Tree 12 := .close 102 0x403143a04310409890b680a340b1a8b0b4a084a0b980a3b7b6a790b6b986a675b375b17590a480a39062653240b1a8b086b0b4a053a032a0a980512086b992b8a3b7b6a790b6b986a675b3756375b17580a3a253b1a29062653240b1a8b086b0b4a053a082a032a02130512086b992b8a3b7b6a7b986b2a5a675b375637580a3a253b1a2653240b140a1a8b086b053a0b2a082a032a021a06370a250a130213086b9a3b7b6a7b986b2a5b0a5a675b375b075a075607582a380a3b173a253a0526052653286b032a051305320
private theorem box12184_14_gram82_checked : box12184_14_gram82.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram78_right = true :=
  Tree.checkToFrom_close_eq box12184_14_gram82_run (by decide +kernel)

def box12184_14_gram78 : Tree 12 := .split 70 0x86b9a3b7b6a7b986a675b3756375a253653286b032a0532086b9a3b7b6a7b986a675b375637580a3b073a253653232a0532086b9a3b7b3756375a253653232a05320a3b7b6a7a25332a05320a675b3756375a25332a05320a3b7b375a253653232a05320a3b7a25332a0b3756375b175a25332a05320a6b5a253653232a063705130a0756075a25351707130 0 5 (130338333218345) box12184_14_gram79 box12184_14_gram82
private theorem box12184_14_gram78_checked : box12184_14_gram78.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram72_right = true :=
  Tree.checkToFrom_split_eq box12184_14_gram78_run box12184_14_gram78_left_eq box12184_14_gram78_right_eq box12184_14_gram79_checked box12184_14_gram82_checked

def box12184_14_gram72 : Tree 12 := .split 19 0x53b7b3a5532032a0a25332a05320a25332a0a25332a05320a25332a0a253532032a0a250a075 0 7 (187252933878527) box12184_14_gram73 box12184_14_gram78
theorem box12184_14_gram72_checked : box12184_14_gram72.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram71_left = true :=
  Tree.checkToFrom_split_eq box12184_14_gram72_run box12184_14_gram72_left_eq box12184_14_gram72_right_eq box12184_14_gram73_checked box12184_14_gram78_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
