module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram682_right.bind (run row27686Orientation.signs 20 0x21303210217321303210217321303210217321303210217321303210217321303210217387a3a371))).map Grid.toRows)
private def box27686_17_gram696_run0 : Option (Grid 12) := box27686_17_gram696_run0Rows.map Grid.ofRows
private theorem box27686_17_gram696_run0_eq : (box27686_17_gram682_right.bind (run row27686Orientation.signs 20 0x21303210217321303210217321303210217321303210217321303210217321303210217387a3a371)) = box27686_17_gram696_run0 := by decide +kernel

private theorem box27686_17_gram696_run : box27686_17_gram682_right.bind (run row27686Orientation.signs 20 0x21303210217321303210217321303210217321303210217321303210217321303210217387a3a371) = box27686_17_gram696_run0 :=
  box27686_17_gram696_run0_eq

private def box27686_17_gram696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram696_run0 0 0 1 10 (91901038730146) false).map Grid.toRows)
private def box27686_17_gram696_left : Option (Grid 12) := box27686_17_gram696_leftRows.map Grid.ofRows
private theorem box27686_17_gram696_left_eq : splitChild? row27686Orientation.signs box27686_17_gram696_run0 0 0 1 10 (91901038730146) false = box27686_17_gram696_left := by decide +kernel

private def box27686_17_gram696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram696_run0 0 0 1 10 (91901038730146) true).map Grid.toRows)
private def box27686_17_gram696_right : Option (Grid 12) := box27686_17_gram696_rightRows.map Grid.ofRows
private theorem box27686_17_gram696_right_eq : splitChild? row27686Orientation.signs box27686_17_gram696_run0 0 0 1 10 (91901038730146) true = box27686_17_gram696_right := by decide +kernel

private def box27686_17_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram696_left.bind (run row27686Orientation.signs 32 0x63a8618761a5a62186217621618761a5827387a1a6217621618761a5a621762161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5a62161a5a62161a5a62181737653615287a1527381735371637287a175a1a371a271))).map Grid.toRows)
private def box27686_17_gram697_run0 : Option (Grid 12) := box27686_17_gram697_run0Rows.map Grid.ofRows
private theorem box27686_17_gram697_run0_eq : (box27686_17_gram696_left.bind (run row27686Orientation.signs 32 0x63a8618761a5a62186217621618761a5827387a1a6217621618761a5a621762161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5a62161a5a62161a5a62181737653615287a1527381735371637287a175a1a371a271)) = box27686_17_gram697_run0 := by decide +kernel

private def box27686_17_gram697_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram697_run0.bind (run row27686Orientation.signs 14 0x63a8618761a5a62186217621618761a5827387a1a6217621618761a5))).map Grid.toRows)
private def box27686_17_gram697_run32 : Option (Grid 12) := box27686_17_gram697_run32Rows.map Grid.ofRows
private theorem box27686_17_gram697_run32_eq : (box27686_17_gram697_run0.bind (run row27686Orientation.signs 14 0x63a8618761a5a62186217621618761a5827387a1a6217621618761a5)) = box27686_17_gram697_run32 := by decide +kernel

private theorem box27686_17_gram697_run : box27686_17_gram696_left.bind (run row27686Orientation.signs 46 0x63a8618761a5a62186217621618761a5827387a1a6217621618761a5a621762161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5a62161a5a62161a5a62181737653615287a1527381735371637287a175a1a371a271) = box27686_17_gram697_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x63a8618761a5a62186217621618761a5827387a1a6217621618761a5a621762161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5a62161a5a62161a5a62181737653615287a1527381735371637287a175a1a371a271 box27686_17_gram697_run0_eq (box27686_17_gram697_run32_eq)

private def box27686_17_gram697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram697_run32 0 0 3 7 (28264891903790) false).map Grid.toRows)
private def box27686_17_gram697_left : Option (Grid 12) := box27686_17_gram697_leftRows.map Grid.ofRows
private theorem box27686_17_gram697_left_eq : splitChild? row27686Orientation.signs box27686_17_gram697_run32 0 0 3 7 (28264891903790) false = box27686_17_gram697_left := by decide +kernel

private def box27686_17_gram697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram697_run32 0 0 3 7 (28264891903790) true).map Grid.toRows)
private def box27686_17_gram697_right : Option (Grid 12) := box27686_17_gram697_rightRows.map Grid.ofRows
private theorem box27686_17_gram697_right_eq : splitChild? row27686Orientation.signs box27686_17_gram697_run32 0 0 3 7 (28264891903790) true = box27686_17_gram697_right := by decide +kernel

private def box27686_17_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram697_left.bind (run row27686Orientation.signs 22 0x31202186617586738273817361737632713287a175a1632121303210638761a5817321737132a62186217621))).map Grid.toRows)
private def box27686_17_gram698_run0 : Option (Grid 12) := box27686_17_gram698_run0Rows.map Grid.ofRows
private theorem box27686_17_gram698_run0_eq : (box27686_17_gram697_left.bind (run row27686Orientation.signs 22 0x31202186617586738273817361737632713287a175a1632121303210638761a5817321737132a62186217621)) = box27686_17_gram698_run0 := by decide +kernel

private theorem box27686_17_gram698_run : box27686_17_gram697_left.bind (run row27686Orientation.signs 22 0x31202186617586738273817361737632713287a175a1632121303210638761a5817321737132a62186217621) = box27686_17_gram698_run0 :=
  box27686_17_gram698_run0_eq

def box27686_17_gram698 : Tree 12 := .close 22 0x31202186617586738273817361737632713287a175a1632121303210638761a5817321737132a62186217621
private theorem box27686_17_gram698_checked : box27686_17_gram698.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram697_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram698_run (by decide +kernel)

private def box27686_17_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram697_right.bind (run row27686Orientation.signs 19 0x218661758673827361737563763287a16387817376326321321063a8a68585732173a371a621))).map Grid.toRows)
private def box27686_17_gram699_run0 : Option (Grid 12) := box27686_17_gram699_run0Rows.map Grid.ofRows
private theorem box27686_17_gram699_run0_eq : (box27686_17_gram697_right.bind (run row27686Orientation.signs 19 0x218661758673827361737563763287a16387817376326321321063a8a68585732173a371a621)) = box27686_17_gram699_run0 := by decide +kernel

private theorem box27686_17_gram699_run : box27686_17_gram697_right.bind (run row27686Orientation.signs 19 0x218661758673827361737563763287a16387817376326321321063a8a68585732173a371a621) = box27686_17_gram699_run0 :=
  box27686_17_gram699_run0_eq

def box27686_17_gram699 : Tree 12 := .close 19 0x218661758673827361737563763287a16387817376326321321063a8a68585732173a371a621
private theorem box27686_17_gram699_checked : box27686_17_gram699.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram697_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram699_run (by decide +kernel)

def box27686_17_gram697 : Tree 12 := .split 46 0x63a8618761a5a62186217621618761a5827387a1a6217621618761a5a621762161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5a62161a5a62161a5a62181737653615287a1527381735371637287a175a1a371a271 3 7 (28264891903790) box27686_17_gram698 box27686_17_gram699
private theorem box27686_17_gram697_checked : box27686_17_gram697.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram696_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram697_run box27686_17_gram697_left_eq box27686_17_gram697_right_eq box27686_17_gram698_checked box27686_17_gram699_checked

private def box27686_17_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram696_right.bind (run row27686Orientation.signs 32 0x817387a1817387a1817387a1817387a161a5817387a1a62161a5817387a1a62161a5817387a1a6218173615287a1a27352738173637287a175a1a471a3713210))).map Grid.toRows)
private def box27686_17_gram700_run0 : Option (Grid 12) := box27686_17_gram700_run0Rows.map Grid.ofRows
private theorem box27686_17_gram700_run0_eq : (box27686_17_gram696_right.bind (run row27686Orientation.signs 32 0x817387a1817387a1817387a1817387a161a5817387a1a62161a5817387a1a62161a5817387a1a6218173615287a1a27352738173637287a175a1a471a3713210)) = box27686_17_gram700_run0 := by decide +kernel

private theorem box27686_17_gram700_run : box27686_17_gram696_right.bind (run row27686Orientation.signs 32 0x817387a1817387a1817387a1817387a161a5817387a1a62161a5817387a1a62161a5817387a1a6218173615287a1a27352738173637287a175a1a471a3713210) = box27686_17_gram700_run0 :=
  box27686_17_gram700_run0_eq

private def box27686_17_gram700_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram700_run0 0 0 3 7 (28264891903790) false).map Grid.toRows)
private def box27686_17_gram700_left : Option (Grid 12) := box27686_17_gram700_leftRows.map Grid.ofRows
private theorem box27686_17_gram700_left_eq : splitChild? row27686Orientation.signs box27686_17_gram700_run0 0 0 3 7 (28264891903790) false = box27686_17_gram700_left := by decide +kernel

private def box27686_17_gram700_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram700_run0 0 0 3 7 (28264891903790) true).map Grid.toRows)
private def box27686_17_gram700_right : Option (Grid 12) := box27686_17_gram700_rightRows.map Grid.ofRows
private theorem box27686_17_gram700_right_eq : splitChild? row27686Orientation.signs box27686_17_gram700_run0 0 0 3 7 (28264891903790) true = box27686_17_gram700_right := by decide +kernel

private def box27686_17_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram700_left.bind (run row27686Orientation.signs 32 0x8641649086b996b898b661a581738732843287a143714271826142314031a62186216021984096402130321043a764a561a5a273827381732173807384a26072763284327132703287a1a471847164715471a37143718261423170314031a62186217621632160212130321043a761a575a3a273827381732173713287a175a1a471a37153714371a62121303210a27381732173713287a1a371))).map Grid.toRows)
private def box27686_17_gram701_run0 : Option (Grid 12) := box27686_17_gram701_run0Rows.map Grid.ofRows
private theorem box27686_17_gram701_run0_eq : (box27686_17_gram700_left.bind (run row27686Orientation.signs 32 0x8641649086b996b898b661a581738732843287a143714271826142314031a62186216021984096402130321043a764a561a5a273827381732173807384a26072763284327132703287a1a471847164715471a37143718261423170314031a62186217621632160212130321043a761a575a3a273827381732173713287a175a1a471a37153714371a62121303210a27381732173713287a1a371)) = box27686_17_gram701_run0 := by decide +kernel

private def box27686_17_gram701_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram701_run0.bind (run row27686Orientation.signs 32 0x8641649086b996b898b661a581738732843287a143714271826142314031a62186216021984096402130321043a764a561a5a273827381732173807384a26072763284327132703287a1a471847164715471a371437182614231))).map Grid.toRows)
private def box27686_17_gram701_run32 : Option (Grid 12) := box27686_17_gram701_run32Rows.map Grid.ofRows
private theorem box27686_17_gram701_run32_eq : (box27686_17_gram701_run0.bind (run row27686Orientation.signs 32 0x8641649086b996b898b661a581738732843287a143714271826142314031a62186216021984096402130321043a764a561a5a273827381732173807384a26072763284327132703287a1a471847164715471a371437182614231)) = box27686_17_gram701_run32 := by decide +kernel

private def box27686_17_gram701_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram701_run32.bind (run row27686Orientation.signs 13 0x8641649086b996b898b661a581738732843287a1437142718261))).map Grid.toRows)
private def box27686_17_gram701_run64 : Option (Grid 12) := box27686_17_gram701_run64Rows.map Grid.ofRows
private theorem box27686_17_gram701_run64_eq : (box27686_17_gram701_run32.bind (run row27686Orientation.signs 13 0x8641649086b996b898b661a581738732843287a1437142718261)) = box27686_17_gram701_run64 := by decide +kernel

private theorem box27686_17_gram701_run : box27686_17_gram700_left.bind (run row27686Orientation.signs 77 0x8641649086b996b898b661a581738732843287a143714271826142314031a62186216021984096402130321043a764a561a5a273827381732173807384a26072763284327132703287a1a471847164715471a37143718261423170314031a62186217621632160212130321043a761a575a3a273827381732173713287a175a1a471a37153714371a62121303210a27381732173713287a1a371) = box27686_17_gram701_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x8641649086b996b898b661a581738732843287a143714271826142314031a62186216021984096402130321043a764a561a5a273827381732173807384a26072763284327132703287a1a471847164715471a37143718261423170314031a62186217621632160212130321043a761a575a3a273827381732173713287a175a1a471a37153714371a62121303210a27381732173713287a1a371 box27686_17_gram701_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x8641649086b996b898b661a581738732843287a143714271826142314031a62186216021984096402130321043a764a561a5a273827381732173807384a26072763284327132703287a1a471847164715471a371437182614231 box27686_17_gram701_run32_eq (box27686_17_gram701_run64_eq))

def box27686_17_gram701 : Tree 12 := .close 77 0x8641649086b996b898b661a581738732843287a143714271826142314031a62186216021984096402130321043a764a561a5a273827381732173807384a26072763284327132703287a1a471847164715471a37143718261423170314031a62186217621632160212130321043a761a575a3a273827381732173713287a175a1a471a37153714371a62121303210a27381732173713287a1a371
private theorem box27686_17_gram701_checked : box27686_17_gram701.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram700_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram701_run (by decide +kernel)

private def box27686_17_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram700_right.bind (run row27686Orientation.signs 32 0x4231a62181732173703287a160212130321061a5a27382738173217387a1817387a1a62121303210a273817387a140312130321084a743a781732173a3714371))).map Grid.toRows)
private def box27686_17_gram702_run0 : Option (Grid 12) := box27686_17_gram702_run0Rows.map Grid.ofRows
private theorem box27686_17_gram702_run0_eq : (box27686_17_gram700_right.bind (run row27686Orientation.signs 32 0x4231a62181732173703287a160212130321061a5a27382738173217387a1817387a1a62121303210a273817387a140312130321084a743a781732173a3714371)) = box27686_17_gram702_run0 := by decide +kernel

private theorem box27686_17_gram702_run : box27686_17_gram700_right.bind (run row27686Orientation.signs 32 0x4231a62181732173703287a160212130321061a5a27382738173217387a1817387a1a62121303210a273817387a140312130321084a743a781732173a3714371) = box27686_17_gram702_run0 :=
  box27686_17_gram702_run0_eq

private def box27686_17_gram702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram702_run0 0 0 1 7 (-34295154944767) false).map Grid.toRows)
private def box27686_17_gram702_left : Option (Grid 12) := box27686_17_gram702_leftRows.map Grid.ofRows
private theorem box27686_17_gram702_left_eq : splitChild? row27686Orientation.signs box27686_17_gram702_run0 0 0 1 7 (-34295154944767) false = box27686_17_gram702_left := by decide +kernel

private def box27686_17_gram702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram702_run0 0 0 1 7 (-34295154944767) true).map Grid.toRows)
private def box27686_17_gram702_right : Option (Grid 12) := box27686_17_gram702_rightRows.map Grid.ofRows
private theorem box27686_17_gram702_right_eq : splitChild? row27686Orientation.signs box27686_17_gram702_run0 0 0 1 7 (-34295154944767) true = box27686_17_gram702_right := by decide +kernel

private def box27686_17_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram702_left.bind (run row27686Orientation.signs 32 0x639464936481967184719761973163219640914096b863a898b661a584938173914387a184a143714031a62186219840964043a764a5a27382738173807384a287a142a1a471847164715471a37143718261703186217621))).map Grid.toRows)
private def box27686_17_gram703_run0 : Option (Grid 12) := box27686_17_gram703_run0Rows.map Grid.ofRows
private theorem box27686_17_gram703_run0_eq : (box27686_17_gram702_left.bind (run row27686Orientation.signs 32 0x639464936481967184719761973163219640914096b863a898b661a584938173914387a184a143714031a62186219840964043a764a5a27382738173807384a287a142a1a471847164715471a37143718261703186217621)) = box27686_17_gram703_run0 := by decide +kernel

private def box27686_17_gram703_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram703_run0.bind (run row27686Orientation.signs 12 0x639464936481967184719761973163219640914096b863a8))).map Grid.toRows)
private def box27686_17_gram703_run32 : Option (Grid 12) := box27686_17_gram703_run32Rows.map Grid.ofRows
private theorem box27686_17_gram703_run32_eq : (box27686_17_gram703_run0.bind (run row27686Orientation.signs 12 0x639464936481967184719761973163219640914096b863a8)) = box27686_17_gram703_run32 := by decide +kernel

private theorem box27686_17_gram703_run : box27686_17_gram702_left.bind (run row27686Orientation.signs 44 0x639464936481967184719761973163219640914096b863a898b661a584938173914387a184a143714031a62186219840964043a764a5a27382738173807384a287a142a1a471847164715471a37143718261703186217621) = box27686_17_gram703_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x639464936481967184719761973163219640914096b863a898b661a584938173914387a184a143714031a62186219840964043a764a5a27382738173807384a287a142a1a471847164715471a37143718261703186217621 box27686_17_gram703_run0_eq (box27686_17_gram703_run32_eq)

def box27686_17_gram703 : Tree 12 := .close 44 0x639464936481967184719761973163219640914096b863a898b661a584938173914387a184a143714031a62186219840964043a764a5a27382738173807384a287a142a1a471847164715471a37143718261703186217621
private theorem box27686_17_gram703_checked : box27686_17_gram703.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram702_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram703_run (by decide +kernel)

private def box27686_17_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram702_right.bind (run row27686Orientation.signs 32 0x63212130321063b8b3a6ba86b375617575a3b783a382a6818671537187618261a6217621632121303210b58661758573a2738173217387a175a18671a3717621))).map Grid.toRows)
private def box27686_17_gram704_run0 : Option (Grid 12) := box27686_17_gram704_run0Rows.map Grid.ofRows
private theorem box27686_17_gram704_run0_eq : (box27686_17_gram702_right.bind (run row27686Orientation.signs 32 0x63212130321063b8b3a6ba86b375617575a3b783a382a6818671537187618261a6217621632121303210b58661758573a2738173217387a175a18671a3717621)) = box27686_17_gram704_run0 := by decide +kernel

private theorem box27686_17_gram704_run : box27686_17_gram702_right.bind (run row27686Orientation.signs 32 0x63212130321063b8b3a6ba86b375617575a3b783a382a6818671537187618261a6217621632121303210b58661758573a2738173217387a175a18671a3717621) = box27686_17_gram704_run0 :=
  box27686_17_gram704_run0_eq

def box27686_17_gram704 : Tree 12 := .close 32 0x63212130321063b8b3a6ba86b375617575a3b783a382a6818671537187618261a6217621632121303210b58661758573a2738173217387a175a18671a3717621
private theorem box27686_17_gram704_checked : box27686_17_gram704.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram702_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram704_run (by decide +kernel)

def box27686_17_gram702 : Tree 12 := .split 32 0x4231a62181732173703287a160212130321061a5a27382738173217387a1817387a1a62121303210a273817387a140312130321084a743a781732173a3714371 1 7 (-34295154944767) box27686_17_gram703 box27686_17_gram704
private theorem box27686_17_gram702_checked : box27686_17_gram702.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram700_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram702_run box27686_17_gram702_left_eq box27686_17_gram702_right_eq box27686_17_gram703_checked box27686_17_gram704_checked

def box27686_17_gram700 : Tree 12 := .split 32 0x817387a1817387a1817387a1817387a161a5817387a1a62161a5817387a1a62161a5817387a1a6218173615287a1a27352738173637287a175a1a471a3713210 3 7 (28264891903790) box27686_17_gram701 box27686_17_gram702
private theorem box27686_17_gram700_checked : box27686_17_gram700.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram696_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram700_run box27686_17_gram700_left_eq box27686_17_gram700_right_eq box27686_17_gram701_checked box27686_17_gram702_checked

def box27686_17_gram696 : Tree 12 := .split 20 0x21303210217321303210217321303210217321303210217321303210217321303210217387a3a371 1 10 (91901038730146) box27686_17_gram697 box27686_17_gram700
theorem box27686_17_gram696_checked : box27686_17_gram696.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram682_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram696_run box27686_17_gram696_left_eq box27686_17_gram696_right_eq box27686_17_gram697_checked box27686_17_gram700_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
