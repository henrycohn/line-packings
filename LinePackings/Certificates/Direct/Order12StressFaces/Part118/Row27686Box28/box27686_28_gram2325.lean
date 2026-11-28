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
private def box27686_28_gram2325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2305_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
private def box27686_28_gram2325_run0 : Option (Grid 12) := box27686_28_gram2325_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2325_run0_eq : (box27686_28_gram2305_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_28_gram2325_run0 := by decide +kernel

private theorem box27686_28_gram2325_run : box27686_28_gram2305_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_28_gram2325_run0 :=
  box27686_28_gram2325_run0_eq

private def box27686_28_gram2325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2325_run0 0 0 1 10 (130234429369519) false).map Grid.toRows)
private def box27686_28_gram2325_left : Option (Grid 12) := box27686_28_gram2325_leftRows.map Grid.ofRows
private theorem box27686_28_gram2325_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2325_run0 0 0 1 10 (130234429369519) false = box27686_28_gram2325_left := by decide +kernel

private def box27686_28_gram2325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2325_run0 0 0 1 10 (130234429369519) true).map Grid.toRows)
private def box27686_28_gram2325_right : Option (Grid 12) := box27686_28_gram2325_rightRows.map Grid.ofRows
private theorem box27686_28_gram2325_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2325_run0 0 0 1 10 (130234429369519) true = box27686_28_gram2325_right := by decide +kernel

private def box27686_28_gram2326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2325_left.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
private def box27686_28_gram2326_run0 : Option (Grid 12) := box27686_28_gram2326_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2326_run0_eq : (box27686_28_gram2325_left.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_28_gram2326_run0 := by decide +kernel

private theorem box27686_28_gram2326_run : box27686_28_gram2325_left.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_28_gram2326_run0 :=
  box27686_28_gram2326_run0_eq

private def box27686_28_gram2326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2326_run0 0 0 1 7 (-62104447762052) false).map Grid.toRows)
private def box27686_28_gram2326_left : Option (Grid 12) := box27686_28_gram2326_leftRows.map Grid.ofRows
private theorem box27686_28_gram2326_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2326_run0 0 0 1 7 (-62104447762052) false = box27686_28_gram2326_left := by decide +kernel

private def box27686_28_gram2326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2326_run0 0 0 1 7 (-62104447762052) true).map Grid.toRows)
private def box27686_28_gram2326_right : Option (Grid 12) := box27686_28_gram2326_rightRows.map Grid.ofRows
private theorem box27686_28_gram2326_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2326_run0 0 0 1 7 (-62104447762052) true = box27686_28_gram2326_right := by decide +kernel

private def box27686_28_gram2327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2326_left.bind (run row27686Orientation.signs 16 0x98408493807397314031984084a787a380a3a073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_28_gram2327_run0 : Option (Grid 12) := box27686_28_gram2327_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2327_run0_eq : (box27686_28_gram2326_left.bind (run row27686Orientation.signs 16 0x98408493807397314031984084a787a380a3a073914375a1a471a37143717031)) = box27686_28_gram2327_run0 := by decide +kernel

private theorem box27686_28_gram2327_run : box27686_28_gram2326_left.bind (run row27686Orientation.signs 16 0x98408493807397314031984084a787a380a3a073914375a1a471a37143717031) = box27686_28_gram2327_run0 :=
  box27686_28_gram2327_run0_eq

private def box27686_28_gram2327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2327_run0 0 0 3 7 (62122013767611) false).map Grid.toRows)
private def box27686_28_gram2327_left : Option (Grid 12) := box27686_28_gram2327_leftRows.map Grid.ofRows
private theorem box27686_28_gram2327_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2327_run0 0 0 3 7 (62122013767611) false = box27686_28_gram2327_left := by decide +kernel

private def box27686_28_gram2327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2327_run0 0 0 3 7 (62122013767611) true).map Grid.toRows)
private def box27686_28_gram2327_right : Option (Grid 12) := box27686_28_gram2327_rightRows.map Grid.ofRows
private theorem box27686_28_gram2327_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2327_run0 0 0 3 7 (62122013767611) true = box27686_28_gram2327_right := by decide +kernel

private def box27686_28_gram2328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2327_left.bind (run row27686Orientation.signs 32 0x98b698a3a382967182618621762186b996b8617596718621762161a582737692a62196b861a587a1a621862161a5819397838273a62161a598a392a3a653635292a0a94098409740a2735273217380738471403184a0327087a38493a983a073914390436372a3715371437170313270))).map Grid.toRows)
private def box27686_28_gram2328_run0 : Option (Grid 12) := box27686_28_gram2328_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2328_run0_eq : (box27686_28_gram2327_left.bind (run row27686Orientation.signs 32 0x98b698a3a382967182618621762186b996b8617596718621762161a582737692a62196b861a587a1a621862161a5819397838273a62161a598a392a3a653635292a0a94098409740a2735273217380738471403184a0327087a38493a983a073914390436372a3715371437170313270)) = box27686_28_gram2328_run0 := by decide +kernel

private def box27686_28_gram2328_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2328_run0.bind (run row27686Orientation.signs 24 0x98b698a3a382967182618621762186b996b8617596718621762161a582737692a62196b861a587a1a621862161a58193))).map Grid.toRows)
private def box27686_28_gram2328_run32 : Option (Grid 12) := box27686_28_gram2328_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2328_run32_eq : (box27686_28_gram2328_run0.bind (run row27686Orientation.signs 24 0x98b698a3a382967182618621762186b996b8617596718621762161a582737692a62196b861a587a1a621862161a58193)) = box27686_28_gram2328_run32 := by decide +kernel

private theorem box27686_28_gram2328_run : box27686_28_gram2327_left.bind (run row27686Orientation.signs 56 0x98b698a3a382967182618621762186b996b8617596718621762161a582737692a62196b861a587a1a621862161a5819397838273a62161a598a392a3a653635292a0a94098409740a2735273217380738471403184a0327087a38493a983a073914390436372a3715371437170313270) = box27686_28_gram2328_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x98b698a3a382967182618621762186b996b8617596718621762161a582737692a62196b861a587a1a621862161a5819397838273a62161a598a392a3a653635292a0a94098409740a2735273217380738471403184a0327087a38493a983a073914390436372a3715371437170313270 box27686_28_gram2328_run0_eq (box27686_28_gram2328_run32_eq)

def box27686_28_gram2328 : Tree 12 := .close 56 0x98b698a3a382967182618621762186b996b8617596718621762161a582737692a62196b861a587a1a621862161a5819397838273a62161a598a392a3a653635292a0a94098409740a2735273217380738471403184a0327087a38493a983a073914390436372a3715371437170313270
private theorem box27686_28_gram2328_checked : box27686_28_gram2328.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2327_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2328_run (by decide +kernel)

private def box27686_28_gram2329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2327_right.bind (run row27686Orientation.signs 24 0x81936352a940984052732173807390436372847140313270974084a787a38493765391436372a3716371537143717031))).map Grid.toRows)
private def box27686_28_gram2329_run0 : Option (Grid 12) := box27686_28_gram2329_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2329_run0_eq : (box27686_28_gram2327_right.bind (run row27686Orientation.signs 24 0x81936352a940984052732173807390436372847140313270974084a787a38493765391436372a3716371537143717031)) = box27686_28_gram2329_run0 := by decide +kernel

private theorem box27686_28_gram2329_run : box27686_28_gram2327_right.bind (run row27686Orientation.signs 24 0x81936352a940984052732173807390436372847140313270974084a787a38493765391436372a3716371537143717031) = box27686_28_gram2329_run0 :=
  box27686_28_gram2329_run0_eq

private def box27686_28_gram2329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2329_run0 0 0 1 10 (124597981196696) false).map Grid.toRows)
private def box27686_28_gram2329_left : Option (Grid 12) := box27686_28_gram2329_leftRows.map Grid.ofRows
private theorem box27686_28_gram2329_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2329_run0 0 0 1 10 (124597981196696) false = box27686_28_gram2329_left := by decide +kernel

private def box27686_28_gram2329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2329_run0 0 0 1 10 (124597981196696) true).map Grid.toRows)
private def box27686_28_gram2329_right : Option (Grid 12) := box27686_28_gram2329_rightRows.map Grid.ofRows
private theorem box27686_28_gram2329_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2329_run0 0 0 1 10 (124597981196696) true = box27686_28_gram2329_right := by decide +kernel

private def box27686_28_gram2330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2329_left.bind (run row27686Orientation.signs 32 0x409898b696a59574978387a184a19571a621862186b996b861a596a381939173a653635253718621a940984061a5a6759174a9839783a27382735273a0738073a65387a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram2330_run0 : Option (Grid 12) := box27686_28_gram2330_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2330_run0_eq : (box27686_28_gram2329_left.bind (run row27686Orientation.signs 32 0x409898b696a59574978387a184a19571a621862186b996b861a596a381939173a653635253718621a940984061a5a6759174a9839783a27382735273a0738073a65387a175a184a154a1a471a371)) = box27686_28_gram2330_run0 := by decide +kernel

private def box27686_28_gram2330_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2330_run0.bind (run row27686Orientation.signs 7 0x409898b696a59574978387a184a1))).map Grid.toRows)
private def box27686_28_gram2330_run32 : Option (Grid 12) := box27686_28_gram2330_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2330_run32_eq : (box27686_28_gram2330_run0.bind (run row27686Orientation.signs 7 0x409898b696a59574978387a184a1)) = box27686_28_gram2330_run32 := by decide +kernel

private theorem box27686_28_gram2330_run : box27686_28_gram2329_left.bind (run row27686Orientation.signs 39 0x409898b696a59574978387a184a19571a621862186b996b861a596a381939173a653635253718621a940984061a5a6759174a9839783a27382735273a0738073a65387a175a184a154a1a471a371) = box27686_28_gram2330_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x409898b696a59574978387a184a19571a621862186b996b861a596a381939173a653635253718621a940984061a5a6759174a9839783a27382735273a0738073a65387a175a184a154a1a471a371 box27686_28_gram2330_run0_eq (box27686_28_gram2330_run32_eq)

def box27686_28_gram2330 : Tree 12 := .close 39 0x409898b696a59574978387a184a19571a621862186b996b861a596a381939173a653635253718621a940984061a5a6759174a9839783a27382735273a0738073a65387a175a184a154a1a471a371
private theorem box27686_28_gram2330_checked : box27686_28_gram2330.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2329_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2330_run (by decide +kernel)

private def box27686_28_gram2331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2329_right.bind (run row27686Orientation.signs 32 0x876287327632768182618621632186b963a996b8617598a3827387a19671a62186217621a940974086b996b861a598a396a381938273a653914390437692635253714031862192a032a0a94043a761a5a67592a3a9839783a27382735273a073a65387a175a182a1a471a371))).map Grid.toRows)
private def box27686_28_gram2331_run0 : Option (Grid 12) := box27686_28_gram2331_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2331_run0_eq : (box27686_28_gram2329_right.bind (run row27686Orientation.signs 32 0x876287327632768182618621632186b963a996b8617598a3827387a19671a62186217621a940974086b996b861a598a396a381938273a653914390437692635253714031862192a032a0a94043a761a5a67592a3a9839783a27382735273a073a65387a175a182a1a471a371)) = box27686_28_gram2331_run0 := by decide +kernel

private def box27686_28_gram2331_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2331_run0.bind (run row27686Orientation.signs 22 0x876287327632768182618621632186b963a996b8617598a3827387a19671a62186217621a940974086b996b8))).map Grid.toRows)
private def box27686_28_gram2331_run32 : Option (Grid 12) := box27686_28_gram2331_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2331_run32_eq : (box27686_28_gram2331_run0.bind (run row27686Orientation.signs 22 0x876287327632768182618621632186b963a996b8617598a3827387a19671a62186217621a940974086b996b8)) = box27686_28_gram2331_run32 := by decide +kernel

private theorem box27686_28_gram2331_run : box27686_28_gram2329_right.bind (run row27686Orientation.signs 54 0x876287327632768182618621632186b963a996b8617598a3827387a19671a62186217621a940974086b996b861a598a396a381938273a653914390437692635253714031862192a032a0a94043a761a5a67592a3a9839783a27382735273a073a65387a175a182a1a471a371) = box27686_28_gram2331_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x876287327632768182618621632186b963a996b8617598a3827387a19671a62186217621a940974086b996b861a598a396a381938273a653914390437692635253714031862192a032a0a94043a761a5a67592a3a9839783a27382735273a073a65387a175a182a1a471a371 box27686_28_gram2331_run0_eq (box27686_28_gram2331_run32_eq)

def box27686_28_gram2331 : Tree 12 := .close 54 0x876287327632768182618621632186b963a996b8617598a3827387a19671a62186217621a940974086b996b861a598a396a381938273a653914390437692635253714031862192a032a0a94043a761a5a67592a3a9839783a27382735273a073a65387a175a182a1a471a371
private theorem box27686_28_gram2331_checked : box27686_28_gram2331.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2329_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2331_run (by decide +kernel)

def box27686_28_gram2329 : Tree 12 := .split 24 0x81936352a940984052732173807390436372847140313270974084a787a38493765391436372a3716371537143717031 1 10 (124597981196696) box27686_28_gram2330 box27686_28_gram2331
private theorem box27686_28_gram2329_checked : box27686_28_gram2329.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2327_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2329_run box27686_28_gram2329_left_eq box27686_28_gram2329_right_eq box27686_28_gram2330_checked box27686_28_gram2331_checked

def box27686_28_gram2327 : Tree 12 := .split 16 0x98408493807397314031984084a787a380a3a073914375a1a471a37143717031 3 7 (62122013767611) box27686_28_gram2328 box27686_28_gram2329
private theorem box27686_28_gram2327_checked : box27686_28_gram2327.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2326_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2327_run box27686_28_gram2327_left_eq box27686_28_gram2327_right_eq box27686_28_gram2328_checked box27686_28_gram2329_checked

private def box27686_28_gram2332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2326_right.bind (run row27686Orientation.signs 17 0x70515031984080735073637253714031327084a743a787a387a175a1a471a3717031))).map Grid.toRows)
private def box27686_28_gram2332_run0 : Option (Grid 12) := box27686_28_gram2332_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2332_run0_eq : (box27686_28_gram2326_right.bind (run row27686Orientation.signs 17 0x70515031984080735073637253714031327084a743a787a387a175a1a471a3717031)) = box27686_28_gram2332_run0 := by decide +kernel

private theorem box27686_28_gram2332_run : box27686_28_gram2326_right.bind (run row27686Orientation.signs 17 0x70515031984080735073637253714031327084a743a787a387a175a1a471a3717031) = box27686_28_gram2332_run0 :=
  box27686_28_gram2332_run0_eq

private def box27686_28_gram2332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2332_run0 0 0 3 7 (62122013767611) false).map Grid.toRows)
private def box27686_28_gram2332_left : Option (Grid 12) := box27686_28_gram2332_leftRows.map Grid.ofRows
private theorem box27686_28_gram2332_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2332_run0 0 0 3 7 (62122013767611) false = box27686_28_gram2332_left := by decide +kernel

private def box27686_28_gram2332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2332_run0 0 0 3 7 (62122013767611) true).map Grid.toRows)
private def box27686_28_gram2332_right : Option (Grid 12) := box27686_28_gram2332_rightRows.map Grid.ofRows
private theorem box27686_28_gram2332_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2332_run0 0 0 3 7 (62122013767611) true = box27686_28_gram2332_right := by decide +kernel

private def box27686_28_gram2333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2332_left.bind (run row27686Orientation.signs 32 0x96b898b6967186217621984086b996b8617581939671847186217621984061a581938273217380737653984387a184719731a62184a03270984061a584939783a27381732173a0738073a6539143904363527051503140313270984084a743a787a35273a3715371437170313270))).map Grid.toRows)
private def box27686_28_gram2333_run0 : Option (Grid 12) := box27686_28_gram2333_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2333_run0_eq : (box27686_28_gram2332_left.bind (run row27686Orientation.signs 32 0x96b898b6967186217621984086b996b8617581939671847186217621984061a581938273217380737653984387a184719731a62184a03270984061a584939783a27381732173a0738073a6539143904363527051503140313270984084a743a787a35273a3715371437170313270)) = box27686_28_gram2333_run0 := by decide +kernel

private def box27686_28_gram2333_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2333_run0.bind (run row27686Orientation.signs 23 0x96b898b6967186217621984086b996b8617581939671847186217621984061a581938273217380737653984387a1))).map Grid.toRows)
private def box27686_28_gram2333_run32 : Option (Grid 12) := box27686_28_gram2333_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2333_run32_eq : (box27686_28_gram2333_run0.bind (run row27686Orientation.signs 23 0x96b898b6967186217621984086b996b8617581939671847186217621984061a581938273217380737653984387a1)) = box27686_28_gram2333_run32 := by decide +kernel

private theorem box27686_28_gram2333_run : box27686_28_gram2332_left.bind (run row27686Orientation.signs 55 0x96b898b6967186217621984086b996b8617581939671847186217621984061a581938273217380737653984387a184719731a62184a03270984061a584939783a27381732173a0738073a6539143904363527051503140313270984084a743a787a35273a3715371437170313270) = box27686_28_gram2333_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x96b898b6967186217621984086b996b8617581939671847186217621984061a581938273217380737653984387a184719731a62184a03270984061a584939783a27381732173a0738073a6539143904363527051503140313270984084a743a787a35273a3715371437170313270 box27686_28_gram2333_run0_eq (box27686_28_gram2333_run32_eq)

def box27686_28_gram2333 : Tree 12 := .close 55 0x96b898b6967186217621984086b996b8617581939671847186217621984061a581938273217380737653984387a184719731a62184a03270984061a584939783a27381732173a0738073a6539143904363527051503140313270984084a743a787a35273a3715371437170313270
private theorem box27686_28_gram2333_checked : box27686_28_gram2333.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2332_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2333_run (by decide +kernel)

private def box27686_28_gram2334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2332_right.bind (run row27686Orientation.signs 32 0x862186b996b898b66175827387a1967186217621984096b861758193827387a1847186217621984061a58193827376539843635287a184719731a62184a061a5849381939783a273527321738073a65391439043635240313270984084a743a787a384935273a0738073a3715371437170313270))).map Grid.toRows)
private def box27686_28_gram2334_run0 : Option (Grid 12) := box27686_28_gram2334_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2334_run0_eq : (box27686_28_gram2332_right.bind (run row27686Orientation.signs 32 0x862186b996b898b66175827387a1967186217621984096b861758193827387a1847186217621984061a58193827376539843635287a184719731a62184a061a5849381939783a273527321738073a65391439043635240313270984084a743a787a384935273a0738073a3715371437170313270)) = box27686_28_gram2334_run0 := by decide +kernel

private def box27686_28_gram2334_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2334_run0.bind (run row27686Orientation.signs 26 0x862186b996b898b66175827387a1967186217621984096b861758193827387a1847186217621984061a581938273765398436352))).map Grid.toRows)
private def box27686_28_gram2334_run32 : Option (Grid 12) := box27686_28_gram2334_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2334_run32_eq : (box27686_28_gram2334_run0.bind (run row27686Orientation.signs 26 0x862186b996b898b66175827387a1967186217621984096b861758193827387a1847186217621984061a581938273765398436352)) = box27686_28_gram2334_run32 := by decide +kernel

private theorem box27686_28_gram2334_run : box27686_28_gram2332_right.bind (run row27686Orientation.signs 58 0x862186b996b898b66175827387a1967186217621984096b861758193827387a1847186217621984061a58193827376539843635287a184719731a62184a061a5849381939783a273527321738073a65391439043635240313270984084a743a787a384935273a0738073a3715371437170313270) = box27686_28_gram2334_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x862186b996b898b66175827387a1967186217621984096b861758193827387a1847186217621984061a58193827376539843635287a184719731a62184a061a5849381939783a273527321738073a65391439043635240313270984084a743a787a384935273a0738073a3715371437170313270 box27686_28_gram2334_run0_eq (box27686_28_gram2334_run32_eq)

def box27686_28_gram2334 : Tree 12 := .close 58 0x862186b996b898b66175827387a1967186217621984096b861758193827387a1847186217621984061a58193827376539843635287a184719731a62184a061a5849381939783a273527321738073a65391439043635240313270984084a743a787a384935273a0738073a3715371437170313270
private theorem box27686_28_gram2334_checked : box27686_28_gram2334.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2332_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2334_run (by decide +kernel)

def box27686_28_gram2332 : Tree 12 := .split 17 0x70515031984080735073637253714031327084a743a787a387a175a1a471a3717031 3 7 (62122013767611) box27686_28_gram2333 box27686_28_gram2334
private theorem box27686_28_gram2332_checked : box27686_28_gram2332.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2326_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2332_run box27686_28_gram2332_left_eq box27686_28_gram2332_right_eq box27686_28_gram2333_checked box27686_28_gram2334_checked

def box27686_28_gram2326 : Tree 12 := .split 3 0x43a7a471a371 1 7 (-62104447762052) box27686_28_gram2327 box27686_28_gram2332
private theorem box27686_28_gram2326_checked : box27686_28_gram2326.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2325_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2326_run box27686_28_gram2326_left_eq box27686_28_gram2326_right_eq box27686_28_gram2327_checked box27686_28_gram2332_checked

private def box27686_28_gram2335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2325_right.bind (run row27686Orientation.signs 1 0x82a1))).map Grid.toRows)
private def box27686_28_gram2335_run0 : Option (Grid 12) := box27686_28_gram2335_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2335_run0_eq : (box27686_28_gram2325_right.bind (run row27686Orientation.signs 1 0x82a1)) = box27686_28_gram2335_run0 := by decide +kernel

private theorem box27686_28_gram2335_run : box27686_28_gram2325_right.bind (run row27686Orientation.signs 1 0x82a1) = box27686_28_gram2335_run0 :=
  box27686_28_gram2335_run0_eq

private def box27686_28_gram2335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2335_run0 0 0 1 7 (-62104447762052) false).map Grid.toRows)
private def box27686_28_gram2335_left : Option (Grid 12) := box27686_28_gram2335_leftRows.map Grid.ofRows
private theorem box27686_28_gram2335_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2335_run0 0 0 1 7 (-62104447762052) false = box27686_28_gram2335_left := by decide +kernel

private def box27686_28_gram2335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2335_run0 0 0 1 7 (-62104447762052) true).map Grid.toRows)
private def box27686_28_gram2335_right : Option (Grid 12) := box27686_28_gram2335_rightRows.map Grid.ofRows
private theorem box27686_28_gram2335_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2335_run0 0 0 1 7 (-62104447762052) true = box27686_28_gram2335_right := by decide +kernel

private def box27686_28_gram2336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2335_left.bind (run row27686Orientation.signs 4 0x75a1a47197317031))).map Grid.toRows)
private def box27686_28_gram2336_run0 : Option (Grid 12) := box27686_28_gram2336_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2336_run0_eq : (box27686_28_gram2335_left.bind (run row27686Orientation.signs 4 0x75a1a47197317031)) = box27686_28_gram2336_run0 := by decide +kernel

private theorem box27686_28_gram2336_run : box27686_28_gram2335_left.bind (run row27686Orientation.signs 4 0x75a1a47197317031) = box27686_28_gram2336_run0 :=
  box27686_28_gram2336_run0_eq

private def box27686_28_gram2336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2336_run0 0 0 3 7 (62122013767611) false).map Grid.toRows)
private def box27686_28_gram2336_left : Option (Grid 12) := box27686_28_gram2336_leftRows.map Grid.ofRows
private theorem box27686_28_gram2336_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2336_run0 0 0 3 7 (62122013767611) false = box27686_28_gram2336_left := by decide +kernel

private def box27686_28_gram2336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2336_run0 0 0 3 7 (62122013767611) true).map Grid.toRows)
private def box27686_28_gram2336_right : Option (Grid 12) := box27686_28_gram2336_rightRows.map Grid.ofRows
private theorem box27686_28_gram2336_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2336_run0 0 0 3 7 (62122013767611) true = box27686_28_gram2336_right := by decide +kernel

private def box27686_28_gram2337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2336_left.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b661a59671a6218621762186b961a581939671a6217621984061a58471a62161a5819376a2a621984061a58471a62184a761a584938193a653635287a1984097408493a27382735273217380739143904340313270984084a743a787a380a3a0736372a371537170313270))).map Grid.toRows)
private def box27686_28_gram2337_run0 : Option (Grid 12) := box27686_28_gram2337_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2337_run0_eq : (box27686_28_gram2336_left.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b661a59671a6218621762186b961a581939671a6217621984061a58471a62161a5819376a2a621984061a58471a62184a761a584938193a653635287a1984097408493a27382735273217380739143904340313270984084a743a787a380a3a0736372a371537170313270)) = box27686_28_gram2337_run0 := by decide +kernel

private def box27686_28_gram2337_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2337_run0.bind (run row27686Orientation.signs 30 0x60828072607276816081826186b996b898b661a59671a6218621762186b961a581939671a6217621984061a58471a62161a5819376a2a621984061a5))).map Grid.toRows)
private def box27686_28_gram2337_run32 : Option (Grid 12) := box27686_28_gram2337_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2337_run32_eq : (box27686_28_gram2337_run0.bind (run row27686Orientation.signs 30 0x60828072607276816081826186b996b898b661a59671a6218621762186b961a581939671a6217621984061a58471a62161a5819376a2a621984061a5)) = box27686_28_gram2337_run32 := by decide +kernel

private theorem box27686_28_gram2337_run : box27686_28_gram2336_left.bind (run row27686Orientation.signs 62 0x60828072607276816081826186b996b898b661a59671a6218621762186b961a581939671a6217621984061a58471a62161a5819376a2a621984061a58471a62184a761a584938193a653635287a1984097408493a27382735273217380739143904340313270984084a743a787a380a3a0736372a371537170313270) = box27686_28_gram2337_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x60828072607276816081826186b996b898b661a59671a6218621762186b961a581939671a6217621984061a58471a62161a5819376a2a621984061a58471a62184a761a584938193a653635287a1984097408493a27382735273217380739143904340313270984084a743a787a380a3a0736372a371537170313270 box27686_28_gram2337_run0_eq (box27686_28_gram2337_run32_eq)

def box27686_28_gram2337 : Tree 12 := .close 62 0x60828072607276816081826186b996b898b661a59671a6218621762186b961a581939671a6217621984061a58471a62161a5819376a2a621984061a58471a62184a761a584938193a653635287a1984097408493a27382735273217380739143904340313270984084a743a787a380a3a0736372a371537170313270
private theorem box27686_28_gram2337_checked : box27686_28_gram2337.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2336_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2337_run (by decide +kernel)

private def box27686_28_gram2338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2336_right.bind (run row27686Orientation.signs 16 0x84718193984080732173914363724031327084a743a787a3a073a37153717031))).map Grid.toRows)
private def box27686_28_gram2338_run0 : Option (Grid 12) := box27686_28_gram2338_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2338_run0_eq : (box27686_28_gram2336_right.bind (run row27686Orientation.signs 16 0x84718193984080732173914363724031327084a743a787a3a073a37153717031)) = box27686_28_gram2338_run0 := by decide +kernel

private theorem box27686_28_gram2338_run : box27686_28_gram2336_right.bind (run row27686Orientation.signs 16 0x84718193984080732173914363724031327084a743a787a3a073a37153717031) = box27686_28_gram2338_run0 :=
  box27686_28_gram2338_run0_eq

private def box27686_28_gram2338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2338_run0 0 0 1 10 (135870877542342) false).map Grid.toRows)
private def box27686_28_gram2338_left : Option (Grid 12) := box27686_28_gram2338_leftRows.map Grid.ofRows
private theorem box27686_28_gram2338_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2338_run0 0 0 1 10 (135870877542342) false = box27686_28_gram2338_left := by decide +kernel

private def box27686_28_gram2338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2338_run0 0 0 1 10 (135870877542342) true).map Grid.toRows)
private def box27686_28_gram2338_right : Option (Grid 12) := box27686_28_gram2338_rightRows.map Grid.ofRows
private theorem box27686_28_gram2338_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2338_run0 0 0 1 10 (135870877542342) true = box27686_28_gram2338_right := by decide +kernel

private def box27686_28_gram2339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2338_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b89675617598a38193978380739843607287a184a19671957186217621a940974061a581938273a6537653984391439043635284715371403143a787a38193a983527375a182a1a471a3719840))).map Grid.toRows)
private def box27686_28_gram2339_run0 : Option (Grid 12) := box27686_28_gram2339_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2339_run0_eq : (box27686_28_gram2338_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b89675617598a38193978380739843607287a184a19671957186217621a940974061a581938273a6537653984391439043635284715371403143a787a38193a983527375a182a1a471a3719840)) = box27686_28_gram2339_run0 := by decide +kernel

private def box27686_28_gram2339_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2339_run0.bind (run row27686Orientation.signs 11 0x70627681608186b996b89675617598a3819397838073))).map Grid.toRows)
private def box27686_28_gram2339_run32 : Option (Grid 12) := box27686_28_gram2339_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2339_run32_eq : (box27686_28_gram2339_run0.bind (run row27686Orientation.signs 11 0x70627681608186b996b89675617598a3819397838073)) = box27686_28_gram2339_run32 := by decide +kernel

private theorem box27686_28_gram2339_run : box27686_28_gram2338_left.bind (run row27686Orientation.signs 43 0x70627681608186b996b89675617598a38193978380739843607287a184a19671957186217621a940974061a581938273a6537653984391439043635284715371403143a787a38193a983527375a182a1a471a3719840) = box27686_28_gram2339_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x70627681608186b996b89675617598a38193978380739843607287a184a19671957186217621a940974061a581938273a6537653984391439043635284715371403143a787a38193a983527375a182a1a471a3719840 box27686_28_gram2339_run0_eq (box27686_28_gram2339_run32_eq)

def box27686_28_gram2339 : Tree 12 := .close 43 0x70627681608186b996b89675617598a38193978380739843607287a184a19671957186217621a940974061a581938273a6537653984391439043635284715371403143a787a38193a983527375a182a1a471a3719840
private theorem box27686_28_gram2339_checked : box27686_28_gram2339.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2338_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2339_run (by decide +kernel)

private def box27686_28_gram2340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2338_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762196b861a57692a621862192a09840974061a592a384938193a27382738073a6539843914390436352847153714031a94043a787a38193527375a182a1a471a3719840))).map Grid.toRows)
private def box27686_28_gram2340_run0 : Option (Grid 12) := box27686_28_gram2340_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2340_run0_eq : (box27686_28_gram2338_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762196b861a57692a621862192a09840974061a592a384938193a27382738073a6539843914390436352847153714031a94043a787a38193527375a182a1a471a3719840)) = box27686_28_gram2340_run0 := by decide +kernel

private def box27686_28_gram2340_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2340_run0.bind (run row27686Orientation.signs 7 0x86b996b898b696718621762196b8))).map Grid.toRows)
private def box27686_28_gram2340_run32 : Option (Grid 12) := box27686_28_gram2340_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2340_run32_eq : (box27686_28_gram2340_run0.bind (run row27686Orientation.signs 7 0x86b996b898b696718621762196b8)) = box27686_28_gram2340_run32 := by decide +kernel

private theorem box27686_28_gram2340_run : box27686_28_gram2338_right.bind (run row27686Orientation.signs 39 0x86b996b898b696718621762196b861a57692a621862192a09840974061a592a384938193a27382738073a6539843914390436352847153714031a94043a787a38193527375a182a1a471a3719840) = box27686_28_gram2340_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x86b996b898b696718621762196b861a57692a621862192a09840974061a592a384938193a27382738073a6539843914390436352847153714031a94043a787a38193527375a182a1a471a3719840 box27686_28_gram2340_run0_eq (box27686_28_gram2340_run32_eq)

def box27686_28_gram2340 : Tree 12 := .close 39 0x86b996b898b696718621762196b861a57692a621862192a09840974061a592a384938193a27382738073a6539843914390436352847153714031a94043a787a38193527375a182a1a471a3719840
private theorem box27686_28_gram2340_checked : box27686_28_gram2340.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2338_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2340_run (by decide +kernel)

def box27686_28_gram2338 : Tree 12 := .split 16 0x84718193984080732173914363724031327084a743a787a3a073a37153717031 1 10 (135870877542342) box27686_28_gram2339 box27686_28_gram2340
private theorem box27686_28_gram2338_checked : box27686_28_gram2338.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2336_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2338_run box27686_28_gram2338_left_eq box27686_28_gram2338_right_eq box27686_28_gram2339_checked box27686_28_gram2340_checked

def box27686_28_gram2336 : Tree 12 := .split 4 0x75a1a47197317031 3 7 (62122013767611) box27686_28_gram2337 box27686_28_gram2338
private theorem box27686_28_gram2336_checked : box27686_28_gram2336.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2335_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2336_run box27686_28_gram2336_left_eq box27686_28_gram2336_right_eq box27686_28_gram2337_checked box27686_28_gram2338_checked

private def box27686_28_gram2341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2335_right.bind (run row27686Orientation.signs 12 0x7051503163725371327043a7507387a175a1a471a3717031))).map Grid.toRows)
private def box27686_28_gram2341_run0 : Option (Grid 12) := box27686_28_gram2341_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2341_run0_eq : (box27686_28_gram2335_right.bind (run row27686Orientation.signs 12 0x7051503163725371327043a7507387a175a1a471a3717031)) = box27686_28_gram2341_run0 := by decide +kernel

private theorem box27686_28_gram2341_run : box27686_28_gram2335_right.bind (run row27686Orientation.signs 12 0x7051503163725371327043a7507387a175a1a471a3717031) = box27686_28_gram2341_run0 :=
  box27686_28_gram2341_run0_eq

private def box27686_28_gram2341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2341_run0 0 0 3 7 (62122013767611) false).map Grid.toRows)
private def box27686_28_gram2341_left : Option (Grid 12) := box27686_28_gram2341_leftRows.map Grid.ofRows
private theorem box27686_28_gram2341_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2341_run0 0 0 3 7 (62122013767611) false = box27686_28_gram2341_left := by decide +kernel

private def box27686_28_gram2341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2341_run0 0 0 3 7 (62122013767611) true).map Grid.toRows)
private def box27686_28_gram2341_right : Option (Grid 12) := box27686_28_gram2341_rightRows.map Grid.ofRows
private theorem box27686_28_gram2341_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2341_run0 0 0 3 7 (62122013767611) true = box27686_28_gram2341_right := by decide +kernel

private def box27686_28_gram2342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2341_left.bind (run row27686Orientation.signs 32 0x86b998b696718261862186b998b6617582618621762186b998b69671826186b998b66175762186b998b66175967186217621984086b984a798b6617587a196718621762186b961758173807387a196717621984084a7617576216175827381732173807382a197317621327061a52173a6537653914390436352705150314031327043a787a35273a3715371437170313270))).map Grid.toRows)
private def box27686_28_gram2342_run0 : Option (Grid 12) := box27686_28_gram2342_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2342_run0_eq : (box27686_28_gram2341_left.bind (run row27686Orientation.signs 32 0x86b998b696718261862186b998b6617582618621762186b998b69671826186b998b66175762186b998b66175967186217621984086b984a798b6617587a196718621762186b961758173807387a196717621984084a7617576216175827381732173807382a197317621327061a52173a6537653914390436352705150314031327043a787a35273a3715371437170313270)) = box27686_28_gram2342_run0 := by decide +kernel

private def box27686_28_gram2342_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2342_run0.bind (run row27686Orientation.signs 32 0x86b998b696718261862186b998b6617582618621762186b998b69671826186b998b66175762186b998b66175967186217621984086b984a798b6617587a196718621762186b961758173807387a196717621))).map Grid.toRows)
private def box27686_28_gram2342_run32 : Option (Grid 12) := box27686_28_gram2342_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2342_run32_eq : (box27686_28_gram2342_run0.bind (run row27686Orientation.signs 32 0x86b998b696718261862186b998b6617582618621762186b998b69671826186b998b66175762186b998b66175967186217621984086b984a798b6617587a196718621762186b961758173807387a196717621)) = box27686_28_gram2342_run32 := by decide +kernel

private def box27686_28_gram2342_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2342_run32.bind (run row27686Orientation.signs 9 0x86b998b696718261862186b998b661758261))).map Grid.toRows)
private def box27686_28_gram2342_run64 : Option (Grid 12) := box27686_28_gram2342_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2342_run64_eq : (box27686_28_gram2342_run32.bind (run row27686Orientation.signs 9 0x86b998b696718261862186b998b661758261)) = box27686_28_gram2342_run64 := by decide +kernel

private theorem box27686_28_gram2342_run : box27686_28_gram2341_left.bind (run row27686Orientation.signs 73 0x86b998b696718261862186b998b6617582618621762186b998b69671826186b998b66175762186b998b66175967186217621984086b984a798b6617587a196718621762186b961758173807387a196717621984084a7617576216175827381732173807382a197317621327061a52173a6537653914390436352705150314031327043a787a35273a3715371437170313270) = box27686_28_gram2342_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x86b998b696718261862186b998b6617582618621762186b998b69671826186b998b66175762186b998b66175967186217621984086b984a798b6617587a196718621762186b961758173807387a196717621984084a7617576216175827381732173807382a197317621327061a52173a6537653914390436352705150314031327043a787a35273a3715371437170313270 box27686_28_gram2342_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x86b998b696718261862186b998b6617582618621762186b998b69671826186b998b66175762186b998b66175967186217621984086b984a798b6617587a196718621762186b961758173807387a196717621 box27686_28_gram2342_run32_eq (box27686_28_gram2342_run64_eq))

private def box27686_28_gram2342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2342_run64 0 0 1 10 (135870877542342) false).map Grid.toRows)
private def box27686_28_gram2342_left : Option (Grid 12) := box27686_28_gram2342_leftRows.map Grid.ofRows
private theorem box27686_28_gram2342_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2342_run64 0 0 1 10 (135870877542342) false = box27686_28_gram2342_left := by decide +kernel

private def box27686_28_gram2342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2342_run64 0 0 1 10 (135870877542342) true).map Grid.toRows)
private def box27686_28_gram2342_right : Option (Grid 12) := box27686_28_gram2342_rightRows.map Grid.ofRows
private theorem box27686_28_gram2342_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2342_run64 0 0 1 10 (135870877542342) true = box27686_28_gram2342_right := by decide +kernel

private def box27686_28_gram2343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2342_left.bind (run row27686Orientation.signs 13 0x86b996b898b696718621984084a7617587a382a3a27375a1a371))).map Grid.toRows)
private def box27686_28_gram2343_run0 : Option (Grid 12) := box27686_28_gram2343_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2343_run0_eq : (box27686_28_gram2342_left.bind (run row27686Orientation.signs 13 0x86b996b898b696718621984084a7617587a382a3a27375a1a371)) = box27686_28_gram2343_run0 := by decide +kernel

private theorem box27686_28_gram2343_run : box27686_28_gram2342_left.bind (run row27686Orientation.signs 13 0x86b996b898b696718621984084a7617587a382a3a27375a1a371) = box27686_28_gram2343_run0 :=
  box27686_28_gram2343_run0_eq

def box27686_28_gram2343 : Tree 12 := .close 13 0x86b996b898b696718621984084a7617587a382a3a27375a1a371
private theorem box27686_28_gram2343_checked : box27686_28_gram2343.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2342_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2343_run (by decide +kernel)

private def box27686_28_gram2344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2342_right.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b898b661a5819382738073914396718261a62186217621984086b984a743a798b6617587a3a2738173807387a175a182a1a471a3718621))).map Grid.toRows)
private def box27686_28_gram2344_run0 : Option (Grid 12) := box27686_28_gram2344_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2344_run0_eq : (box27686_28_gram2342_right.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b898b661a5819382738073914396718261a62186217621984086b984a743a798b6617587a3a2738173807387a175a182a1a471a3718621)) = box27686_28_gram2344_run0 := by decide +kernel

private def box27686_28_gram2344_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2344_run0.bind (run row27686Orientation.signs 4 0x6082807260727681))).map Grid.toRows)
private def box27686_28_gram2344_run32 : Option (Grid 12) := box27686_28_gram2344_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2344_run32_eq : (box27686_28_gram2344_run0.bind (run row27686Orientation.signs 4 0x6082807260727681)) = box27686_28_gram2344_run32 := by decide +kernel

private theorem box27686_28_gram2344_run : box27686_28_gram2342_right.bind (run row27686Orientation.signs 36 0x608280726072768160818261862186b996b898b661a5819382738073914396718261a62186217621984086b984a743a798b6617587a3a2738173807387a175a182a1a471a3718621) = box27686_28_gram2344_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x608280726072768160818261862186b996b898b661a5819382738073914396718261a62186217621984086b984a743a798b6617587a3a2738173807387a175a182a1a471a3718621 box27686_28_gram2344_run0_eq (box27686_28_gram2344_run32_eq)

def box27686_28_gram2344 : Tree 12 := .close 36 0x608280726072768160818261862186b996b898b661a5819382738073914396718261a62186217621984086b984a743a798b6617587a3a2738173807387a175a182a1a471a3718621
private theorem box27686_28_gram2344_checked : box27686_28_gram2344.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2342_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2344_run (by decide +kernel)

def box27686_28_gram2342 : Tree 12 := .split 73 0x86b998b696718261862186b998b6617582618621762186b998b69671826186b998b66175762186b998b66175967186217621984086b984a798b6617587a196718621762186b961758173807387a196717621984084a7617576216175827381732173807382a197317621327061a52173a6537653914390436352705150314031327043a787a35273a3715371437170313270 1 10 (135870877542342) box27686_28_gram2343 box27686_28_gram2344
private theorem box27686_28_gram2342_checked : box27686_28_gram2342.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2341_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2342_run box27686_28_gram2342_left_eq box27686_28_gram2342_right_eq box27686_28_gram2343_checked box27686_28_gram2344_checked

private def box27686_28_gram2345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2341_right.bind (run row27686Orientation.signs 32 0x608280726072768182616031862186b963b996b8b39898b661758621984086b996b884a798b687a19671826186217621984086b984a798b661758193807387a19671826186217621984086b984a798b661758193807387a1967186217621984086b984a761758193807387a19671762198406175819382a19731762184a0984061a5827321738073a6537653914390436352a05150314031327084a743a787a35273a072a3715371437170313270))).map Grid.toRows)
private def box27686_28_gram2345_run0 : Option (Grid 12) := box27686_28_gram2345_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2345_run0_eq : (box27686_28_gram2341_right.bind (run row27686Orientation.signs 32 0x608280726072768182616031862186b963b996b8b39898b661758621984086b996b884a798b687a19671826186217621984086b984a798b661758193807387a19671826186217621984086b984a798b661758193807387a1967186217621984086b984a761758193807387a19671762198406175819382a19731762184a0984061a5827321738073a6537653914390436352a05150314031327084a743a787a35273a072a3715371437170313270)) = box27686_28_gram2345_run0 := by decide +kernel

private def box27686_28_gram2345_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2345_run0.bind (run row27686Orientation.signs 32 0x608280726072768182616031862186b963b996b8b39898b661758621984086b996b884a798b687a19671826186217621984086b984a798b661758193807387a19671826186217621984086b984a798b661758193807387a1967186217621984086b984a761758193807387a19671))).map Grid.toRows)
private def box27686_28_gram2345_run32 : Option (Grid 12) := box27686_28_gram2345_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2345_run32_eq : (box27686_28_gram2345_run0.bind (run row27686Orientation.signs 32 0x608280726072768182616031862186b963b996b8b39898b661758621984086b996b884a798b687a19671826186217621984086b984a798b661758193807387a19671826186217621984086b984a798b661758193807387a1967186217621984086b984a761758193807387a19671)) = box27686_28_gram2345_run32 := by decide +kernel

private def box27686_28_gram2345_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2345_run32.bind (run row27686Orientation.signs 23 0x608280726072768182616031862186b963b996b8b39898b661758621984086b996b884a798b687a1967182618621))).map Grid.toRows)
private def box27686_28_gram2345_run64 : Option (Grid 12) := box27686_28_gram2345_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2345_run64_eq : (box27686_28_gram2345_run32.bind (run row27686Orientation.signs 23 0x608280726072768182616031862186b963b996b8b39898b661758621984086b996b884a798b687a1967182618621)) = box27686_28_gram2345_run64 := by decide +kernel

private theorem box27686_28_gram2345_run : box27686_28_gram2341_right.bind (run row27686Orientation.signs 87 0x608280726072768182616031862186b963b996b8b39898b661758621984086b996b884a798b687a19671826186217621984086b984a798b661758193807387a19671826186217621984086b984a798b661758193807387a1967186217621984086b984a761758193807387a19671762198406175819382a19731762184a0984061a5827321738073a6537653914390436352a05150314031327084a743a787a35273a072a3715371437170313270) = box27686_28_gram2345_run64 :=
  run_from_eq row27686Orientation.signs 32 55 0x608280726072768182616031862186b963b996b8b39898b661758621984086b996b884a798b687a19671826186217621984086b984a798b661758193807387a19671826186217621984086b984a798b661758193807387a1967186217621984086b984a761758193807387a19671762198406175819382a19731762184a0984061a5827321738073a6537653914390436352a05150314031327084a743a787a35273a072a3715371437170313270 box27686_28_gram2345_run0_eq (run_from_eq row27686Orientation.signs 32 23 0x608280726072768182616031862186b963b996b8b39898b661758621984086b996b884a798b687a19671826186217621984086b984a798b661758193807387a19671826186217621984086b984a798b661758193807387a1967186217621984086b984a761758193807387a19671 box27686_28_gram2345_run32_eq (box27686_28_gram2345_run64_eq))

def box27686_28_gram2345 : Tree 12 := .close 87 0x608280726072768182616031862186b963b996b8b39898b661758621984086b996b884a798b687a19671826186217621984086b984a798b661758193807387a19671826186217621984086b984a798b661758193807387a1967186217621984086b984a761758193807387a19671762198406175819382a19731762184a0984061a5827321738073a6537653914390436352a05150314031327084a743a787a35273a072a3715371437170313270
private theorem box27686_28_gram2345_checked : box27686_28_gram2345.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2341_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2345_run (by decide +kernel)

def box27686_28_gram2341 : Tree 12 := .split 12 0x7051503163725371327043a7507387a175a1a471a3717031 3 7 (62122013767611) box27686_28_gram2342 box27686_28_gram2345
private theorem box27686_28_gram2341_checked : box27686_28_gram2341.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2335_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2341_run box27686_28_gram2341_left_eq box27686_28_gram2341_right_eq box27686_28_gram2342_checked box27686_28_gram2345_checked

def box27686_28_gram2335 : Tree 12 := .split 1 0x82a1 1 7 (-62104447762052) box27686_28_gram2336 box27686_28_gram2341
private theorem box27686_28_gram2335_checked : box27686_28_gram2335.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2325_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2335_run box27686_28_gram2335_left_eq box27686_28_gram2335_right_eq box27686_28_gram2336_checked box27686_28_gram2341_checked

def box27686_28_gram2325 : Tree 12 := .split 3 0x923032707031 1 10 (130234429369519) box27686_28_gram2326 box27686_28_gram2335
theorem box27686_28_gram2325_checked : box27686_28_gram2325.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2305_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2325_run box27686_28_gram2325_left_eq box27686_28_gram2325_right_eq box27686_28_gram2326_checked box27686_28_gram2335_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
