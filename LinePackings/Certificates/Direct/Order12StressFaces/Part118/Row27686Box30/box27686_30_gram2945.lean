module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_30_gram2945_run : box27686_30_gram2929_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2929_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2929_right

private def box27686_30_gram2945_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2929_right 0 0 1 7 (-62734214503372) false).map Grid.toRows)
private def box27686_30_gram2945_left : Option (Grid 12) := box27686_30_gram2945_leftRows.map Grid.ofRows
private theorem box27686_30_gram2945_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2929_right 0 0 1 7 (-62734214503372) false = box27686_30_gram2945_left := by decide +kernel

private def box27686_30_gram2945_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2929_right 0 0 1 7 (-62734214503372) true).map Grid.toRows)
private def box27686_30_gram2945_right : Option (Grid 12) := box27686_30_gram2945_rightRows.map Grid.ofRows
private theorem box27686_30_gram2945_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2929_right 0 0 1 7 (-62734214503372) true = box27686_30_gram2945_right := by decide +kernel

private def box27686_30_gram2946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2945_left.bind (run row27686Orientation.signs 17 0x7653637276536372765363727653637232705371a0517051507375a1a47132717031))).map Grid.toRows)
private def box27686_30_gram2946_run0 : Option (Grid 12) := box27686_30_gram2946_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2946_run0_eq : (box27686_30_gram2945_left.bind (run row27686Orientation.signs 17 0x7653637276536372765363727653637232705371a0517051507375a1a47132717031)) = box27686_30_gram2946_run0 := by decide +kernel

private theorem box27686_30_gram2946_run : box27686_30_gram2945_left.bind (run row27686Orientation.signs 17 0x7653637276536372765363727653637232705371a0517051507375a1a47132717031) = box27686_30_gram2946_run0 :=
  box27686_30_gram2946_run0_eq

private def box27686_30_gram2946_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2946_run0 0 0 3 7 (86332350202833) false).map Grid.toRows)
private def box27686_30_gram2946_left : Option (Grid 12) := box27686_30_gram2946_leftRows.map Grid.ofRows
private theorem box27686_30_gram2946_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2946_run0 0 0 3 7 (86332350202833) false = box27686_30_gram2946_left := by decide +kernel

private def box27686_30_gram2946_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2946_run0 0 0 3 7 (86332350202833) true).map Grid.toRows)
private def box27686_30_gram2946_right : Option (Grid 12) := box27686_30_gram2946_rightRows.map Grid.ofRows
private theorem box27686_30_gram2946_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2946_run0 0 0 3 7 (86332350202833) true = box27686_30_gram2946_right := by decide +kernel

private def box27686_30_gram2947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2946_left.bind (run row27686Orientation.signs 15 0x81939840217380739143904350314031327084a743a787a3a37153717031))).map Grid.toRows)
private def box27686_30_gram2947_run0 : Option (Grid 12) := box27686_30_gram2947_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2947_run0_eq : (box27686_30_gram2946_left.bind (run row27686Orientation.signs 15 0x81939840217380739143904350314031327084a743a787a3a37153717031)) = box27686_30_gram2947_run0 := by decide +kernel

private theorem box27686_30_gram2947_run : box27686_30_gram2946_left.bind (run row27686Orientation.signs 15 0x81939840217380739143904350314031327084a743a787a3a37153717031) = box27686_30_gram2947_run0 :=
  box27686_30_gram2947_run0_eq

private def box27686_30_gram2947_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2947_run0 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram2947_left : Option (Grid 12) := box27686_30_gram2947_leftRows.map Grid.ofRows
private theorem box27686_30_gram2947_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2947_run0 0 0 1 10 (136536296550634) false = box27686_30_gram2947_left := by decide +kernel

private def box27686_30_gram2947_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2947_run0 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram2947_right : Option (Grid 12) := box27686_30_gram2947_rightRows.map Grid.ofRows
private theorem box27686_30_gram2947_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2947_run0 0 0 1 10 (136536296550634) true = box27686_30_gram2947_right := by decide +kernel

private def box27686_30_gram2948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2947_left.bind (run row27686Orientation.signs 32 0x218661a52165a68261828261a621862186b996b89675617597838273984387a1957197418621762184a061a58193a653765391436352537121a0984043a7a27382735273807387a175a182a1a471a371a051))).map Grid.toRows)
private def box27686_30_gram2948_run0 : Option (Grid 12) := box27686_30_gram2948_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2948_run0_eq : (box27686_30_gram2947_left.bind (run row27686Orientation.signs 32 0x218661a52165a68261828261a621862186b996b89675617597838273984387a1957197418621762184a061a58193a653765391436352537121a0984043a7a27382735273807387a175a182a1a471a371a051)) = box27686_30_gram2948_run0 := by decide +kernel

private def box27686_30_gram2948_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2948_run0.bind (run row27686Orientation.signs 9 0x218661a52165a68261828261a621862186b9))).map Grid.toRows)
private def box27686_30_gram2948_run32 : Option (Grid 12) := box27686_30_gram2948_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2948_run32_eq : (box27686_30_gram2948_run0.bind (run row27686Orientation.signs 9 0x218661a52165a68261828261a621862186b9)) = box27686_30_gram2948_run32 := by decide +kernel

private theorem box27686_30_gram2948_run : box27686_30_gram2947_left.bind (run row27686Orientation.signs 41 0x218661a52165a68261828261a621862186b996b89675617597838273984387a1957197418621762184a061a58193a653765391436352537121a0984043a7a27382735273807387a175a182a1a471a371a051) = box27686_30_gram2948_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x218661a52165a68261828261a621862186b996b89675617597838273984387a1957197418621762184a061a58193a653765391436352537121a0984043a7a27382735273807387a175a182a1a471a371a051 box27686_30_gram2948_run0_eq (box27686_30_gram2948_run32_eq)

def box27686_30_gram2948 : Tree 12 := .close 41 0x218661a52165a68261828261a621862186b996b89675617597838273984387a1957197418621762184a061a58193a653765391436352537121a0984043a7a27382735273807387a175a182a1a471a371a051
private theorem box27686_30_gram2948_checked : box27686_30_gram2948.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2947_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2948_run (by decide +kernel)

private def box27686_30_gram2949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2947_right.bind (run row27686Orientation.signs 32 0x409898b6967598438621762184a021a086b99675617582738073984387a19571a05197415031762184a03270974061a5849381938073a65376539143904363525371705121a043a787a3a2735273a07375a182a1a471a371a051))).map Grid.toRows)
private def box27686_30_gram2949_run0 : Option (Grid 12) := box27686_30_gram2949_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2949_run0_eq : (box27686_30_gram2947_right.bind (run row27686Orientation.signs 32 0x409898b6967598438621762184a021a086b99675617582738073984387a19571a05197415031762184a03270974061a5849381938073a65376539143904363525371705121a043a787a3a2735273a07375a182a1a471a371a051)) = box27686_30_gram2949_run0 := by decide +kernel

private def box27686_30_gram2949_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2949_run0.bind (run row27686Orientation.signs 13 0x409898b6967598438621762184a021a086b99675617582738073))).map Grid.toRows)
private def box27686_30_gram2949_run32 : Option (Grid 12) := box27686_30_gram2949_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2949_run32_eq : (box27686_30_gram2949_run0.bind (run row27686Orientation.signs 13 0x409898b6967598438621762184a021a086b99675617582738073)) = box27686_30_gram2949_run32 := by decide +kernel

private theorem box27686_30_gram2949_run : box27686_30_gram2947_right.bind (run row27686Orientation.signs 45 0x409898b6967598438621762184a021a086b99675617582738073984387a19571a05197415031762184a03270974061a5849381938073a65376539143904363525371705121a043a787a3a2735273a07375a182a1a471a371a051) = box27686_30_gram2949_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x409898b6967598438621762184a021a086b99675617582738073984387a19571a05197415031762184a03270974061a5849381938073a65376539143904363525371705121a043a787a3a2735273a07375a182a1a471a371a051 box27686_30_gram2949_run0_eq (box27686_30_gram2949_run32_eq)

def box27686_30_gram2949 : Tree 12 := .close 45 0x409898b6967598438621762184a021a086b99675617582738073984387a19571a05197415031762184a03270974061a5849381938073a65376539143904363525371705121a043a787a3a2735273a07375a182a1a471a371a051
private theorem box27686_30_gram2949_checked : box27686_30_gram2949.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2947_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2949_run (by decide +kernel)

def box27686_30_gram2947 : Tree 12 := .split 15 0x81939840217380739143904350314031327084a743a787a3a37153717031 1 10 (136536296550634) box27686_30_gram2948 box27686_30_gram2949
private theorem box27686_30_gram2947_checked : box27686_30_gram2947.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2946_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2947_run box27686_30_gram2947_left_eq box27686_30_gram2947_right_eq box27686_30_gram2948_checked box27686_30_gram2949_checked

private def box27686_30_gram2950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2946_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375862186b996b898b661a5a67196718621762186b996b86175967197418621762186b9967561758193984395439143762143a76175849376329571a451974198a084a082a0a940213084a7a2738073765391436352615254314031327043a787a352732173a07363725471a3716371537132717051753170313270))).map Grid.toRows)
private def box27686_30_gram2950_run0 : Option (Grid 12) := box27686_30_gram2950_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2950_run0_eq : (box27686_30_gram2946_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375862186b996b898b661a5a67196718621762186b996b86175967197418621762186b9967561758193984395439143762143a76175849376329571a451974198a084a082a0a940213084a7a2738073765391436352615254314031327043a787a352732173a07363725471a3716371537132717051753170313270)) = box27686_30_gram2950_run0 := by decide +kernel

private def box27686_30_gram2950_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2950_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375862186b996b898b661a5a67196718621762186b996b86175967197418621762186b9967561758193984395439143762143a76175849376329571))).map Grid.toRows)
private def box27686_30_gram2950_run32 : Option (Grid 12) := box27686_30_gram2950_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2950_run32_eq : (box27686_30_gram2950_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375862186b996b898b661a5a67196718621762186b996b86175967197418621762186b9967561758193984395439143762143a76175849376329571)) = box27686_30_gram2950_run32 := by decide +kernel

private def box27686_30_gram2950_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2950_run32.bind (run row27686Orientation.signs 2 0x63b996b8))).map Grid.toRows)
private def box27686_30_gram2950_run64 : Option (Grid 12) := box27686_30_gram2950_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2950_run64_eq : (box27686_30_gram2950_run32.bind (run row27686Orientation.signs 2 0x63b996b8)) = box27686_30_gram2950_run64 := by decide +kernel

private theorem box27686_30_gram2950_run : box27686_30_gram2946_right.bind (run row27686Orientation.signs 66 0x63b996b8b39898b66375862186b996b898b661a5a67196718621762186b996b86175967197418621762186b9967561758193984395439143762143a76175849376329571a451974198a084a082a0a940213084a7a2738073765391436352615254314031327043a787a352732173a07363725471a3716371537132717051753170313270) = box27686_30_gram2950_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x63b996b8b39898b66375862186b996b898b661a5a67196718621762186b996b86175967197418621762186b9967561758193984395439143762143a76175849376329571a451974198a084a082a0a940213084a7a2738073765391436352615254314031327043a787a352732173a07363725471a3716371537132717051753170313270 box27686_30_gram2950_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x63b996b8b39898b66375862186b996b898b661a5a67196718621762186b996b86175967197418621762186b9967561758193984395439143762143a76175849376329571 box27686_30_gram2950_run32_eq (box27686_30_gram2950_run64_eq))

def box27686_30_gram2950 : Tree 12 := .close 66 0x63b996b8b39898b66375862186b996b898b661a5a67196718621762186b996b86175967197418621762186b9967561758193984395439143762143a76175849376329571a451974198a084a082a0a940213084a7a2738073765391436352615254314031327043a787a352732173a07363725471a3716371537132717051753170313270
private theorem box27686_30_gram2950_checked : box27686_30_gram2950.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2946_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2950_run (by decide +kernel)

def box27686_30_gram2946 : Tree 12 := .split 17 0x7653637276536372765363727653637232705371a0517051507375a1a47132717031 3 7 (86332350202833) box27686_30_gram2947 box27686_30_gram2950
private theorem box27686_30_gram2946_checked : box27686_30_gram2946.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2945_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2946_run box27686_30_gram2946_left_eq box27686_30_gram2946_right_eq box27686_30_gram2947_checked box27686_30_gram2950_checked

private def box27686_30_gram2951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2945_right.bind (run row27686Orientation.signs 3 0x75a1a4717031))).map Grid.toRows)
private def box27686_30_gram2951_run0 : Option (Grid 12) := box27686_30_gram2951_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2951_run0_eq : (box27686_30_gram2945_right.bind (run row27686Orientation.signs 3 0x75a1a4717031)) = box27686_30_gram2951_run0 := by decide +kernel

private theorem box27686_30_gram2951_run : box27686_30_gram2945_right.bind (run row27686Orientation.signs 3 0x75a1a4717031) = box27686_30_gram2951_run0 :=
  box27686_30_gram2951_run0_eq

private def box27686_30_gram2951_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2951_run0 0 0 3 7 (86332350202833) false).map Grid.toRows)
private def box27686_30_gram2951_left : Option (Grid 12) := box27686_30_gram2951_leftRows.map Grid.ofRows
private theorem box27686_30_gram2951_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2951_run0 0 0 3 7 (86332350202833) false = box27686_30_gram2951_left := by decide +kernel

private def box27686_30_gram2951_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2951_run0 0 0 3 7 (86332350202833) true).map Grid.toRows)
private def box27686_30_gram2951_right : Option (Grid 12) := box27686_30_gram2951_rightRows.map Grid.ofRows
private theorem box27686_30_gram2951_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2951_run0 0 0 3 7 (86332350202833) true = box27686_30_gram2951_right := by decide +kernel

private def box27686_30_gram2952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2951_left.bind (run row27686Orientation.signs 21 0x819398406352527321738073914363724031327084a743a732a787a376536372a072a371537170313270))).map Grid.toRows)
private def box27686_30_gram2952_run0 : Option (Grid 12) := box27686_30_gram2952_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2952_run0_eq : (box27686_30_gram2951_left.bind (run row27686Orientation.signs 21 0x819398406352527321738073914363724031327084a743a732a787a376536372a072a371537170313270)) = box27686_30_gram2952_run0 := by decide +kernel

private theorem box27686_30_gram2952_run : box27686_30_gram2951_left.bind (run row27686Orientation.signs 21 0x819398406352527321738073914363724031327084a743a732a787a376536372a072a371537170313270) = box27686_30_gram2952_run0 :=
  box27686_30_gram2952_run0_eq

private def box27686_30_gram2952_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2952_run0 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram2952_left : Option (Grid 12) := box27686_30_gram2952_leftRows.map Grid.ofRows
private theorem box27686_30_gram2952_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2952_run0 0 0 1 10 (136536296550634) false = box27686_30_gram2952_left := by decide +kernel

private def box27686_30_gram2952_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2952_run0 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram2952_right : Option (Grid 12) := box27686_30_gram2952_rightRows.map Grid.ofRows
private theorem box27686_30_gram2952_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2952_run0 0 0 1 10 (136536296550634) true = box27686_30_gram2952_right := by decide +kernel

private def box27686_30_gram2953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2952_left.bind (run row27686Orientation.signs 31 0x86b996b898b696718621762186b9967561759843957184719731762161a58493819382739143a621984084a743a761a587a3a273a653765375a1a471a371))).map Grid.toRows)
private def box27686_30_gram2953_run0 : Option (Grid 12) := box27686_30_gram2953_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2953_run0_eq : (box27686_30_gram2952_left.bind (run row27686Orientation.signs 31 0x86b996b898b696718621762186b9967561759843957184719731762161a58493819382739143a621984084a743a761a587a3a273a653765375a1a471a371)) = box27686_30_gram2953_run0 := by decide +kernel

private theorem box27686_30_gram2953_run : box27686_30_gram2952_left.bind (run row27686Orientation.signs 31 0x86b996b898b696718621762186b9967561759843957184719731762161a58493819382739143a621984084a743a761a587a3a273a653765375a1a471a371) = box27686_30_gram2953_run0 :=
  box27686_30_gram2953_run0_eq

def box27686_30_gram2953 : Tree 12 := .close 31 0x86b996b898b696718621762186b9967561759843957184719731762161a58493819382739143a621984084a743a761a587a3a273a653765375a1a471a371
private theorem box27686_30_gram2953_checked : box27686_30_gram2953.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2952_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2953_run (by decide +kernel)

private def box27686_30_gram2954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2952_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b66175967186217621984086b9967561758193957184719731762184a09840974061a58193827380737653914390434031a6219840213084a743a732a761a587a3a273a073a65387a175a182a1a471a371))).map Grid.toRows)
private def box27686_30_gram2954_run0 : Option (Grid 12) := box27686_30_gram2954_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2954_run0_eq : (box27686_30_gram2952_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b66175967186217621984086b9967561758193957184719731762184a09840974061a58193827380737653914390434031a6219840213084a743a732a761a587a3a273a073a65387a175a182a1a471a371)) = box27686_30_gram2954_run0 := by decide +kernel

private def box27686_30_gram2954_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2954_run0.bind (run row27686Orientation.signs 14 0x81628132826186b996b898b66175967186217621984086b996756175))).map Grid.toRows)
private def box27686_30_gram2954_run32 : Option (Grid 12) := box27686_30_gram2954_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2954_run32_eq : (box27686_30_gram2954_run0.bind (run row27686Orientation.signs 14 0x81628132826186b996b898b66175967186217621984086b996756175)) = box27686_30_gram2954_run32 := by decide +kernel

private theorem box27686_30_gram2954_run : box27686_30_gram2952_right.bind (run row27686Orientation.signs 46 0x81628132826186b996b898b66175967186217621984086b9967561758193957184719731762184a09840974061a58193827380737653914390434031a6219840213084a743a732a761a587a3a273a073a65387a175a182a1a471a371) = box27686_30_gram2954_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x81628132826186b996b898b66175967186217621984086b9967561758193957184719731762184a09840974061a58193827380737653914390434031a6219840213084a743a732a761a587a3a273a073a65387a175a182a1a471a371 box27686_30_gram2954_run0_eq (box27686_30_gram2954_run32_eq)

def box27686_30_gram2954 : Tree 12 := .close 46 0x81628132826186b996b898b66175967186217621984086b9967561758193957184719731762184a09840974061a58193827380737653914390434031a6219840213084a743a732a761a587a3a273a073a65387a175a182a1a471a371
private theorem box27686_30_gram2954_checked : box27686_30_gram2954.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2952_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2954_run (by decide +kernel)

def box27686_30_gram2952 : Tree 12 := .split 21 0x819398406352527321738073914363724031327084a743a732a787a376536372a072a371537170313270 1 10 (136536296550634) box27686_30_gram2953 box27686_30_gram2954
private theorem box27686_30_gram2952_checked : box27686_30_gram2952.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2951_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2952_run box27686_30_gram2952_left_eq box27686_30_gram2952_right_eq box27686_30_gram2953_checked box27686_30_gram2954_checked

private def box27686_30_gram2955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2951_right.bind (run row27686Orientation.signs 21 0x76536352213052738073914363724031327043a732a787a3a07376536372a072a3715371973170313270))).map Grid.toRows)
private def box27686_30_gram2955_run0 : Option (Grid 12) := box27686_30_gram2955_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2955_run0_eq : (box27686_30_gram2951_right.bind (run row27686Orientation.signs 21 0x76536352213052738073914363724031327043a732a787a3a07376536372a072a3715371973170313270)) = box27686_30_gram2955_run0 := by decide +kernel

private theorem box27686_30_gram2955_run : box27686_30_gram2951_right.bind (run row27686Orientation.signs 21 0x76536352213052738073914363724031327043a732a787a3a07376536372a072a3715371973170313270) = box27686_30_gram2955_run0 :=
  box27686_30_gram2955_run0_eq

private def box27686_30_gram2955_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2955_run0 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram2955_left : Option (Grid 12) := box27686_30_gram2955_leftRows.map Grid.ofRows
private theorem box27686_30_gram2955_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2955_run0 0 0 1 10 (136536296550634) false = box27686_30_gram2955_left := by decide +kernel

private def box27686_30_gram2955_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2955_run0 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram2955_right : Option (Grid 12) := box27686_30_gram2955_rightRows.map Grid.ofRows
private theorem box27686_30_gram2955_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2955_run0 0 0 1 10 (136536296550634) true = box27686_30_gram2955_right := by decide +kernel

private def box27686_30_gram2956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2955_left.bind (run row27686Orientation.signs 32 0x826186b996b898b6967561759843957197318621762198a084a0a94097406175819382738073954391439043957153717621984084a743a761a587a3a653765375a154a182a1a471a371))).map Grid.toRows)
private def box27686_30_gram2956_run0 : Option (Grid 12) := box27686_30_gram2956_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2956_run0_eq : (box27686_30_gram2955_left.bind (run row27686Orientation.signs 32 0x826186b996b898b6967561759843957197318621762198a084a0a94097406175819382738073954391439043957153717621984084a743a761a587a3a653765375a154a182a1a471a371)) = box27686_30_gram2956_run0 := by decide +kernel

private def box27686_30_gram2956_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2956_run0.bind (run row27686Orientation.signs 5 0x826186b996b898b69675))).map Grid.toRows)
private def box27686_30_gram2956_run32 : Option (Grid 12) := box27686_30_gram2956_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2956_run32_eq : (box27686_30_gram2956_run0.bind (run row27686Orientation.signs 5 0x826186b996b898b69675)) = box27686_30_gram2956_run32 := by decide +kernel

private theorem box27686_30_gram2956_run : box27686_30_gram2955_left.bind (run row27686Orientation.signs 37 0x826186b996b898b6967561759843957197318621762198a084a0a94097406175819382738073954391439043957153717621984084a743a761a587a3a653765375a154a182a1a471a371) = box27686_30_gram2956_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x826186b996b898b6967561759843957197318621762198a084a0a94097406175819382738073954391439043957153717621984084a743a761a587a3a653765375a154a182a1a471a371 box27686_30_gram2956_run0_eq (box27686_30_gram2956_run32_eq)

def box27686_30_gram2956 : Tree 12 := .close 37 0x826186b996b898b6967561759843957197318621762198a084a0a94097406175819382738073954391439043957153717621984084a743a761a587a3a653765375a154a182a1a471a371
private theorem box27686_30_gram2956_checked : box27686_30_gram2956.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2955_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2956_run (by decide +kernel)

private def box27686_30_gram2957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2955_right.bind (run row27686Orientation.signs 32 0x96b898b696718621984086b996b898b69675617597318621762184a09840617581938273807395439143957176219840213084a743a732a761a587a3a65375a154a182a1a471a371))).map Grid.toRows)
private def box27686_30_gram2957_run0 : Option (Grid 12) := box27686_30_gram2957_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2957_run0_eq : (box27686_30_gram2955_right.bind (run row27686Orientation.signs 32 0x96b898b696718621984086b996b898b69675617597318621762184a09840617581938273807395439143957176219840213084a743a732a761a587a3a65375a154a182a1a471a371)) = box27686_30_gram2957_run0 := by decide +kernel

private def box27686_30_gram2957_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2957_run0.bind (run row27686Orientation.signs 4 0x96b898b696718621))).map Grid.toRows)
private def box27686_30_gram2957_run32 : Option (Grid 12) := box27686_30_gram2957_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2957_run32_eq : (box27686_30_gram2957_run0.bind (run row27686Orientation.signs 4 0x96b898b696718621)) = box27686_30_gram2957_run32 := by decide +kernel

private theorem box27686_30_gram2957_run : box27686_30_gram2955_right.bind (run row27686Orientation.signs 36 0x96b898b696718621984086b996b898b69675617597318621762184a09840617581938273807395439143957176219840213084a743a732a761a587a3a65375a154a182a1a471a371) = box27686_30_gram2957_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x96b898b696718621984086b996b898b69675617597318621762184a09840617581938273807395439143957176219840213084a743a732a761a587a3a65375a154a182a1a471a371 box27686_30_gram2957_run0_eq (box27686_30_gram2957_run32_eq)

def box27686_30_gram2957 : Tree 12 := .close 36 0x96b898b696718621984086b996b898b69675617597318621762184a09840617581938273807395439143957176219840213084a743a732a761a587a3a65375a154a182a1a471a371
private theorem box27686_30_gram2957_checked : box27686_30_gram2957.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2955_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2957_run (by decide +kernel)

def box27686_30_gram2955 : Tree 12 := .split 21 0x76536352213052738073914363724031327043a732a787a3a07376536372a072a3715371973170313270 1 10 (136536296550634) box27686_30_gram2956 box27686_30_gram2957
private theorem box27686_30_gram2955_checked : box27686_30_gram2955.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2951_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2955_run box27686_30_gram2955_left_eq box27686_30_gram2955_right_eq box27686_30_gram2956_checked box27686_30_gram2957_checked

def box27686_30_gram2951 : Tree 12 := .split 3 0x75a1a4717031 3 7 (86332350202833) box27686_30_gram2952 box27686_30_gram2955
private theorem box27686_30_gram2951_checked : box27686_30_gram2951.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2945_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2951_run box27686_30_gram2951_left_eq box27686_30_gram2951_right_eq box27686_30_gram2952_checked box27686_30_gram2955_checked

def box27686_30_gram2945 : Tree 12 := .split 0 0x0 1 7 (-62734214503372) box27686_30_gram2946 box27686_30_gram2951
theorem box27686_30_gram2945_checked : box27686_30_gram2945.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2929_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2945_run box27686_30_gram2945_left_eq box27686_30_gram2945_right_eq box27686_30_gram2946_checked box27686_30_gram2951_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
