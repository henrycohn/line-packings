module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram1478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1472_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_25_gram1478_run0 : Option (Grid 12) := box27686_25_gram1478_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1478_run0_eq : (box27686_25_gram1472_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_25_gram1478_run0 := by decide +kernel

private theorem box27686_25_gram1478_run : box27686_25_gram1472_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_25_gram1478_run0 :=
  box27686_25_gram1478_run0_eq

private def box27686_25_gram1478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1478_run0 0 0 1 10 (83839848594065) false).map Grid.toRows)
private def box27686_25_gram1478_left : Option (Grid 12) := box27686_25_gram1478_leftRows.map Grid.ofRows
private theorem box27686_25_gram1478_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1478_run0 0 0 1 10 (83839848594065) false = box27686_25_gram1478_left := by decide +kernel

private def box27686_25_gram1478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1478_run0 0 0 1 10 (83839848594065) true).map Grid.toRows)
private def box27686_25_gram1478_right : Option (Grid 12) := box27686_25_gram1478_rightRows.map Grid.ofRows
private theorem box27686_25_gram1478_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1478_run0 0 0 1 10 (83839848594065) true = box27686_25_gram1478_right := by decide +kernel

private def box27686_25_gram1479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1478_left.bind (run row27686Orientation.signs 8 0x765363727653637276536372537175a1))).map Grid.toRows)
private def box27686_25_gram1479_run0 : Option (Grid 12) := box27686_25_gram1479_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1479_run0_eq : (box27686_25_gram1478_left.bind (run row27686Orientation.signs 8 0x765363727653637276536372537175a1)) = box27686_25_gram1479_run0 := by decide +kernel

private theorem box27686_25_gram1479_run : box27686_25_gram1478_left.bind (run row27686Orientation.signs 8 0x765363727653637276536372537175a1) = box27686_25_gram1479_run0 :=
  box27686_25_gram1479_run0_eq

private def box27686_25_gram1479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1479_run0 0 0 3 7 (96427529165306) false).map Grid.toRows)
private def box27686_25_gram1479_left : Option (Grid 12) := box27686_25_gram1479_leftRows.map Grid.ofRows
private theorem box27686_25_gram1479_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1479_run0 0 0 3 7 (96427529165306) false = box27686_25_gram1479_left := by decide +kernel

private def box27686_25_gram1479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1479_run0 0 0 3 7 (96427529165306) true).map Grid.toRows)
private def box27686_25_gram1479_right : Option (Grid 12) := box27686_25_gram1479_rightRows.map Grid.ofRows
private theorem box27686_25_gram1479_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1479_run0 0 0 3 7 (96427529165306) true = box27686_25_gram1479_right := by decide +kernel

private def box27686_25_gram1480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1479_left.bind (run row27686Orientation.signs 10 0x6372527376536372327076536372537170313270))).map Grid.toRows)
private def box27686_25_gram1480_run0 : Option (Grid 12) := box27686_25_gram1480_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1480_run0_eq : (box27686_25_gram1479_left.bind (run row27686Orientation.signs 10 0x6372527376536372327076536372537170313270)) = box27686_25_gram1480_run0 := by decide +kernel

private theorem box27686_25_gram1480_run : box27686_25_gram1479_left.bind (run row27686Orientation.signs 10 0x6372527376536372327076536372537170313270) = box27686_25_gram1480_run0 :=
  box27686_25_gram1480_run0_eq

private def box27686_25_gram1480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1480_run0 0 0 1 7 (-32805470775377) false).map Grid.toRows)
private def box27686_25_gram1480_left : Option (Grid 12) := box27686_25_gram1480_leftRows.map Grid.ofRows
private theorem box27686_25_gram1480_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1480_run0 0 0 1 7 (-32805470775377) false = box27686_25_gram1480_left := by decide +kernel

private def box27686_25_gram1480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1480_run0 0 0 1 7 (-32805470775377) true).map Grid.toRows)
private def box27686_25_gram1480_right : Option (Grid 12) := box27686_25_gram1480_rightRows.map Grid.ofRows
private theorem box27686_25_gram1480_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1480_run0 0 0 1 7 (-32805470775377) true = box27686_25_gram1480_right := by decide +kernel

private def box27686_25_gram1481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1480_left.bind (run row27686Orientation.signs 32 0x409898b69675978380739753984387a1867195414031762184a096b861758193867361732173984391436352763284a15471637153714371405184a0849063703270983043a76175a0738073507376536072635287a175a1a4715471a3717031))).map Grid.toRows)
private def box27686_25_gram1481_run0 : Option (Grid 12) := box27686_25_gram1481_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1481_run0_eq : (box27686_25_gram1480_left.bind (run row27686Orientation.signs 32 0x409898b69675978380739753984387a1867195414031762184a096b861758193867361732173984391436352763284a15471637153714371405184a0849063703270983043a76175a0738073507376536072635287a175a1a4715471a3717031)) = box27686_25_gram1481_run0 := by decide +kernel

private def box27686_25_gram1481_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1481_run0.bind (run row27686Orientation.signs 16 0x409898b69675978380739753984387a1867195414031762184a096b861758193))).map Grid.toRows)
private def box27686_25_gram1481_run32 : Option (Grid 12) := box27686_25_gram1481_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1481_run32_eq : (box27686_25_gram1481_run0.bind (run row27686Orientation.signs 16 0x409898b69675978380739753984387a1867195414031762184a096b861758193)) = box27686_25_gram1481_run32 := by decide +kernel

private theorem box27686_25_gram1481_run : box27686_25_gram1480_left.bind (run row27686Orientation.signs 48 0x409898b69675978380739753984387a1867195414031762184a096b861758193867361732173984391436352763284a15471637153714371405184a0849063703270983043a76175a0738073507376536072635287a175a1a4715471a3717031) = box27686_25_gram1481_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x409898b69675978380739753984387a1867195414031762184a096b861758193867361732173984391436352763284a15471637153714371405184a0849063703270983043a76175a0738073507376536072635287a175a1a4715471a3717031 box27686_25_gram1481_run0_eq (box27686_25_gram1481_run32_eq)

def box27686_25_gram1481 : Tree 12 := .close 48 0x409898b69675978380739753984387a1867195414031762184a096b861758193867361732173984391436352763284a15471637153714371405184a0849063703270983043a76175a0738073507376536072635287a175a1a4715471a3717031
private theorem box27686_25_gram1481_checked : box27686_25_gram1481.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1480_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1481_run (by decide +kernel)

private def box27686_25_gram1482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1480_right.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617597838273817387a1867195417621983096b861758673817361732173807391436352763287a154716371637032709830617552738173807376536072635287a175a1537143717031))).map Grid.toRows)
private def box27686_25_gram1482_run0 : Option (Grid 12) := box27686_25_gram1482_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1482_run0_eq : (box27686_25_gram1480_right.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617597838273817387a1867195417621983096b861758673817361732173807391436352763287a154716371637032709830617552738173807376536072635287a175a1537143717031)) = box27686_25_gram1482_run0 := by decide +kernel

private def box27686_25_gram1482_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1482_run0.bind (run row27686Orientation.signs 10 0x826186b996b898b69675617597838273817387a1))).map Grid.toRows)
private def box27686_25_gram1482_run32 : Option (Grid 12) := box27686_25_gram1482_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1482_run32_eq : (box27686_25_gram1482_run0.bind (run row27686Orientation.signs 10 0x826186b996b898b69675617597838273817387a1)) = box27686_25_gram1482_run32 := by decide +kernel

private theorem box27686_25_gram1482_run : box27686_25_gram1480_right.bind (run row27686Orientation.signs 42 0x826186b996b898b69675617597838273817387a1867195417621983096b861758673817361732173807391436352763287a154716371637032709830617552738173807376536072635287a175a1537143717031) = box27686_25_gram1482_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x826186b996b898b69675617597838273817387a1867195417621983096b861758673817361732173807391436352763287a154716371637032709830617552738173807376536072635287a175a1537143717031 box27686_25_gram1482_run0_eq (box27686_25_gram1482_run32_eq)

def box27686_25_gram1482 : Tree 12 := .close 42 0x826186b996b898b69675617597838273817387a1867195417621983096b861758673817361732173807391436352763287a154716371637032709830617552738173807376536072635287a175a1537143717031
private theorem box27686_25_gram1482_checked : box27686_25_gram1482.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1480_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1482_run (by decide +kernel)

def box27686_25_gram1480 : Tree 12 := .split 10 0x6372527376536372327076536372537170313270 1 7 (-32805470775377) box27686_25_gram1481 box27686_25_gram1482
private theorem box27686_25_gram1480_checked : box27686_25_gram1480.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1479_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1480_run box27686_25_gram1480_left_eq box27686_25_gram1480_right_eq box27686_25_gram1481_checked box27686_25_gram1482_checked

private def box27686_25_gram1483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1479_right.bind (run row27686Orientation.signs 10 0x8173765387a16370327076536372607270313270))).map Grid.toRows)
private def box27686_25_gram1483_run0 : Option (Grid 12) := box27686_25_gram1483_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1483_run0_eq : (box27686_25_gram1479_right.bind (run row27686Orientation.signs 10 0x8173765387a16370327076536372607270313270)) = box27686_25_gram1483_run0 := by decide +kernel

private theorem box27686_25_gram1483_run : box27686_25_gram1479_right.bind (run row27686Orientation.signs 10 0x8173765387a16370327076536372607270313270) = box27686_25_gram1483_run0 :=
  box27686_25_gram1483_run0_eq

private def box27686_25_gram1483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1483_run0 0 0 1 7 (-32805470775377) false).map Grid.toRows)
private def box27686_25_gram1483_left : Option (Grid 12) := box27686_25_gram1483_leftRows.map Grid.ofRows
private theorem box27686_25_gram1483_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1483_run0 0 0 1 7 (-32805470775377) false = box27686_25_gram1483_left := by decide +kernel

private def box27686_25_gram1483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1483_run0 0 0 1 7 (-32805470775377) true).map Grid.toRows)
private def box27686_25_gram1483_right : Option (Grid 12) := box27686_25_gram1483_rightRows.map Grid.ofRows
private theorem box27686_25_gram1483_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1483_run0 0 0 1 7 (-32805470775377) true = box27686_25_gram1483_right := by decide +kernel

private def box27686_25_gram1484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1483_left.bind (run row27686Orientation.signs 32 0x409898b69675978386734051954197315031762184a0637096b86175608484938673617321738073645398439143904364726372763287a142a15471637153714371a2714051503184a0849063703270983043a7617581732173a073807350737653607287a175a1a4715471a37170316370))).map Grid.toRows)
private def box27686_25_gram1484_run0 : Option (Grid 12) := box27686_25_gram1484_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1484_run0_eq : (box27686_25_gram1483_left.bind (run row27686Orientation.signs 32 0x409898b69675978386734051954197315031762184a0637096b86175608484938673617321738073645398439143904364726372763287a142a15471637153714371a2714051503184a0849063703270983043a7617581732173a073807350737653607287a175a1a4715471a37170316370)) = box27686_25_gram1484_run0 := by decide +kernel

private def box27686_25_gram1484_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1484_run0.bind (run row27686Orientation.signs 25 0x409898b69675978386734051954197315031762184a0637096b8617560848493867361732173807364539843914390436472))).map Grid.toRows)
private def box27686_25_gram1484_run32 : Option (Grid 12) := box27686_25_gram1484_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1484_run32_eq : (box27686_25_gram1484_run0.bind (run row27686Orientation.signs 25 0x409898b69675978386734051954197315031762184a0637096b8617560848493867361732173807364539843914390436472)) = box27686_25_gram1484_run32 := by decide +kernel

private theorem box27686_25_gram1484_run : box27686_25_gram1483_left.bind (run row27686Orientation.signs 57 0x409898b69675978386734051954197315031762184a0637096b86175608484938673617321738073645398439143904364726372763287a142a15471637153714371a2714051503184a0849063703270983043a7617581732173a073807350737653607287a175a1a4715471a37170316370) = box27686_25_gram1484_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x409898b69675978386734051954197315031762184a0637096b86175608484938673617321738073645398439143904364726372763287a142a15471637153714371a2714051503184a0849063703270983043a7617581732173a073807350737653607287a175a1a4715471a37170316370 box27686_25_gram1484_run0_eq (box27686_25_gram1484_run32_eq)

def box27686_25_gram1484 : Tree 12 := .close 57 0x409898b69675978386734051954197315031762184a0637096b86175608484938673617321738073645398439143904364726372763287a142a15471637153714371a2714051503184a0849063703270983043a7617581732173a073807350737653607287a175a1a4715471a37170316370
private theorem box27686_25_gram1484_checked : box27686_25_gram1484.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1483_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1484_run (by decide +kernel)

private def box27686_25_gram1485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1483_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b6967561759783817387a1867195417621983096b861758673817361732173807391436352763287a15471637163703270983043a761755273817380737653607287a175a1a471a3715371437170316370))).map Grid.toRows)
private def box27686_25_gram1485_run0 : Option (Grid 12) := box27686_25_gram1485_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1485_run0_eq : (box27686_25_gram1483_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b6967561759783817387a1867195417621983096b861758673817361732173807391436352763287a15471637163703270983043a761755273817380737653607287a175a1a471a3715371437170316370)) = box27686_25_gram1485_run0 := by decide +kernel

private def box27686_25_gram1485_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1485_run0.bind (run row27686Orientation.signs 14 0x70627681608186b996b898b6967561759783817387a1867195417621))).map Grid.toRows)
private def box27686_25_gram1485_run32 : Option (Grid 12) := box27686_25_gram1485_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1485_run32_eq : (box27686_25_gram1485_run0.bind (run row27686Orientation.signs 14 0x70627681608186b996b898b6967561759783817387a1867195417621)) = box27686_25_gram1485_run32 := by decide +kernel

private theorem box27686_25_gram1485_run : box27686_25_gram1483_right.bind (run row27686Orientation.signs 46 0x70627681608186b996b898b6967561759783817387a1867195417621983096b861758673817361732173807391436352763287a15471637163703270983043a761755273817380737653607287a175a1a471a3715371437170316370) = box27686_25_gram1485_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x70627681608186b996b898b6967561759783817387a1867195417621983096b861758673817361732173807391436352763287a15471637163703270983043a761755273817380737653607287a175a1a471a3715371437170316370 box27686_25_gram1485_run0_eq (box27686_25_gram1485_run32_eq)

def box27686_25_gram1485 : Tree 12 := .close 46 0x70627681608186b996b898b6967561759783817387a1867195417621983096b861758673817361732173807391436352763287a15471637163703270983043a761755273817380737653607287a175a1a471a3715371437170316370
private theorem box27686_25_gram1485_checked : box27686_25_gram1485.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1483_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1485_run (by decide +kernel)

def box27686_25_gram1483 : Tree 12 := .split 10 0x8173765387a16370327076536372607270313270 1 7 (-32805470775377) box27686_25_gram1484 box27686_25_gram1485
private theorem box27686_25_gram1483_checked : box27686_25_gram1483.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1479_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1483_run box27686_25_gram1483_left_eq box27686_25_gram1483_right_eq box27686_25_gram1484_checked box27686_25_gram1485_checked

def box27686_25_gram1479 : Tree 12 := .split 8 0x765363727653637276536372537175a1 3 7 (96427529165306) box27686_25_gram1480 box27686_25_gram1483
private theorem box27686_25_gram1479_checked : box27686_25_gram1479.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1478_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1479_run box27686_25_gram1479_left_eq box27686_25_gram1479_right_eq box27686_25_gram1480_checked box27686_25_gram1483_checked

private def box27686_25_gram1486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1478_right.bind (run row27686Orientation.signs 2 0x547175a1))).map Grid.toRows)
private def box27686_25_gram1486_run0 : Option (Grid 12) := box27686_25_gram1486_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1486_run0_eq : (box27686_25_gram1478_right.bind (run row27686Orientation.signs 2 0x547175a1)) = box27686_25_gram1486_run0 := by decide +kernel

private theorem box27686_25_gram1486_run : box27686_25_gram1478_right.bind (run row27686Orientation.signs 2 0x547175a1) = box27686_25_gram1486_run0 :=
  box27686_25_gram1486_run0_eq

private def box27686_25_gram1486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1486_run0 0 0 3 7 (96427529165306) false).map Grid.toRows)
private def box27686_25_gram1486_left : Option (Grid 12) := box27686_25_gram1486_leftRows.map Grid.ofRows
private theorem box27686_25_gram1486_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1486_run0 0 0 3 7 (96427529165306) false = box27686_25_gram1486_left := by decide +kernel

private def box27686_25_gram1486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1486_run0 0 0 3 7 (96427529165306) true).map Grid.toRows)
private def box27686_25_gram1486_right : Option (Grid 12) := box27686_25_gram1486_rightRows.map Grid.ofRows
private theorem box27686_25_gram1486_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1486_run0 0 0 3 7 (96427529165306) true = box27686_25_gram1486_right := by decide +kernel

private def box27686_25_gram1487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1486_left.bind (run row27686Orientation.signs 9 0x637240515031327050737653637253717031))).map Grid.toRows)
private def box27686_25_gram1487_run0 : Option (Grid 12) := box27686_25_gram1487_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1487_run0_eq : (box27686_25_gram1486_left.bind (run row27686Orientation.signs 9 0x637240515031327050737653637253717031)) = box27686_25_gram1487_run0 := by decide +kernel

private theorem box27686_25_gram1487_run : box27686_25_gram1486_left.bind (run row27686Orientation.signs 9 0x637240515031327050737653637253717031) = box27686_25_gram1487_run0 :=
  box27686_25_gram1487_run0_eq

private def box27686_25_gram1487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1487_run0 0 0 1 7 (-32805470775377) false).map Grid.toRows)
private def box27686_25_gram1487_left : Option (Grid 12) := box27686_25_gram1487_leftRows.map Grid.ofRows
private theorem box27686_25_gram1487_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1487_run0 0 0 1 7 (-32805470775377) false = box27686_25_gram1487_left := by decide +kernel

private def box27686_25_gram1487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1487_run0 0 0 1 7 (-32805470775377) true).map Grid.toRows)
private def box27686_25_gram1487_right : Option (Grid 12) := box27686_25_gram1487_rightRows.map Grid.ofRows
private theorem box27686_25_gram1487_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1487_run0 0 0 1 7 (-32805470775377) true = box27686_25_gram1487_right := by decide +kernel

private def box27686_25_gram1488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1487_left.bind (run row27686Orientation.signs 32 0x864086b996b898b664a59675867597838573807397539843607287a16471954185414031762184a096b861a5849381938673817321738073a65376539843914363525471537143714051503198a084a03270a94043a787a35273a07380735073a07287a175a1a4715471a371637153717031))).map Grid.toRows)
private def box27686_25_gram1488_run0 : Option (Grid 12) := box27686_25_gram1488_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1488_run0_eq : (box27686_25_gram1487_left.bind (run row27686Orientation.signs 32 0x864086b996b898b664a59675867597838573807397539843607287a16471954185414031762184a096b861a5849381938673817321738073a65376539843914363525471537143714051503198a084a03270a94043a787a35273a07380735073a07287a175a1a4715471a371637153717031)) = box27686_25_gram1488_run0 := by decide +kernel

private def box27686_25_gram1488_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1488_run0.bind (run row27686Orientation.signs 25 0x864086b996b898b664a59675867597838573807397539843607287a16471954185414031762184a096b861a5849381938673))).map Grid.toRows)
private def box27686_25_gram1488_run32 : Option (Grid 12) := box27686_25_gram1488_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1488_run32_eq : (box27686_25_gram1488_run0.bind (run row27686Orientation.signs 25 0x864086b996b898b664a59675867597838573807397539843607287a16471954185414031762184a096b861a5849381938673)) = box27686_25_gram1488_run32 := by decide +kernel

private theorem box27686_25_gram1488_run : box27686_25_gram1487_left.bind (run row27686Orientation.signs 57 0x864086b996b898b664a59675867597838573807397539843607287a16471954185414031762184a096b861a5849381938673817321738073a65376539843914363525471537143714051503198a084a03270a94043a787a35273a07380735073a07287a175a1a4715471a371637153717031) = box27686_25_gram1488_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x864086b996b898b664a59675867597838573807397539843607287a16471954185414031762184a096b861a5849381938673817321738073a65376539843914363525471537143714051503198a084a03270a94043a787a35273a07380735073a07287a175a1a4715471a371637153717031 box27686_25_gram1488_run0_eq (box27686_25_gram1488_run32_eq)

def box27686_25_gram1488 : Tree 12 := .close 57 0x864086b996b898b664a59675867597838573807397539843607287a16471954185414031762184a096b861a5849381938673817321738073a65376539843914363525471537143714051503198a084a03270a94043a787a35273a07380735073a07287a175a1a4715471a371637153717031
private theorem box27686_25_gram1488_checked : box27686_25_gram1488.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1487_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1488_run (by decide +kernel)

private def box27686_25_gram1489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1487_right.bind (run row27686Orientation.signs 32 0x819798b6978387a1967186717621983086b996b8967586756175978385738173807387a1867195417621983061a5817321738073a6539143635287a154715371327061755273817387a175a1a371537143717031))).map Grid.toRows)
private def box27686_25_gram1489_run0 : Option (Grid 12) := box27686_25_gram1489_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1489_run0_eq : (box27686_25_gram1487_right.bind (run row27686Orientation.signs 32 0x819798b6978387a1967186717621983086b996b8967586756175978385738173807387a1867195417621983061a5817321738073a6539143635287a154715371327061755273817387a175a1a371537143717031)) = box27686_25_gram1489_run0 := by decide +kernel

private def box27686_25_gram1489_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1489_run0.bind (run row27686Orientation.signs 10 0x819798b6978387a1967186717621983086b996b8))).map Grid.toRows)
private def box27686_25_gram1489_run32 : Option (Grid 12) := box27686_25_gram1489_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1489_run32_eq : (box27686_25_gram1489_run0.bind (run row27686Orientation.signs 10 0x819798b6978387a1967186717621983086b996b8)) = box27686_25_gram1489_run32 := by decide +kernel

private theorem box27686_25_gram1489_run : box27686_25_gram1487_right.bind (run row27686Orientation.signs 42 0x819798b6978387a1967186717621983086b996b8967586756175978385738173807387a1867195417621983061a5817321738073a6539143635287a154715371327061755273817387a175a1a371537143717031) = box27686_25_gram1489_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x819798b6978387a1967186717621983086b996b8967586756175978385738173807387a1867195417621983061a5817321738073a6539143635287a154715371327061755273817387a175a1a371537143717031 box27686_25_gram1489_run0_eq (box27686_25_gram1489_run32_eq)

def box27686_25_gram1489 : Tree 12 := .close 42 0x819798b6978387a1967186717621983086b996b8967586756175978385738173807387a1867195417621983061a5817321738073a6539143635287a154715371327061755273817387a175a1a371537143717031
private theorem box27686_25_gram1489_checked : box27686_25_gram1489.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1487_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1489_run (by decide +kernel)

def box27686_25_gram1487 : Tree 12 := .split 9 0x637240515031327050737653637253717031 1 7 (-32805470775377) box27686_25_gram1488 box27686_25_gram1489
private theorem box27686_25_gram1487_checked : box27686_25_gram1487.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1486_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1487_run box27686_25_gram1487_left_eq box27686_25_gram1487_right_eq box27686_25_gram1488_checked box27686_25_gram1489_checked

private def box27686_25_gram1490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1486_right.bind (run row27686Orientation.signs 4 0x7653637253713270))).map Grid.toRows)
private def box27686_25_gram1490_run0 : Option (Grid 12) := box27686_25_gram1490_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1490_run0_eq : (box27686_25_gram1486_right.bind (run row27686Orientation.signs 4 0x7653637253713270)) = box27686_25_gram1490_run0 := by decide +kernel

private theorem box27686_25_gram1490_run : box27686_25_gram1486_right.bind (run row27686Orientation.signs 4 0x7653637253713270) = box27686_25_gram1490_run0 :=
  box27686_25_gram1490_run0_eq

private def box27686_25_gram1490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1490_run0 0 0 1 7 (-32805470775377) false).map Grid.toRows)
private def box27686_25_gram1490_left : Option (Grid 12) := box27686_25_gram1490_leftRows.map Grid.ofRows
private theorem box27686_25_gram1490_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1490_run0 0 0 1 7 (-32805470775377) false = box27686_25_gram1490_left := by decide +kernel

private def box27686_25_gram1490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1490_run0 0 0 1 7 (-32805470775377) true).map Grid.toRows)
private def box27686_25_gram1490_right : Option (Grid 12) := box27686_25_gram1490_rightRows.map Grid.ofRows
private theorem box27686_25_gram1490_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1490_run0 0 0 1 7 (-32805470775377) true = box27686_25_gram1490_right := by decide +kernel

private def box27686_25_gram1491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1490_left.bind (run row27686Orientation.signs 32 0x826186b996b89675867561759753984395418541762184a0864061a584938193978385738273817321738073a6536453914364726352547153714371405163703270983084a743a787a35273a0738073507376536372607287a175a1a4715471a371637153717031))).map Grid.toRows)
private def box27686_25_gram1491_run0 : Option (Grid 12) := box27686_25_gram1491_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1491_run0_eq : (box27686_25_gram1490_left.bind (run row27686Orientation.signs 32 0x826186b996b89675867561759753984395418541762184a0864061a584938193978385738273817321738073a6536453914364726352547153714371405163703270983084a743a787a35273a0738073507376536372607287a175a1a4715471a371637153717031)) = box27686_25_gram1491_run0 := by decide +kernel

private def box27686_25_gram1491_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1491_run0.bind (run row27686Orientation.signs 20 0x826186b996b89675867561759753984395418541762184a0864061a5849381939783857382738173))).map Grid.toRows)
private def box27686_25_gram1491_run32 : Option (Grid 12) := box27686_25_gram1491_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1491_run32_eq : (box27686_25_gram1491_run0.bind (run row27686Orientation.signs 20 0x826186b996b89675867561759753984395418541762184a0864061a5849381939783857382738173)) = box27686_25_gram1491_run32 := by decide +kernel

private theorem box27686_25_gram1491_run : box27686_25_gram1490_left.bind (run row27686Orientation.signs 52 0x826186b996b89675867561759753984395418541762184a0864061a584938193978385738273817321738073a6536453914364726352547153714371405163703270983084a743a787a35273a0738073507376536372607287a175a1a4715471a371637153717031) = box27686_25_gram1491_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x826186b996b89675867561759753984395418541762184a0864061a584938193978385738273817321738073a6536453914364726352547153714371405163703270983084a743a787a35273a0738073507376536372607287a175a1a4715471a371637153717031 box27686_25_gram1491_run0_eq (box27686_25_gram1491_run32_eq)

def box27686_25_gram1491 : Tree 12 := .close 52 0x826186b996b89675867561759753984395418541762184a0864061a584938193978385738273817321738073a6536453914364726352547153714371405163703270983084a743a787a35273a0738073507376536372607287a175a1a4715471a371637153717031
private theorem box27686_25_gram1491_checked : box27686_25_gram1491.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1490_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1491_run (by decide +kernel)

private def box27686_25_gram1492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1490_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762196b886756175978387a1867195417621983061a521738073a65391436352547153716370327063208573527381737653607287a175a1a371537143717031))).map Grid.toRows)
private def box27686_25_gram1492_run0 : Option (Grid 12) := box27686_25_gram1492_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1492_run0_eq : (box27686_25_gram1490_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762196b886756175978387a1867195417621983061a521738073a65391436352547153716370327063208573527381737653607287a175a1a371537143717031)) = box27686_25_gram1492_run0 := by decide +kernel

private def box27686_25_gram1492_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1492_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967563758671))).map Grid.toRows)
private def box27686_25_gram1492_run32 : Option (Grid 12) := box27686_25_gram1492_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1492_run32_eq : (box27686_25_gram1492_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967563758671)) = box27686_25_gram1492_run32 := by decide +kernel

private theorem box27686_25_gram1492_run : box27686_25_gram1490_right.bind (run row27686Orientation.signs 39 0x63b996b8b39898b6967563758671762196b886756175978387a1867195417621983061a521738073a65391436352547153716370327063208573527381737653607287a175a1a371537143717031) = box27686_25_gram1492_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x63b996b8b39898b6967563758671762196b886756175978387a1867195417621983061a521738073a65391436352547153716370327063208573527381737653607287a175a1a371537143717031 box27686_25_gram1492_run0_eq (box27686_25_gram1492_run32_eq)

def box27686_25_gram1492 : Tree 12 := .close 39 0x63b996b8b39898b6967563758671762196b886756175978387a1867195417621983061a521738073a65391436352547153716370327063208573527381737653607287a175a1a371537143717031
private theorem box27686_25_gram1492_checked : box27686_25_gram1492.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1490_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1492_run (by decide +kernel)

def box27686_25_gram1490 : Tree 12 := .split 4 0x7653637253713270 1 7 (-32805470775377) box27686_25_gram1491 box27686_25_gram1492
private theorem box27686_25_gram1490_checked : box27686_25_gram1490.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1486_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1490_run box27686_25_gram1490_left_eq box27686_25_gram1490_right_eq box27686_25_gram1491_checked box27686_25_gram1492_checked

def box27686_25_gram1486 : Tree 12 := .split 2 0x547175a1 3 7 (96427529165306) box27686_25_gram1487 box27686_25_gram1490
private theorem box27686_25_gram1486_checked : box27686_25_gram1486.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1478_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1486_run box27686_25_gram1486_left_eq box27686_25_gram1486_right_eq box27686_25_gram1487_checked box27686_25_gram1490_checked

def box27686_25_gram1478 : Tree 12 := .split 1 0x7031 1 10 (83839848594065) box27686_25_gram1479 box27686_25_gram1486
theorem box27686_25_gram1478_checked : box27686_25_gram1478.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1472_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1478_run box27686_25_gram1478_left_eq box27686_25_gram1478_right_eq box27686_25_gram1479_checked box27686_25_gram1486_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
