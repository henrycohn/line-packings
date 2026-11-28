module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram1568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1567_left.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
private def box27686_27_gram1568_run0 : Option (Grid 12) := box27686_27_gram1568_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1568_run0_eq : (box27686_27_gram1567_left.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_27_gram1568_run0 := by decide +kernel

private theorem box27686_27_gram1568_run : box27686_27_gram1567_left.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_27_gram1568_run0 :=
  box27686_27_gram1568_run0_eq

private def box27686_27_gram1568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1568_run0 0 0 1 10 (107299416468302) false).map Grid.toRows)
private def box27686_27_gram1568_left : Option (Grid 12) := box27686_27_gram1568_leftRows.map Grid.ofRows
private theorem box27686_27_gram1568_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1568_run0 0 0 1 10 (107299416468302) false = box27686_27_gram1568_left := by decide +kernel

private def box27686_27_gram1568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1568_run0 0 0 1 10 (107299416468302) true).map Grid.toRows)
private def box27686_27_gram1568_right : Option (Grid 12) := box27686_27_gram1568_rightRows.map Grid.ofRows
private theorem box27686_27_gram1568_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1568_run0 0 0 1 10 (107299416468302) true = box27686_27_gram1568_right := by decide +kernel

private def box27686_27_gram1569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1568_left.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box27686_27_gram1569_run0 : Option (Grid 12) := box27686_27_gram1569_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1569_run0_eq : (box27686_27_gram1568_left.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_27_gram1569_run0 := by decide +kernel

private theorem box27686_27_gram1569_run : box27686_27_gram1568_left.bind (run row27686Orientation.signs 1 0x54a1) = box27686_27_gram1569_run0 :=
  box27686_27_gram1569_run0_eq

private def box27686_27_gram1569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1569_run0 0 0 1 7 (-39416545444152) false).map Grid.toRows)
private def box27686_27_gram1569_left : Option (Grid 12) := box27686_27_gram1569_leftRows.map Grid.ofRows
private theorem box27686_27_gram1569_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1569_run0 0 0 1 7 (-39416545444152) false = box27686_27_gram1569_left := by decide +kernel

private def box27686_27_gram1569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1569_run0 0 0 1 7 (-39416545444152) true).map Grid.toRows)
private def box27686_27_gram1569_right : Option (Grid 12) := box27686_27_gram1569_rightRows.map Grid.ofRows
private theorem box27686_27_gram1569_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1569_run0 0 0 1 7 (-39416545444152) true = box27686_27_gram1569_right := by decide +kernel

private def box27686_27_gram1570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1569_left.bind (run row27686Orientation.signs 28 0x98408073637287a184a08493817380737653637287a153414031984084a754714371327043a78173a0738073a07287a175a1a471a3717031))).map Grid.toRows)
private def box27686_27_gram1570_run0 : Option (Grid 12) := box27686_27_gram1570_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1570_run0_eq : (box27686_27_gram1569_left.bind (run row27686Orientation.signs 28 0x98408073637287a184a08493817380737653637287a153414031984084a754714371327043a78173a0738073a07287a175a1a471a3717031)) = box27686_27_gram1570_run0 := by decide +kernel

private theorem box27686_27_gram1570_run : box27686_27_gram1569_left.bind (run row27686Orientation.signs 28 0x98408073637287a184a08493817380737653637287a153414031984084a754714371327043a78173a0738073a07287a175a1a471a3717031) = box27686_27_gram1570_run0 :=
  box27686_27_gram1570_run0_eq

private def box27686_27_gram1570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1570_run0 0 0 3 7 (73526531741824) false).map Grid.toRows)
private def box27686_27_gram1570_left : Option (Grid 12) := box27686_27_gram1570_leftRows.map Grid.ofRows
private theorem box27686_27_gram1570_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1570_run0 0 0 3 7 (73526531741824) false = box27686_27_gram1570_left := by decide +kernel

private def box27686_27_gram1570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1570_run0 0 0 3 7 (73526531741824) true).map Grid.toRows)
private def box27686_27_gram1570_right : Option (Grid 12) := box27686_27_gram1570_rightRows.map Grid.ofRows
private theorem box27686_27_gram1570_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1570_run0 0 0 3 7 (73526531741824) true = box27686_27_gram1570_right := by decide +kernel

private def box27686_27_gram1571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1570_left.bind (run row27686Orientation.signs 32 0x409898b696718671762186b996b86175967186217621984061758471762161a597838273217380739753a6537653635287a184a19541403132708493819352739143a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram1571_run0 : Option (Grid 12) := box27686_27_gram1571_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1571_run0_eq : (box27686_27_gram1570_left.bind (run row27686Orientation.signs 32 0x409898b696718671762186b996b86175967186217621984061758471762161a597838273217380739753a6537653635287a184a19541403132708493819352739143a3715371437170313270)) = box27686_27_gram1571_run0 := by decide +kernel

private def box27686_27_gram1571_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1571_run0.bind (run row27686Orientation.signs 6 0x409898b696718671762186b9))).map Grid.toRows)
private def box27686_27_gram1571_run32 : Option (Grid 12) := box27686_27_gram1571_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1571_run32_eq : (box27686_27_gram1571_run0.bind (run row27686Orientation.signs 6 0x409898b696718671762186b9)) = box27686_27_gram1571_run32 := by decide +kernel

private theorem box27686_27_gram1571_run : box27686_27_gram1570_left.bind (run row27686Orientation.signs 38 0x409898b696718671762186b996b86175967186217621984061758471762161a597838273217380739753a6537653635287a184a19541403132708493819352739143a3715371437170313270) = box27686_27_gram1571_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x409898b696718671762186b996b86175967186217621984061758471762161a597838273217380739753a6537653635287a184a19541403132708493819352739143a3715371437170313270 box27686_27_gram1571_run0_eq (box27686_27_gram1571_run32_eq)

def box27686_27_gram1571 : Tree 12 := .close 38 0x409898b696718671762186b996b86175967186217621984061758471762161a597838273217380739753a6537653635287a184a19541403132708493819352739143a3715371437170313270
private theorem box27686_27_gram1571_checked : box27686_27_gram1571.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1570_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1571_run (by decide +kernel)

private def box27686_27_gram1572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1570_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762186b996b86175967186217621617597837621984061a5a653765363528471827352732173807387a184a153413270849381939143a371537143717031))).map Grid.toRows)
private def box27686_27_gram1572_run0 : Option (Grid 12) := box27686_27_gram1572_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1572_run0_eq : (box27686_27_gram1570_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762186b996b86175967186217621617597837621984061a5a653765363528471827352732173807387a184a153413270849381939143a371537143717031)) = box27686_27_gram1572_run0 := by decide +kernel

private def box27686_27_gram1572_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1572_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69671))).map Grid.toRows)
private def box27686_27_gram1572_run32 : Option (Grid 12) := box27686_27_gram1572_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1572_run32_eq : (box27686_27_gram1572_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69671)) = box27686_27_gram1572_run32 := by decide +kernel

private theorem box27686_27_gram1572_run : box27686_27_gram1570_right.bind (run row27686Orientation.signs 36 0x86b996b898b696718671762186b996b86175967186217621617597837621984061a5a653765363528471827352732173807387a184a153413270849381939143a371537143717031) = box27686_27_gram1572_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x86b996b898b696718671762186b996b86175967186217621617597837621984061a5a653765363528471827352732173807387a184a153413270849381939143a371537143717031 box27686_27_gram1572_run0_eq (box27686_27_gram1572_run32_eq)

def box27686_27_gram1572 : Tree 12 := .close 36 0x86b996b898b696718671762186b996b86175967186217621617597837621984061a5a653765363528471827352732173807387a184a153413270849381939143a371537143717031
private theorem box27686_27_gram1572_checked : box27686_27_gram1572.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1570_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1572_run (by decide +kernel)

def box27686_27_gram1570 : Tree 12 := .split 28 0x98408073637287a184a08493817380737653637287a153414031984084a754714371327043a78173a0738073a07287a175a1a471a3717031 3 7 (73526531741824) box27686_27_gram1571 box27686_27_gram1572
private theorem box27686_27_gram1570_checked : box27686_27_gram1570.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1569_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1570_run box27686_27_gram1570_left_eq box27686_27_gram1570_right_eq box27686_27_gram1571_checked box27686_27_gram1572_checked

private def box27686_27_gram1573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1569_right.bind (run row27686Orientation.signs 8 0x8173637287a15471327075a1a4717031))).map Grid.toRows)
private def box27686_27_gram1573_run0 : Option (Grid 12) := box27686_27_gram1573_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1573_run0_eq : (box27686_27_gram1569_right.bind (run row27686Orientation.signs 8 0x8173637287a15471327075a1a4717031)) = box27686_27_gram1573_run0 := by decide +kernel

private theorem box27686_27_gram1573_run : box27686_27_gram1569_right.bind (run row27686Orientation.signs 8 0x8173637287a15471327075a1a4717031) = box27686_27_gram1573_run0 :=
  box27686_27_gram1573_run0_eq

private def box27686_27_gram1573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1573_run0 0 0 3 7 (73526531741824) false).map Grid.toRows)
private def box27686_27_gram1573_left : Option (Grid 12) := box27686_27_gram1573_leftRows.map Grid.ofRows
private theorem box27686_27_gram1573_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1573_run0 0 0 3 7 (73526531741824) false = box27686_27_gram1573_left := by decide +kernel

private def box27686_27_gram1573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1573_run0 0 0 3 7 (73526531741824) true).map Grid.toRows)
private def box27686_27_gram1573_right : Option (Grid 12) := box27686_27_gram1573_rightRows.map Grid.ofRows
private theorem box27686_27_gram1573_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1573_run0 0 0 3 7 (73526531741824) true = box27686_27_gram1573_right := by decide +kernel

private def box27686_27_gram1574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1573_left.bind (run row27686Orientation.signs 32 0x61752173807387a184a176213210617585738173217387a176213210617521737621321061758173217387a195417621321084a761a581732173a65376539143635287a14051327043a752738173507387a1a37153717031))).map Grid.toRows)
private def box27686_27_gram1574_run0 : Option (Grid 12) := box27686_27_gram1574_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1574_run0_eq : (box27686_27_gram1573_left.bind (run row27686Orientation.signs 32 0x61752173807387a184a176213210617585738173217387a176213210617521737621321061758173217387a195417621321084a761a581732173a65376539143635287a14051327043a752738173507387a1a37153717031)) = box27686_27_gram1574_run0 := by decide +kernel

private def box27686_27_gram1574_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1574_run0.bind (run row27686Orientation.signs 12 0x61752173807387a184a176213210617585738173217387a1))).map Grid.toRows)
private def box27686_27_gram1574_run32 : Option (Grid 12) := box27686_27_gram1574_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1574_run32_eq : (box27686_27_gram1574_run0.bind (run row27686Orientation.signs 12 0x61752173807387a184a176213210617585738173217387a1)) = box27686_27_gram1574_run32 := by decide +kernel

private theorem box27686_27_gram1574_run : box27686_27_gram1573_left.bind (run row27686Orientation.signs 44 0x61752173807387a184a176213210617585738173217387a176213210617521737621321061758173217387a195417621321084a761a581732173a65376539143635287a14051327043a752738173507387a1a37153717031) = box27686_27_gram1574_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x61752173807387a184a176213210617585738173217387a176213210617521737621321061758173217387a195417621321084a761a581732173a65376539143635287a14051327043a752738173507387a1a37153717031 box27686_27_gram1574_run0_eq (box27686_27_gram1574_run32_eq)

private def box27686_27_gram1574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1574_run32 0 0 1 10 (101651607059009) false).map Grid.toRows)
private def box27686_27_gram1574_left : Option (Grid 12) := box27686_27_gram1574_leftRows.map Grid.ofRows
private theorem box27686_27_gram1574_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1574_run32 0 0 1 10 (101651607059009) false = box27686_27_gram1574_left := by decide +kernel

private def box27686_27_gram1574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1574_run32 0 0 1 10 (101651607059009) true).map Grid.toRows)
private def box27686_27_gram1574_right : Option (Grid 12) := box27686_27_gram1574_rightRows.map Grid.ofRows
private theorem box27686_27_gram1574_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1574_run32 0 0 1 10 (101651607059009) true = box27686_27_gram1574_right := by decide +kernel

private def box27686_27_gram1575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1574_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675978387a18671637195417621984086b996b895b898b6b58661a56175857381738073914387a185a184a1a68196718671537140517621984096b843a761a5a685617597838173217380735073975387a185a175a184a154a18671a471a371762198403210))).map Grid.toRows)
private def box27686_27_gram1575_run0 : Option (Grid 12) := box27686_27_gram1575_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1575_run0_eq : (box27686_27_gram1574_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675978387a18671637195417621984086b996b895b898b6b58661a56175857381738073914387a185a184a1a68196718671537140517621984096b843a761a5a685617597838173217380735073975387a185a175a184a154a18671a471a371762198403210)) = box27686_27_gram1575_run0 := by decide +kernel

private def box27686_27_gram1575_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1575_run0.bind (run row27686Orientation.signs 23 0x63b996b8b39898b69675978387a18671637195417621984086b996b895b898b6b58661a561758573817380739143))).map Grid.toRows)
private def box27686_27_gram1575_run32 : Option (Grid 12) := box27686_27_gram1575_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1575_run32_eq : (box27686_27_gram1575_run0.bind (run row27686Orientation.signs 23 0x63b996b8b39898b69675978387a18671637195417621984086b996b895b898b6b58661a561758573817380739143)) = box27686_27_gram1575_run32 := by decide +kernel

private theorem box27686_27_gram1575_run : box27686_27_gram1574_left.bind (run row27686Orientation.signs 55 0x63b996b8b39898b69675978387a18671637195417621984086b996b895b898b6b58661a56175857381738073914387a185a184a1a68196718671537140517621984096b843a761a5a685617597838173217380735073975387a185a175a184a154a18671a471a371762198403210) = box27686_27_gram1575_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x63b996b8b39898b69675978387a18671637195417621984086b996b895b898b6b58661a56175857381738073914387a185a184a1a68196718671537140517621984096b843a761a5a685617597838173217380735073975387a185a175a184a154a18671a471a371762198403210 box27686_27_gram1575_run0_eq (box27686_27_gram1575_run32_eq)

def box27686_27_gram1575 : Tree 12 := .close 55 0x63b996b8b39898b69675978387a18671637195417621984086b996b895b898b6b58661a56175857381738073914387a185a184a1a68196718671537140517621984096b843a761a5a685617597838173217380735073975387a185a175a184a154a18671a471a371762198403210
private theorem box27686_27_gram1575_checked : box27686_27_gram1575.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1574_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1575_run (by decide +kernel)

private def box27686_27_gram1576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1574_right.bind (run row27686Orientation.signs 32 0x409898b6967597838073975376818671405195417621984086b996b895b898b6b58661a5617587a185a184a1a681967186717621984096b8a67561759783817380735073975387a175a184a154a18671a47176219840))).map Grid.toRows)
private def box27686_27_gram1576_run0 : Option (Grid 12) := box27686_27_gram1576_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1576_run0_eq : (box27686_27_gram1574_right.bind (run row27686Orientation.signs 32 0x409898b6967597838073975376818671405195417621984086b996b895b898b6b58661a5617587a185a184a1a681967186717621984096b8a67561759783817380735073975387a175a184a154a18671a47176219840)) = box27686_27_gram1576_run0 := by decide +kernel

private def box27686_27_gram1576_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1576_run0.bind (run row27686Orientation.signs 11 0x409898b6967597838073975376818671405195417621))).map Grid.toRows)
private def box27686_27_gram1576_run32 : Option (Grid 12) := box27686_27_gram1576_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1576_run32_eq : (box27686_27_gram1576_run0.bind (run row27686Orientation.signs 11 0x409898b6967597838073975376818671405195417621)) = box27686_27_gram1576_run32 := by decide +kernel

private theorem box27686_27_gram1576_run : box27686_27_gram1574_right.bind (run row27686Orientation.signs 43 0x409898b6967597838073975376818671405195417621984086b996b895b898b6b58661a5617587a185a184a1a681967186717621984096b8a67561759783817380735073975387a175a184a154a18671a47176219840) = box27686_27_gram1576_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x409898b6967597838073975376818671405195417621984086b996b895b898b6b58661a5617587a185a184a1a681967186717621984096b8a67561759783817380735073975387a175a184a154a18671a47176219840 box27686_27_gram1576_run0_eq (box27686_27_gram1576_run32_eq)

def box27686_27_gram1576 : Tree 12 := .close 43 0x409898b6967597838073975376818671405195417621984086b996b895b898b6b58661a5617587a185a184a1a681967186717621984096b8a67561759783817380735073975387a175a184a154a18671a47176219840
private theorem box27686_27_gram1576_checked : box27686_27_gram1576.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1574_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1576_run (by decide +kernel)

def box27686_27_gram1574 : Tree 12 := .split 44 0x61752173807387a184a176213210617585738173217387a176213210617521737621321061758173217387a195417621321084a761a581732173a65376539143635287a14051327043a752738173507387a1a37153717031 1 10 (101651607059009) box27686_27_gram1575 box27686_27_gram1576
private theorem box27686_27_gram1574_checked : box27686_27_gram1574.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1573_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1574_run box27686_27_gram1574_left_eq box27686_27_gram1574_right_eq box27686_27_gram1575_checked box27686_27_gram1576_checked

private def box27686_27_gram1577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1573_right.bind (run row27686Orientation.signs 30 0x84a761758173807387a176216175817387a1762161758173762161a52173a65376539143635287a14051327043a752738173507387a1a37153717031))).map Grid.toRows)
private def box27686_27_gram1577_run0 : Option (Grid 12) := box27686_27_gram1577_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1577_run0_eq : (box27686_27_gram1573_right.bind (run row27686Orientation.signs 30 0x84a761758173807387a176216175817387a1762161758173762161a52173a65376539143635287a14051327043a752738173507387a1a37153717031)) = box27686_27_gram1577_run0 := by decide +kernel

private theorem box27686_27_gram1577_run : box27686_27_gram1573_right.bind (run row27686Orientation.signs 30 0x84a761758173807387a176216175817387a1762161758173762161a52173a65376539143635287a14051327043a752738173507387a1a37153717031) = box27686_27_gram1577_run0 :=
  box27686_27_gram1577_run0_eq

private def box27686_27_gram1577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1577_run0 0 0 1 10 (101651607059009) false).map Grid.toRows)
private def box27686_27_gram1577_left : Option (Grid 12) := box27686_27_gram1577_leftRows.map Grid.ofRows
private theorem box27686_27_gram1577_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1577_run0 0 0 1 10 (101651607059009) false = box27686_27_gram1577_left := by decide +kernel

private def box27686_27_gram1577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1577_run0 0 0 1 10 (101651607059009) true).map Grid.toRows)
private def box27686_27_gram1577_right : Option (Grid 12) := box27686_27_gram1577_rightRows.map Grid.ofRows
private theorem box27686_27_gram1577_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1577_run0 0 0 1 10 (101651607059009) true = box27686_27_gram1577_right := by decide +kernel

private def box27686_27_gram1578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1577_left.bind (run row27686Orientation.signs 32 0x60a996b898b69675a97497836072a681768186717621984086b996b898b661a596756175978387a184a1a68196718671405195417621984096b8a675617597838173a073807387a175a184a154a18671a47176219830))).map Grid.toRows)
private def box27686_27_gram1578_run0 : Option (Grid 12) := box27686_27_gram1578_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1578_run0_eq : (box27686_27_gram1577_left.bind (run row27686Orientation.signs 32 0x60a996b898b69675a97497836072a681768186717621984086b996b898b661a596756175978387a184a1a68196718671405195417621984096b8a675617597838173a073807387a175a184a154a18671a47176219830)) = box27686_27_gram1578_run0 := by decide +kernel

private def box27686_27_gram1578_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1578_run0.bind (run row27686Orientation.signs 11 0x60a996b898b69675a97497836072a681768186717621))).map Grid.toRows)
private def box27686_27_gram1578_run32 : Option (Grid 12) := box27686_27_gram1578_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1578_run32_eq : (box27686_27_gram1578_run0.bind (run row27686Orientation.signs 11 0x60a996b898b69675a97497836072a681768186717621)) = box27686_27_gram1578_run32 := by decide +kernel

private theorem box27686_27_gram1578_run : box27686_27_gram1577_left.bind (run row27686Orientation.signs 43 0x60a996b898b69675a97497836072a681768186717621984086b996b898b661a596756175978387a184a1a68196718671405195417621984096b8a675617597838173a073807387a175a184a154a18671a47176219830) = box27686_27_gram1578_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x60a996b898b69675a97497836072a681768186717621984086b996b898b661a596756175978387a184a1a68196718671405195417621984096b8a675617597838173a073807387a175a184a154a18671a47176219830 box27686_27_gram1578_run0_eq (box27686_27_gram1578_run32_eq)

def box27686_27_gram1578 : Tree 12 := .close 43 0x60a996b898b69675a97497836072a681768186717621984086b996b898b661a596756175978387a184a1a68196718671405195417621984096b8a675617597838173a073807387a175a184a154a18671a47176219830
private theorem box27686_27_gram1578_checked : box27686_27_gram1578.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1577_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1578_run (by decide +kernel)

private def box27686_27_gram1579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1577_right.bind (run row27686Orientation.signs 26 0x70627681608186b996b898b696759783975387a19671867195417621984096b861759783817387a175a184a154a18671a4719830))).map Grid.toRows)
private def box27686_27_gram1579_run0 : Option (Grid 12) := box27686_27_gram1579_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1579_run0_eq : (box27686_27_gram1577_right.bind (run row27686Orientation.signs 26 0x70627681608186b996b898b696759783975387a19671867195417621984096b861759783817387a175a184a154a18671a4719830)) = box27686_27_gram1579_run0 := by decide +kernel

private theorem box27686_27_gram1579_run : box27686_27_gram1577_right.bind (run row27686Orientation.signs 26 0x70627681608186b996b898b696759783975387a19671867195417621984096b861759783817387a175a184a154a18671a4719830) = box27686_27_gram1579_run0 :=
  box27686_27_gram1579_run0_eq

def box27686_27_gram1579 : Tree 12 := .close 26 0x70627681608186b996b898b696759783975387a19671867195417621984096b861759783817387a175a184a154a18671a4719830
private theorem box27686_27_gram1579_checked : box27686_27_gram1579.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1577_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1579_run (by decide +kernel)

def box27686_27_gram1577 : Tree 12 := .split 30 0x84a761758173807387a176216175817387a1762161758173762161a52173a65376539143635287a14051327043a752738173507387a1a37153717031 1 10 (101651607059009) box27686_27_gram1578 box27686_27_gram1579
private theorem box27686_27_gram1577_checked : box27686_27_gram1577.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1573_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1577_run box27686_27_gram1577_left_eq box27686_27_gram1577_right_eq box27686_27_gram1578_checked box27686_27_gram1579_checked

def box27686_27_gram1573 : Tree 12 := .split 8 0x8173637287a15471327075a1a4717031 3 7 (73526531741824) box27686_27_gram1574 box27686_27_gram1577
private theorem box27686_27_gram1573_checked : box27686_27_gram1573.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1569_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1573_run box27686_27_gram1573_left_eq box27686_27_gram1573_right_eq box27686_27_gram1574_checked box27686_27_gram1577_checked

def box27686_27_gram1569 : Tree 12 := .split 1 0x54a1 1 7 (-39416545444152) box27686_27_gram1570 box27686_27_gram1573
private theorem box27686_27_gram1569_checked : box27686_27_gram1569.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1568_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1569_run box27686_27_gram1569_left_eq box27686_27_gram1569_right_eq box27686_27_gram1570_checked box27686_27_gram1573_checked

private def box27686_27_gram1580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1568_right.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box27686_27_gram1580_run0 : Option (Grid 12) := box27686_27_gram1580_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1580_run0_eq : (box27686_27_gram1568_right.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_27_gram1580_run0 := by decide +kernel

private theorem box27686_27_gram1580_run : box27686_27_gram1568_right.bind (run row27686Orientation.signs 1 0x54a1) = box27686_27_gram1580_run0 :=
  box27686_27_gram1580_run0_eq

private def box27686_27_gram1580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1580_run0 0 0 1 7 (-39416545444152) false).map Grid.toRows)
private def box27686_27_gram1580_left : Option (Grid 12) := box27686_27_gram1580_leftRows.map Grid.ofRows
private theorem box27686_27_gram1580_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1580_run0 0 0 1 7 (-39416545444152) false = box27686_27_gram1580_left := by decide +kernel

private def box27686_27_gram1580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1580_run0 0 0 1 7 (-39416545444152) true).map Grid.toRows)
private def box27686_27_gram1580_right : Option (Grid 12) := box27686_27_gram1580_rightRows.map Grid.ofRows
private theorem box27686_27_gram1580_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1580_run0 0 0 1 7 (-39416545444152) true = box27686_27_gram1580_right := by decide +kernel

private def box27686_27_gram1581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1580_left.bind (run row27686Orientation.signs 13 0x40317653637254714371327043a787a387a175a1a471a3717031))).map Grid.toRows)
private def box27686_27_gram1581_run0 : Option (Grid 12) := box27686_27_gram1581_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1581_run0_eq : (box27686_27_gram1580_left.bind (run row27686Orientation.signs 13 0x40317653637254714371327043a787a387a175a1a471a3717031)) = box27686_27_gram1581_run0 := by decide +kernel

private theorem box27686_27_gram1581_run : box27686_27_gram1580_left.bind (run row27686Orientation.signs 13 0x40317653637254714371327043a787a387a175a1a471a3717031) = box27686_27_gram1581_run0 :=
  box27686_27_gram1581_run0_eq

private def box27686_27_gram1581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1581_run0 0 0 3 7 (73526531741824) false).map Grid.toRows)
private def box27686_27_gram1581_left : Option (Grid 12) := box27686_27_gram1581_leftRows.map Grid.ofRows
private theorem box27686_27_gram1581_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1581_run0 0 0 3 7 (73526531741824) false = box27686_27_gram1581_left := by decide +kernel

private def box27686_27_gram1581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1581_run0 0 0 3 7 (73526531741824) true).map Grid.toRows)
private def box27686_27_gram1581_right : Option (Grid 12) := box27686_27_gram1581_rightRows.map Grid.ofRows
private theorem box27686_27_gram1581_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1581_run0 0 0 3 7 (73526531741824) true = box27686_27_gram1581_right := by decide +kernel

private def box27686_27_gram1582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1581_left.bind (run row27686Orientation.signs 32 0x409898b698a3a382967182618621762186b996b8617597838273807387a184a19671862176219840617581938273975387a184a19541762184a0a940984061a584938193a9839783a27321738073a653765391436352534140313270984084a743a787a35273a07380736372a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram1582_run0 : Option (Grid 12) := box27686_27_gram1582_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1582_run0_eq : (box27686_27_gram1581_left.bind (run row27686Orientation.signs 32 0x409898b698a3a382967182618621762186b996b8617597838273807387a184a19671862176219840617581938273975387a184a19541762184a0a940984061a584938193a9839783a27321738073a653765391436352534140313270984084a743a787a35273a07380736372a3715371437170313270)) = box27686_27_gram1582_run0 := by decide +kernel

private def box27686_27_gram1582_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1582_run0.bind (run row27686Orientation.signs 27 0x409898b698a3a382967182618621762186b996b8617597838273807387a184a19671862176219840617581938273975387a184a19541))).map Grid.toRows)
private def box27686_27_gram1582_run32 : Option (Grid 12) := box27686_27_gram1582_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1582_run32_eq : (box27686_27_gram1582_run0.bind (run row27686Orientation.signs 27 0x409898b698a3a382967182618621762186b996b8617597838273807387a184a19671862176219840617581938273975387a184a19541)) = box27686_27_gram1582_run32 := by decide +kernel

private theorem box27686_27_gram1582_run : box27686_27_gram1581_left.bind (run row27686Orientation.signs 59 0x409898b698a3a382967182618621762186b996b8617597838273807387a184a19671862176219840617581938273975387a184a19541762184a0a940984061a584938193a9839783a27321738073a653765391436352534140313270984084a743a787a35273a07380736372a3715371437170313270) = box27686_27_gram1582_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x409898b698a3a382967182618621762186b996b8617597838273807387a184a19671862176219840617581938273975387a184a19541762184a0a940984061a584938193a9839783a27321738073a653765391436352534140313270984084a743a787a35273a07380736372a3715371437170313270 box27686_27_gram1582_run0_eq (box27686_27_gram1582_run32_eq)

def box27686_27_gram1582 : Tree 12 := .close 59 0x409898b698a3a382967182618621762186b996b8617597838273807387a184a19671862176219840617581938273975387a184a19541762184a0a940984061a584938193a9839783a27321738073a653765391436352534140313270984084a743a787a35273a07380736372a3715371437170313270
private theorem box27686_27_gram1582_checked : box27686_27_gram1582.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1581_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1582_run (by decide +kernel)

private def box27686_27_gram1583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1581_right.bind (run row27686Orientation.signs 32 0x96b898b696718671762186b996b861759671862176216175762161a598a3a621984061a59783827380739753765387a184a19541a621a94061a584938193a983a2732173a65391436352403184a03270984084a743a787a35273a07380736372a072a371537170313270))).map Grid.toRows)
private def box27686_27_gram1583_run0 : Option (Grid 12) := box27686_27_gram1583_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1583_run0_eq : (box27686_27_gram1581_right.bind (run row27686Orientation.signs 32 0x96b898b696718671762186b996b861759671862176216175762161a598a3a621984061a59783827380739753765387a184a19541a621a94061a584938193a983a2732173a65391436352403184a03270984084a743a787a35273a07380736372a072a371537170313270)) = box27686_27_gram1583_run0 := by decide +kernel

private def box27686_27_gram1583_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1583_run0.bind (run row27686Orientation.signs 21 0x96b898b696718671762186b996b861759671862176216175762161a598a3a621984061a5978382738073))).map Grid.toRows)
private def box27686_27_gram1583_run32 : Option (Grid 12) := box27686_27_gram1583_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1583_run32_eq : (box27686_27_gram1583_run0.bind (run row27686Orientation.signs 21 0x96b898b696718671762186b996b861759671862176216175762161a598a3a621984061a5978382738073)) = box27686_27_gram1583_run32 := by decide +kernel

private theorem box27686_27_gram1583_run : box27686_27_gram1581_right.bind (run row27686Orientation.signs 53 0x96b898b696718671762186b996b861759671862176216175762161a598a3a621984061a59783827380739753765387a184a19541a621a94061a584938193a983a2732173a65391436352403184a03270984084a743a787a35273a07380736372a072a371537170313270) = box27686_27_gram1583_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x96b898b696718671762186b996b861759671862176216175762161a598a3a621984061a59783827380739753765387a184a19541a621a94061a584938193a983a2732173a65391436352403184a03270984084a743a787a35273a07380736372a072a371537170313270 box27686_27_gram1583_run0_eq (box27686_27_gram1583_run32_eq)

def box27686_27_gram1583 : Tree 12 := .close 53 0x96b898b696718671762186b996b861759671862176216175762161a598a3a621984061a59783827380739753765387a184a19541a621a94061a584938193a983a2732173a65391436352403184a03270984084a743a787a35273a07380736372a072a371537170313270
private theorem box27686_27_gram1583_checked : box27686_27_gram1583.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1581_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1583_run (by decide +kernel)

def box27686_27_gram1581 : Tree 12 := .split 13 0x40317653637254714371327043a787a387a175a1a471a3717031 3 7 (73526531741824) box27686_27_gram1582 box27686_27_gram1583
private theorem box27686_27_gram1581_checked : box27686_27_gram1581.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1580_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1581_run box27686_27_gram1581_left_eq box27686_27_gram1581_right_eq box27686_27_gram1582_checked box27686_27_gram1583_checked

private def box27686_27_gram1584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1580_right.bind (run row27686Orientation.signs 8 0x637254715371327075a1a47143717031))).map Grid.toRows)
private def box27686_27_gram1584_run0 : Option (Grid 12) := box27686_27_gram1584_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1584_run0_eq : (box27686_27_gram1580_right.bind (run row27686Orientation.signs 8 0x637254715371327075a1a47143717031)) = box27686_27_gram1584_run0 := by decide +kernel

private theorem box27686_27_gram1584_run : box27686_27_gram1580_right.bind (run row27686Orientation.signs 8 0x637254715371327075a1a47143717031) = box27686_27_gram1584_run0 :=
  box27686_27_gram1584_run0_eq

private def box27686_27_gram1584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1584_run0 0 0 3 7 (73526531741824) false).map Grid.toRows)
private def box27686_27_gram1584_left : Option (Grid 12) := box27686_27_gram1584_leftRows.map Grid.ofRows
private theorem box27686_27_gram1584_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1584_run0 0 0 3 7 (73526531741824) false = box27686_27_gram1584_left := by decide +kernel

private def box27686_27_gram1584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1584_run0 0 0 3 7 (73526531741824) true).map Grid.toRows)
private def box27686_27_gram1584_right : Option (Grid 12) := box27686_27_gram1584_rightRows.map Grid.ofRows
private theorem box27686_27_gram1584_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1584_run0 0 0 3 7 (73526531741824) true = box27686_27_gram1584_right := by decide +kernel

private def box27686_27_gram1585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1584_left.bind (run row27686Orientation.signs 32 0x96b861752173867176219840321061752173807387a184a17621321061758173217387a17621321084a761758173217387a17621817387a1817387a18173975387a19541321061a581732173a65376539143635287a14031327043a787a35273a072a37153717031))).map Grid.toRows)
private def box27686_27_gram1585_run0 : Option (Grid 12) := box27686_27_gram1585_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1585_run0_eq : (box27686_27_gram1584_left.bind (run row27686Orientation.signs 32 0x96b861752173867176219840321061752173807387a184a17621321061758173217387a17621321084a761758173217387a17621817387a1817387a18173975387a19541321061a581732173a65376539143635287a14031327043a787a35273a072a37153717031)) = box27686_27_gram1585_run0 := by decide +kernel

private def box27686_27_gram1585_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1585_run0.bind (run row27686Orientation.signs 20 0x96b861752173867176219840321061752173807387a184a17621321061758173217387a176213210))).map Grid.toRows)
private def box27686_27_gram1585_run32 : Option (Grid 12) := box27686_27_gram1585_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1585_run32_eq : (box27686_27_gram1585_run0.bind (run row27686Orientation.signs 20 0x96b861752173867176219840321061752173807387a184a17621321061758173217387a176213210)) = box27686_27_gram1585_run32 := by decide +kernel

private theorem box27686_27_gram1585_run : box27686_27_gram1584_left.bind (run row27686Orientation.signs 52 0x96b861752173867176219840321061752173807387a184a17621321061758173217387a17621321084a761758173217387a17621817387a1817387a18173975387a19541321061a581732173a65376539143635287a14031327043a787a35273a072a37153717031) = box27686_27_gram1585_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x96b861752173867176219840321061752173807387a184a17621321061758173217387a17621321084a761758173217387a17621817387a1817387a18173975387a19541321061a581732173a65376539143635287a14031327043a787a35273a072a37153717031 box27686_27_gram1585_run0_eq (box27686_27_gram1585_run32_eq)

private def box27686_27_gram1585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1585_run32 0 0 1 10 (112947225877595) false).map Grid.toRows)
private def box27686_27_gram1585_left : Option (Grid 12) := box27686_27_gram1585_leftRows.map Grid.ofRows
private theorem box27686_27_gram1585_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1585_run32 0 0 1 10 (112947225877595) false = box27686_27_gram1585_left := by decide +kernel

private def box27686_27_gram1585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1585_run32 0 0 1 10 (112947225877595) true).map Grid.toRows)
private def box27686_27_gram1585_right : Option (Grid 12) := box27686_27_gram1585_rightRows.map Grid.ofRows
private theorem box27686_27_gram1585_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1585_run32 0 0 1 10 (112947225877595) true = box27686_27_gram1585_right := by decide +kernel

private def box27686_27_gram1586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1585_left.bind (run row27686Orientation.signs 28 0x70627681608186b996b898b661a59675978381738073975387a1a681967186715371954176219840a67561758173807387a175a184a154a1))).map Grid.toRows)
private def box27686_27_gram1586_run0 : Option (Grid 12) := box27686_27_gram1586_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1586_run0_eq : (box27686_27_gram1585_left.bind (run row27686Orientation.signs 28 0x70627681608186b996b898b661a59675978381738073975387a1a681967186715371954176219840a67561758173807387a175a184a154a1)) = box27686_27_gram1586_run0 := by decide +kernel

private theorem box27686_27_gram1586_run : box27686_27_gram1585_left.bind (run row27686Orientation.signs 28 0x70627681608186b996b898b661a59675978381738073975387a1a681967186715371954176219840a67561758173807387a175a184a154a1) = box27686_27_gram1586_run0 :=
  box27686_27_gram1586_run0_eq

def box27686_27_gram1586 : Tree 12 := .close 28 0x70627681608186b996b898b661a59675978381738073975387a1a681967186715371954176219840a67561758173807387a175a184a154a1
private theorem box27686_27_gram1586_checked : box27686_27_gram1586.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1585_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1586_run (by decide +kernel)

private def box27686_27_gram1587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1585_right.bind (run row27686Orientation.signs 32 0x10838072816287a1826186b996b898b696759783827381732173975387a186715371954132a0984096b898b69675617587a39783a2738173a0738073975387a175a184a154a196718671a471a3717621))).map Grid.toRows)
private def box27686_27_gram1587_run0 : Option (Grid 12) := box27686_27_gram1587_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1587_run0_eq : (box27686_27_gram1585_right.bind (run row27686Orientation.signs 32 0x10838072816287a1826186b996b898b696759783827381732173975387a186715371954132a0984096b898b69675617587a39783a2738173a0738073975387a175a184a154a196718671a471a3717621)) = box27686_27_gram1587_run0 := by decide +kernel

private def box27686_27_gram1587_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1587_run0.bind (run row27686Orientation.signs 8 0x10838072816287a1826186b996b898b6))).map Grid.toRows)
private def box27686_27_gram1587_run32 : Option (Grid 12) := box27686_27_gram1587_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1587_run32_eq : (box27686_27_gram1587_run0.bind (run row27686Orientation.signs 8 0x10838072816287a1826186b996b898b6)) = box27686_27_gram1587_run32 := by decide +kernel

private theorem box27686_27_gram1587_run : box27686_27_gram1585_right.bind (run row27686Orientation.signs 40 0x10838072816287a1826186b996b898b696759783827381732173975387a186715371954132a0984096b898b69675617587a39783a2738173a0738073975387a175a184a154a196718671a471a3717621) = box27686_27_gram1587_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x10838072816287a1826186b996b898b696759783827381732173975387a186715371954132a0984096b898b69675617587a39783a2738173a0738073975387a175a184a154a196718671a471a3717621 box27686_27_gram1587_run0_eq (box27686_27_gram1587_run32_eq)

def box27686_27_gram1587 : Tree 12 := .close 40 0x10838072816287a1826186b996b898b696759783827381732173975387a186715371954132a0984096b898b69675617587a39783a2738173a0738073975387a175a184a154a196718671a471a3717621
private theorem box27686_27_gram1587_checked : box27686_27_gram1587.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1585_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1587_run (by decide +kernel)

def box27686_27_gram1585 : Tree 12 := .split 52 0x96b861752173867176219840321061752173807387a184a17621321061758173217387a17621321084a761758173217387a17621817387a1817387a18173975387a19541321061a581732173a65376539143635287a14031327043a787a35273a072a37153717031 1 10 (112947225877595) box27686_27_gram1586 box27686_27_gram1587
private theorem box27686_27_gram1585_checked : box27686_27_gram1585.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1584_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1585_run box27686_27_gram1585_left_eq box27686_27_gram1585_right_eq box27686_27_gram1586_checked box27686_27_gram1587_checked

private def box27686_27_gram1588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1584_right.bind (run row27686Orientation.signs 32 0x6175762184a061758173807387a176216175817387a176216175817387a176216175817387a176216175817387a1762184a761a581732173a6537653914363524031327043a787a35273a073a07287a1a37170313270))).map Grid.toRows)
private def box27686_27_gram1588_run0 : Option (Grid 12) := box27686_27_gram1588_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1588_run0_eq : (box27686_27_gram1584_right.bind (run row27686Orientation.signs 32 0x6175762184a061758173807387a176216175817387a176216175817387a176216175817387a176216175817387a1762184a761a581732173a6537653914363524031327043a787a35273a073a07287a1a37170313270)) = box27686_27_gram1588_run0 := by decide +kernel

private def box27686_27_gram1588_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1588_run0.bind (run row27686Orientation.signs 11 0x6175762184a061758173807387a176216175817387a1))).map Grid.toRows)
private def box27686_27_gram1588_run32 : Option (Grid 12) := box27686_27_gram1588_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1588_run32_eq : (box27686_27_gram1588_run0.bind (run row27686Orientation.signs 11 0x6175762184a061758173807387a176216175817387a1)) = box27686_27_gram1588_run32 := by decide +kernel

private theorem box27686_27_gram1588_run : box27686_27_gram1584_right.bind (run row27686Orientation.signs 43 0x6175762184a061758173807387a176216175817387a176216175817387a176216175817387a176216175817387a1762184a761a581732173a6537653914363524031327043a787a35273a073a07287a1a37170313270) = box27686_27_gram1588_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x6175762184a061758173807387a176216175817387a176216175817387a176216175817387a176216175817387a1762184a761a581732173a6537653914363524031327043a787a35273a073a07287a1a37170313270 box27686_27_gram1588_run0_eq (box27686_27_gram1588_run32_eq)

private def box27686_27_gram1588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1588_run32 0 0 1 10 (112947225877595) false).map Grid.toRows)
private def box27686_27_gram1588_left : Option (Grid 12) := box27686_27_gram1588_leftRows.map Grid.ofRows
private theorem box27686_27_gram1588_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1588_run32 0 0 1 10 (112947225877595) false = box27686_27_gram1588_left := by decide +kernel

private def box27686_27_gram1588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1588_run32 0 0 1 10 (112947225877595) true).map Grid.toRows)
private def box27686_27_gram1588_right : Option (Grid 12) := box27686_27_gram1588_rightRows.map Grid.ofRows
private theorem box27686_27_gram1588_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1588_run32 0 0 1 10 (112947225877595) true = box27686_27_gram1588_right := by decide +kernel

private def box27686_27_gram1589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1588_left.bind (run row27686Orientation.signs 32 0x63b8b39898b696759783637287a1768186719541984086b996b898b6967561759783817380739753914387a184a186715371405195417621984096b843a7617587a381738073507387a175a184a154a150a18671a471a3719840))).map Grid.toRows)
private def box27686_27_gram1589_run0 : Option (Grid 12) := box27686_27_gram1589_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1589_run0_eq : (box27686_27_gram1588_left.bind (run row27686Orientation.signs 32 0x63b8b39898b696759783637287a1768186719541984086b996b898b6967561759783817380739753914387a184a186715371405195417621984096b843a7617587a381738073507387a175a184a154a150a18671a471a3719840)) = box27686_27_gram1589_run0 := by decide +kernel

private def box27686_27_gram1589_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1589_run0.bind (run row27686Orientation.signs 13 0x63b8b39898b696759783637287a1768186719541984086b996b8))).map Grid.toRows)
private def box27686_27_gram1589_run32 : Option (Grid 12) := box27686_27_gram1589_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1589_run32_eq : (box27686_27_gram1589_run0.bind (run row27686Orientation.signs 13 0x63b8b39898b696759783637287a1768186719541984086b996b8)) = box27686_27_gram1589_run32 := by decide +kernel

private theorem box27686_27_gram1589_run : box27686_27_gram1588_left.bind (run row27686Orientation.signs 45 0x63b8b39898b696759783637287a1768186719541984086b996b898b6967561759783817380739753914387a184a186715371405195417621984096b843a7617587a381738073507387a175a184a154a150a18671a471a3719840) = box27686_27_gram1589_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x63b8b39898b696759783637287a1768186719541984086b996b898b6967561759783817380739753914387a184a186715371405195417621984096b843a7617587a381738073507387a175a184a154a150a18671a471a3719840 box27686_27_gram1589_run0_eq (box27686_27_gram1589_run32_eq)

def box27686_27_gram1589 : Tree 12 := .close 45 0x63b8b39898b696759783637287a1768186719541984086b996b898b6967561759783817380739753914387a184a186715371405195417621984096b843a7617587a381738073507387a175a184a154a150a18671a471a3719840
private theorem box27686_27_gram1589_checked : box27686_27_gram1589.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1588_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1589_run (by decide +kernel)

private def box27686_27_gram1590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1588_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696759783867163717621984086b996b898b696759783817321738073975387a18671537195414031762132a0984096b843a7617587a3a27375a184a154a18671a471a3719840))).map Grid.toRows)
private def box27686_27_gram1590_run0 : Option (Grid 12) := box27686_27_gram1590_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1590_run0_eq : (box27686_27_gram1588_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696759783867163717621984086b996b898b696759783817321738073975387a18671537195414031762132a0984096b843a7617587a3a27375a184a154a18671a471a3719840)) = box27686_27_gram1590_run0 := by decide +kernel

private def box27686_27_gram1590_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1590_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967597838671))).map Grid.toRows)
private def box27686_27_gram1590_run32 : Option (Grid 12) := box27686_27_gram1590_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1590_run32_eq : (box27686_27_gram1590_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967597838671)) = box27686_27_gram1590_run32 := by decide +kernel

private theorem box27686_27_gram1590_run : box27686_27_gram1588_right.bind (run row27686Orientation.signs 39 0x63b996b8b39898b696759783867163717621984086b996b898b696759783817321738073975387a18671537195414031762132a0984096b843a7617587a3a27375a184a154a18671a471a3719840) = box27686_27_gram1590_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x63b996b8b39898b696759783867163717621984086b996b898b696759783817321738073975387a18671537195414031762132a0984096b843a7617587a3a27375a184a154a18671a471a3719840 box27686_27_gram1590_run0_eq (box27686_27_gram1590_run32_eq)

def box27686_27_gram1590 : Tree 12 := .close 39 0x63b996b8b39898b696759783867163717621984086b996b898b696759783817321738073975387a18671537195414031762132a0984096b843a7617587a3a27375a184a154a18671a471a3719840
private theorem box27686_27_gram1590_checked : box27686_27_gram1590.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1588_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1590_run (by decide +kernel)

def box27686_27_gram1588 : Tree 12 := .split 43 0x6175762184a061758173807387a176216175817387a176216175817387a176216175817387a176216175817387a1762184a761a581732173a6537653914363524031327043a787a35273a073a07287a1a37170313270 1 10 (112947225877595) box27686_27_gram1589 box27686_27_gram1590
private theorem box27686_27_gram1588_checked : box27686_27_gram1588.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1584_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1588_run box27686_27_gram1588_left_eq box27686_27_gram1588_right_eq box27686_27_gram1589_checked box27686_27_gram1590_checked

def box27686_27_gram1584 : Tree 12 := .split 8 0x637254715371327075a1a47143717031 3 7 (73526531741824) box27686_27_gram1585 box27686_27_gram1588
private theorem box27686_27_gram1584_checked : box27686_27_gram1584.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1580_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1584_run box27686_27_gram1584_left_eq box27686_27_gram1584_right_eq box27686_27_gram1585_checked box27686_27_gram1588_checked

def box27686_27_gram1580 : Tree 12 := .split 1 0x54a1 1 7 (-39416545444152) box27686_27_gram1581 box27686_27_gram1584
private theorem box27686_27_gram1580_checked : box27686_27_gram1580.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1568_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1580_run box27686_27_gram1580_left_eq box27686_27_gram1580_right_eq box27686_27_gram1581_checked box27686_27_gram1584_checked

def box27686_27_gram1568 : Tree 12 := .split 2 0x87a3a371 1 10 (107299416468302) box27686_27_gram1569 box27686_27_gram1580
theorem box27686_27_gram1568_checked : box27686_27_gram1568.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1567_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1568_run box27686_27_gram1568_left_eq box27686_27_gram1568_right_eq box27686_27_gram1569_checked box27686_27_gram1580_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
