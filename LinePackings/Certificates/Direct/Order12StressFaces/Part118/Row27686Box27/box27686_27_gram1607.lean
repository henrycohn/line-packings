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
private theorem box27686_27_gram1607_run : box27686_27_gram1591_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1591_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1591_right

private def box27686_27_gram1607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1591_right 0 0 1 7 (-39416545444152) false).map Grid.toRows)
private def box27686_27_gram1607_left : Option (Grid 12) := box27686_27_gram1607_leftRows.map Grid.ofRows
private theorem box27686_27_gram1607_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1591_right 0 0 1 7 (-39416545444152) false = box27686_27_gram1607_left := by decide +kernel

private def box27686_27_gram1607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1591_right 0 0 1 7 (-39416545444152) true).map Grid.toRows)
private def box27686_27_gram1607_right : Option (Grid 12) := box27686_27_gram1607_rightRows.map Grid.ofRows
private theorem box27686_27_gram1607_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1591_right 0 0 1 7 (-39416545444152) true = box27686_27_gram1607_right := by decide +kernel

private def box27686_27_gram1608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1607_left.bind (run row27686Orientation.signs 7 0x403184a743a787a375a1a471a371))).map Grid.toRows)
private def box27686_27_gram1608_run0 : Option (Grid 12) := box27686_27_gram1608_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1608_run0_eq : (box27686_27_gram1607_left.bind (run row27686Orientation.signs 7 0x403184a743a787a375a1a471a371)) = box27686_27_gram1608_run0 := by decide +kernel

private theorem box27686_27_gram1608_run : box27686_27_gram1607_left.bind (run row27686Orientation.signs 7 0x403184a743a787a375a1a471a371) = box27686_27_gram1608_run0 :=
  box27686_27_gram1608_run0_eq

private def box27686_27_gram1608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1608_run0 0 0 3 7 (85303353836932) false).map Grid.toRows)
private def box27686_27_gram1608_left : Option (Grid 12) := box27686_27_gram1608_leftRows.map Grid.ofRows
private theorem box27686_27_gram1608_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1608_run0 0 0 3 7 (85303353836932) false = box27686_27_gram1608_left := by decide +kernel

private def box27686_27_gram1608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1608_run0 0 0 3 7 (85303353836932) true).map Grid.toRows)
private def box27686_27_gram1608_right : Option (Grid 12) := box27686_27_gram1608_rightRows.map Grid.ofRows
private theorem box27686_27_gram1608_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1608_run0 0 0 3 7 (85303353836932) true = box27686_27_gram1608_right := by decide +kernel

private def box27686_27_gram1609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1608_left.bind (run row27686Orientation.signs 17 0x98408493217380736372403184a03270984087a3a0738073a072a371537143717031))).map Grid.toRows)
private def box27686_27_gram1609_run0 : Option (Grid 12) := box27686_27_gram1609_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1609_run0_eq : (box27686_27_gram1608_left.bind (run row27686Orientation.signs 17 0x98408493217380736372403184a03270984087a3a0738073a072a371537143717031)) = box27686_27_gram1609_run0 := by decide +kernel

private theorem box27686_27_gram1609_run : box27686_27_gram1608_left.bind (run row27686Orientation.signs 17 0x98408493217380736372403184a03270984087a3a0738073a072a371537143717031) = box27686_27_gram1609_run0 :=
  box27686_27_gram1609_run0_eq

private def box27686_27_gram1609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1609_run0 0 0 1 10 (112947225877595) false).map Grid.toRows)
private def box27686_27_gram1609_left : Option (Grid 12) := box27686_27_gram1609_leftRows.map Grid.ofRows
private theorem box27686_27_gram1609_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1609_run0 0 0 1 10 (112947225877595) false = box27686_27_gram1609_left := by decide +kernel

private def box27686_27_gram1609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1609_run0 0 0 1 10 (112947225877595) true).map Grid.toRows)
private def box27686_27_gram1609_right : Option (Grid 12) := box27686_27_gram1609_rightRows.map Grid.ofRows
private theorem box27686_27_gram1609_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1609_run0 0 0 1 10 (112947225877595) true = box27686_27_gram1609_right := by decide +kernel

private def box27686_27_gram1610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1609_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762196b88675617598a3975387a195719541854186217621a94061a58493819397838573a65376539143635253718273527375a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram1610_run0 : Option (Grid 12) := box27686_27_gram1610_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1610_run0_eq : (box27686_27_gram1609_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762196b88675617598a3975387a195719541854186217621a94061a58493819397838573a65376539143635253718273527375a154a1a471a371)) = box27686_27_gram1610_run0 := by decide +kernel

private def box27686_27_gram1610_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1610_run0.bind (run row27686Orientation.signs 4 0x63b996b8b39898b6))).map Grid.toRows)
private def box27686_27_gram1610_run32 : Option (Grid 12) := box27686_27_gram1610_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1610_run32_eq : (box27686_27_gram1610_run0.bind (run row27686Orientation.signs 4 0x63b996b8b39898b6)) = box27686_27_gram1610_run32 := by decide +kernel

private theorem box27686_27_gram1610_run : box27686_27_gram1609_left.bind (run row27686Orientation.signs 36 0x63b996b8b39898b6967563758671762196b88675617598a3975387a195719541854186217621a94061a58493819397838573a65376539143635253718273527375a154a1a471a371) = box27686_27_gram1610_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x63b996b8b39898b6967563758671762196b88675617598a3975387a195719541854186217621a94061a58493819397838573a65376539143635253718273527375a154a1a471a371 box27686_27_gram1610_run0_eq (box27686_27_gram1610_run32_eq)

def box27686_27_gram1610 : Tree 12 := .close 36 0x63b996b8b39898b6967563758671762196b88675617598a3975387a195719541854186217621a94061a58493819397838573a65376539143635253718273527375a154a1a471a371
private theorem box27686_27_gram1610_checked : box27686_27_gram1610.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1609_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1610_run (by decide +kernel)

private def box27686_27_gram1611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1609_right.bind (run row27686Orientation.signs 32 0x218681a5617521656182856286718261762186b996b89675617598a3975396719571954186217621a94061a581939783857382735273a653765391436352537143a787a3a9835273a07375a154a182a1a471a371))).map Grid.toRows)
private def box27686_27_gram1611_run0 : Option (Grid 12) := box27686_27_gram1611_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1611_run0_eq : (box27686_27_gram1609_right.bind (run row27686Orientation.signs 32 0x218681a5617521656182856286718261762186b996b89675617598a3975396719571954186217621a94061a581939783857382735273a653765391436352537143a787a3a9835273a07375a154a182a1a471a371)) = box27686_27_gram1611_run0 := by decide +kernel

private def box27686_27_gram1611_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1611_run0.bind (run row27686Orientation.signs 10 0x218681a5617521656182856286718261762186b9))).map Grid.toRows)
private def box27686_27_gram1611_run32 : Option (Grid 12) := box27686_27_gram1611_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1611_run32_eq : (box27686_27_gram1611_run0.bind (run row27686Orientation.signs 10 0x218681a5617521656182856286718261762186b9)) = box27686_27_gram1611_run32 := by decide +kernel

private theorem box27686_27_gram1611_run : box27686_27_gram1609_right.bind (run row27686Orientation.signs 42 0x218681a5617521656182856286718261762186b996b89675617598a3975396719571954186217621a94061a581939783857382735273a653765391436352537143a787a3a9835273a07375a154a182a1a471a371) = box27686_27_gram1611_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x218681a5617521656182856286718261762186b996b89675617598a3975396719571954186217621a94061a581939783857382735273a653765391436352537143a787a3a9835273a07375a154a182a1a471a371 box27686_27_gram1611_run0_eq (box27686_27_gram1611_run32_eq)

def box27686_27_gram1611 : Tree 12 := .close 42 0x218681a5617521656182856286718261762186b996b89675617598a3975396719571954186217621a94061a581939783857382735273a653765391436352537143a787a3a9835273a07375a154a182a1a471a371
private theorem box27686_27_gram1611_checked : box27686_27_gram1611.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1609_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1611_run (by decide +kernel)

def box27686_27_gram1609 : Tree 12 := .split 17 0x98408493217380736372403184a03270984087a3a0738073a072a371537143717031 1 10 (112947225877595) box27686_27_gram1610 box27686_27_gram1611
private theorem box27686_27_gram1609_checked : box27686_27_gram1609.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1608_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1609_run box27686_27_gram1609_left_eq box27686_27_gram1609_right_eq box27686_27_gram1610_checked box27686_27_gram1611_checked

private def box27686_27_gram1612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1608_right.bind (run row27686Orientation.signs 14 0x63727653637298402173403184a03270a0738073a072537143717031))).map Grid.toRows)
private def box27686_27_gram1612_run0 : Option (Grid 12) := box27686_27_gram1612_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1612_run0_eq : (box27686_27_gram1608_right.bind (run row27686Orientation.signs 14 0x63727653637298402173403184a03270a0738073a072537143717031)) = box27686_27_gram1612_run0 := by decide +kernel

private theorem box27686_27_gram1612_run : box27686_27_gram1608_right.bind (run row27686Orientation.signs 14 0x63727653637298402173403184a03270a0738073a072537143717031) = box27686_27_gram1612_run0 :=
  box27686_27_gram1612_run0_eq

private def box27686_27_gram1612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1612_run0 0 0 1 10 (112947225877595) false).map Grid.toRows)
private def box27686_27_gram1612_left : Option (Grid 12) := box27686_27_gram1612_leftRows.map Grid.ofRows
private theorem box27686_27_gram1612_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1612_run0 0 0 1 10 (112947225877595) false = box27686_27_gram1612_left := by decide +kernel

private def box27686_27_gram1612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1612_run0 0 0 1 10 (112947225877595) true).map Grid.toRows)
private def box27686_27_gram1612_right : Option (Grid 12) := box27686_27_gram1612_rightRows.map Grid.ofRows
private theorem box27686_27_gram1612_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1612_run0 0 0 1 10 (112947225877595) true = box27686_27_gram1612_right := by decide +kernel

private def box27686_27_gram1613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1612_left.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762196b88675617598a385739753954186217621a94061a5819397838273a653765391436352537187a3a983527375a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram1613_run0 : Option (Grid 12) := box27686_27_gram1613_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1613_run0_eq : (box27686_27_gram1612_left.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762196b88675617598a385739753954186217621a94061a5819397838273a653765391436352537187a3a983527375a154a1a471a371)) = box27686_27_gram1613_run0 := by decide +kernel

private theorem box27686_27_gram1613_run : box27686_27_gram1612_left.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762196b88675617598a385739753954186217621a94061a5819397838273a653765391436352537187a3a983527375a154a1a471a371) = box27686_27_gram1613_run0 :=
  box27686_27_gram1613_run0_eq

def box27686_27_gram1613 : Tree 12 := .close 32 0x86b996b898b696758671762196b88675617598a385739753954186217621a94061a5819397838273a653765391436352537187a3a983527375a154a1a471a371
private theorem box27686_27_gram1613_checked : box27686_27_gram1613.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1612_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1613_run (by decide +kernel)

private def box27686_27_gram1614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1612_right.bind (run row27686Orientation.signs 32 0x90a898b696758671762121a0a94086b996b896758675617598a385738073975387a185a19571a0519541503186217621a94061a58193978382735073a6537653914363525371403143a787a3a983a2735273a07375a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram1614_run0 : Option (Grid 12) := box27686_27_gram1614_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1614_run0_eq : (box27686_27_gram1612_right.bind (run row27686Orientation.signs 32 0x90a898b696758671762121a0a94086b996b896758675617598a385738073975387a185a19571a0519541503186217621a94061a58193978382735073a6537653914363525371403143a787a3a983a2735273a07375a154a1a471a371)) = box27686_27_gram1614_run0 := by decide +kernel

private def box27686_27_gram1614_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1614_run0.bind (run row27686Orientation.signs 14 0x90a898b696758671762121a0a94086b996b896758675617598a38573))).map Grid.toRows)
private def box27686_27_gram1614_run32 : Option (Grid 12) := box27686_27_gram1614_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1614_run32_eq : (box27686_27_gram1614_run0.bind (run row27686Orientation.signs 14 0x90a898b696758671762121a0a94086b996b896758675617598a38573)) = box27686_27_gram1614_run32 := by decide +kernel

private theorem box27686_27_gram1614_run : box27686_27_gram1612_right.bind (run row27686Orientation.signs 46 0x90a898b696758671762121a0a94086b996b896758675617598a385738073975387a185a19571a0519541503186217621a94061a58193978382735073a6537653914363525371403143a787a3a983a2735273a07375a154a1a471a371) = box27686_27_gram1614_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x90a898b696758671762121a0a94086b996b896758675617598a385738073975387a185a19571a0519541503186217621a94061a58193978382735073a6537653914363525371403143a787a3a983a2735273a07375a154a1a471a371 box27686_27_gram1614_run0_eq (box27686_27_gram1614_run32_eq)

def box27686_27_gram1614 : Tree 12 := .close 46 0x90a898b696758671762121a0a94086b996b896758675617598a385738073975387a185a19571a0519541503186217621a94061a58193978382735073a6537653914363525371403143a787a3a983a2735273a07375a154a1a471a371
private theorem box27686_27_gram1614_checked : box27686_27_gram1614.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1612_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1614_run (by decide +kernel)

def box27686_27_gram1612 : Tree 12 := .split 14 0x63727653637298402173403184a03270a0738073a072537143717031 1 10 (112947225877595) box27686_27_gram1613 box27686_27_gram1614
private theorem box27686_27_gram1612_checked : box27686_27_gram1612.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1608_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1612_run box27686_27_gram1612_left_eq box27686_27_gram1612_right_eq box27686_27_gram1613_checked box27686_27_gram1614_checked

def box27686_27_gram1608 : Tree 12 := .split 7 0x403184a743a787a375a1a471a371 3 7 (85303353836932) box27686_27_gram1609 box27686_27_gram1612
private theorem box27686_27_gram1608_checked : box27686_27_gram1608.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1607_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1608_run box27686_27_gram1608_left_eq box27686_27_gram1608_right_eq box27686_27_gram1609_checked box27686_27_gram1612_checked

private def box27686_27_gram1615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1607_right.bind (run row27686Orientation.signs 4 0x547175a1a4717031))).map Grid.toRows)
private def box27686_27_gram1615_run0 : Option (Grid 12) := box27686_27_gram1615_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1615_run0_eq : (box27686_27_gram1607_right.bind (run row27686Orientation.signs 4 0x547175a1a4717031)) = box27686_27_gram1615_run0 := by decide +kernel

private theorem box27686_27_gram1615_run : box27686_27_gram1607_right.bind (run row27686Orientation.signs 4 0x547175a1a4717031) = box27686_27_gram1615_run0 :=
  box27686_27_gram1615_run0_eq

private def box27686_27_gram1615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1615_run0 0 0 3 7 (85303353836932) false).map Grid.toRows)
private def box27686_27_gram1615_left : Option (Grid 12) := box27686_27_gram1615_leftRows.map Grid.ofRows
private theorem box27686_27_gram1615_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1615_run0 0 0 3 7 (85303353836932) false = box27686_27_gram1615_left := by decide +kernel

private def box27686_27_gram1615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1615_run0 0 0 3 7 (85303353836932) true).map Grid.toRows)
private def box27686_27_gram1615_right : Option (Grid 12) := box27686_27_gram1615_rightRows.map Grid.ofRows
private theorem box27686_27_gram1615_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1615_run0 0 0 3 7 (85303353836932) true = box27686_27_gram1615_right := by decide +kernel

private def box27686_27_gram1616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1615_left.bind (run row27686Orientation.signs 32 0x617576216175762198406175817387a1762184a061a5817321738073a65376539143635287a18471405150313270632043a787a35273a0735073a0726072a371537170313270))).map Grid.toRows)
private def box27686_27_gram1616_run0 : Option (Grid 12) := box27686_27_gram1616_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1616_run0_eq : (box27686_27_gram1615_left.bind (run row27686Orientation.signs 32 0x617576216175762198406175817387a1762184a061a5817321738073a65376539143635287a18471405150313270632043a787a35273a0735073a0726072a371537170313270)) = box27686_27_gram1616_run0 := by decide +kernel

private def box27686_27_gram1616_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1616_run0.bind (run row27686Orientation.signs 3 0x617576216175))).map Grid.toRows)
private def box27686_27_gram1616_run32 : Option (Grid 12) := box27686_27_gram1616_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1616_run32_eq : (box27686_27_gram1616_run0.bind (run row27686Orientation.signs 3 0x617576216175)) = box27686_27_gram1616_run32 := by decide +kernel

private theorem box27686_27_gram1616_run : box27686_27_gram1615_left.bind (run row27686Orientation.signs 35 0x617576216175762198406175817387a1762184a061a5817321738073a65376539143635287a18471405150313270632043a787a35273a0735073a0726072a371537170313270) = box27686_27_gram1616_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x617576216175762198406175817387a1762184a061a5817321738073a65376539143635287a18471405150313270632043a787a35273a0735073a0726072a371537170313270 box27686_27_gram1616_run0_eq (box27686_27_gram1616_run32_eq)

private def box27686_27_gram1616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1616_run32 0 0 1 10 (112947225877595) false).map Grid.toRows)
private def box27686_27_gram1616_left : Option (Grid 12) := box27686_27_gram1616_leftRows.map Grid.ofRows
private theorem box27686_27_gram1616_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1616_run32 0 0 1 10 (112947225877595) false = box27686_27_gram1616_left := by decide +kernel

private def box27686_27_gram1616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1616_run32 0 0 1 10 (112947225877595) true).map Grid.toRows)
private def box27686_27_gram1616_right : Option (Grid 12) := box27686_27_gram1616_rightRows.map Grid.ofRows
private theorem box27686_27_gram1616_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1616_run32 0 0 1 10 (112947225877595) true = box27686_27_gram1616_right := by decide +kernel

private def box27686_27_gram1617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1616_left.bind (run row27686Orientation.signs 25 0x70627681608186b996b898b69675617597838073975387a1867195417621984096b861758173807387a175a184a154a18671))).map Grid.toRows)
private def box27686_27_gram1617_run0 : Option (Grid 12) := box27686_27_gram1617_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1617_run0_eq : (box27686_27_gram1616_left.bind (run row27686Orientation.signs 25 0x70627681608186b996b898b69675617597838073975387a1867195417621984096b861758173807387a175a184a154a18671)) = box27686_27_gram1617_run0 := by decide +kernel

private theorem box27686_27_gram1617_run : box27686_27_gram1616_left.bind (run row27686Orientation.signs 25 0x70627681608186b996b898b69675617597838073975387a1867195417621984096b861758173807387a175a184a154a18671) = box27686_27_gram1617_run0 :=
  box27686_27_gram1617_run0_eq

def box27686_27_gram1617 : Tree 12 := .close 25 0x70627681608186b996b898b69675617597838073975387a1867195417621984096b861758173807387a175a184a154a18671
private theorem box27686_27_gram1617_checked : box27686_27_gram1617.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1616_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1617_run (by decide +kernel)

private def box27686_27_gram1618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1616_right.bind (run row27686Orientation.signs 30 0x70627681608186b996b898b696756175978381738073975387a18671537195417621984096b8617587a38173807387a175a184a154a18671a471a371))).map Grid.toRows)
private def box27686_27_gram1618_run0 : Option (Grid 12) := box27686_27_gram1618_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1618_run0_eq : (box27686_27_gram1616_right.bind (run row27686Orientation.signs 30 0x70627681608186b996b898b696756175978381738073975387a18671537195417621984096b8617587a38173807387a175a184a154a18671a471a371)) = box27686_27_gram1618_run0 := by decide +kernel

private theorem box27686_27_gram1618_run : box27686_27_gram1616_right.bind (run row27686Orientation.signs 30 0x70627681608186b996b898b696756175978381738073975387a18671537195417621984096b8617587a38173807387a175a184a154a18671a471a371) = box27686_27_gram1618_run0 :=
  box27686_27_gram1618_run0_eq

def box27686_27_gram1618 : Tree 12 := .close 30 0x70627681608186b996b898b696756175978381738073975387a18671537195417621984096b8617587a38173807387a175a184a154a18671a471a371
private theorem box27686_27_gram1618_checked : box27686_27_gram1618.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1616_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1618_run (by decide +kernel)

def box27686_27_gram1616 : Tree 12 := .split 35 0x617576216175762198406175817387a1762184a061a5817321738073a65376539143635287a18471405150313270632043a787a35273a0735073a0726072a371537170313270 1 10 (112947225877595) box27686_27_gram1617 box27686_27_gram1618
private theorem box27686_27_gram1616_checked : box27686_27_gram1616.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1615_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1616_run box27686_27_gram1616_left_eq box27686_27_gram1616_right_eq box27686_27_gram1617_checked box27686_27_gram1618_checked

private def box27686_27_gram1619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1615_right.bind (run row27686Orientation.signs 15 0x635263205273817321734031327084a743a787a3a0726072a37153717031))).map Grid.toRows)
private def box27686_27_gram1619_run0 : Option (Grid 12) := box27686_27_gram1619_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1619_run0_eq : (box27686_27_gram1615_right.bind (run row27686Orientation.signs 15 0x635263205273817321734031327084a743a787a3a0726072a37153717031)) = box27686_27_gram1619_run0 := by decide +kernel

private theorem box27686_27_gram1619_run : box27686_27_gram1615_right.bind (run row27686Orientation.signs 15 0x635263205273817321734031327084a743a787a3a0726072a37153717031) = box27686_27_gram1619_run0 :=
  box27686_27_gram1619_run0_eq

private def box27686_27_gram1619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1619_run0 0 0 1 10 (112947225877595) false).map Grid.toRows)
private def box27686_27_gram1619_left : Option (Grid 12) := box27686_27_gram1619_leftRows.map Grid.ofRows
private theorem box27686_27_gram1619_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1619_run0 0 0 1 10 (112947225877595) false = box27686_27_gram1619_left := by decide +kernel

private def box27686_27_gram1619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1619_run0 0 0 1 10 (112947225877595) true).map Grid.toRows)
private def box27686_27_gram1619_right : Option (Grid 12) := box27686_27_gram1619_rightRows.map Grid.ofRows
private theorem box27686_27_gram1619_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1619_run0 0 0 1 10 (112947225877595) true = box27686_27_gram1619_right := by decide +kernel

private def box27686_27_gram1620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1619_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621984086b996b89675617597838073975387a184a1867140519541503176219840617581738073914387a184a153714051762184a061a58173a07380735073a653765387a175a154a150a1a371))).map Grid.toRows)
private def box27686_27_gram1620_run0 : Option (Grid 12) := box27686_27_gram1620_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1620_run0_eq : (box27686_27_gram1619_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621984086b996b89675617597838073975387a184a1867140519541503176219840617581738073914387a184a153714051762184a061a58173a07380735073a653765387a175a154a150a1a371)) = box27686_27_gram1620_run0 := by decide +kernel

private def box27686_27_gram1620_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1620_run0.bind (run row27686Orientation.signs 12 0x86b996b898b6967186717621984086b996b8967561759783))).map Grid.toRows)
private def box27686_27_gram1620_run32 : Option (Grid 12) := box27686_27_gram1620_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1620_run32_eq : (box27686_27_gram1620_run0.bind (run row27686Orientation.signs 12 0x86b996b898b6967186717621984086b996b8967561759783)) = box27686_27_gram1620_run32 := by decide +kernel

private theorem box27686_27_gram1620_run : box27686_27_gram1619_left.bind (run row27686Orientation.signs 44 0x86b996b898b6967186717621984086b996b89675617597838073975387a184a1867140519541503176219840617581738073914387a184a153714051762184a061a58173a07380735073a653765387a175a154a150a1a371) = box27686_27_gram1620_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x86b996b898b6967186717621984086b996b89675617597838073975387a184a1867140519541503176219840617581738073914387a184a153714051762184a061a58173a07380735073a653765387a175a154a150a1a371 box27686_27_gram1620_run0_eq (box27686_27_gram1620_run32_eq)

def box27686_27_gram1620 : Tree 12 := .close 44 0x86b996b898b6967186717621984086b996b89675617597838073975387a184a1867140519541503176219840617581738073914387a184a153714051762184a061a58173a07380735073a653765387a175a154a150a1a371
private theorem box27686_27_gram1620_checked : box27686_27_gram1620.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1619_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1620_run (by decide +kernel)

private def box27686_27_gram1621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1619_right.bind (run row27686Orientation.signs 32 0xa086807370a2a682a082608280726072a68176816081a67186718261762186b996b898b6967561752173975386719541762132a09840974021a76175a2738273817321738073914387a184a153714051762184a032a043a732a721a761a587a3a2738173a07380735073a653765387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_27_gram1621_run0 : Option (Grid 12) := box27686_27_gram1621_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1621_run0_eq : (box27686_27_gram1619_right.bind (run row27686Orientation.signs 32 0xa086807370a2a682a082608280726072a68176816081a67186718261762186b996b898b6967561752173975386719541762132a09840974021a76175a2738273817321738073914387a184a153714051762184a032a043a732a721a761a587a3a2738173a07380735073a653765387a175a154a150a1a471a371)) = box27686_27_gram1621_run0 := by decide +kernel

private def box27686_27_gram1621_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1621_run0.bind (run row27686Orientation.signs 29 0xa086807370a2a682a082608280726072a68176816081a67186718261762186b996b898b6967561752173975386719541762132a09840974021a7))).map Grid.toRows)
private def box27686_27_gram1621_run32 : Option (Grid 12) := box27686_27_gram1621_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1621_run32_eq : (box27686_27_gram1621_run0.bind (run row27686Orientation.signs 29 0xa086807370a2a682a082608280726072a68176816081a67186718261762186b996b898b6967561752173975386719541762132a09840974021a7)) = box27686_27_gram1621_run32 := by decide +kernel

private theorem box27686_27_gram1621_run : box27686_27_gram1619_right.bind (run row27686Orientation.signs 61 0xa086807370a2a682a082608280726072a68176816081a67186718261762186b996b898b6967561752173975386719541762132a09840974021a76175a2738273817321738073914387a184a153714051762184a032a043a732a721a761a587a3a2738173a07380735073a653765387a175a154a150a1a471a371) = box27686_27_gram1621_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0xa086807370a2a682a082608280726072a68176816081a67186718261762186b996b898b6967561752173975386719541762132a09840974021a76175a2738273817321738073914387a184a153714051762184a032a043a732a721a761a587a3a2738173a07380735073a653765387a175a154a150a1a471a371 box27686_27_gram1621_run0_eq (box27686_27_gram1621_run32_eq)

def box27686_27_gram1621 : Tree 12 := .close 61 0xa086807370a2a682a082608280726072a68176816081a67186718261762186b996b898b6967561752173975386719541762132a09840974021a76175a2738273817321738073914387a184a153714051762184a032a043a732a721a761a587a3a2738173a07380735073a653765387a175a154a150a1a471a371
private theorem box27686_27_gram1621_checked : box27686_27_gram1621.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1619_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1621_run (by decide +kernel)

def box27686_27_gram1619 : Tree 12 := .split 15 0x635263205273817321734031327084a743a787a3a0726072a37153717031 1 10 (112947225877595) box27686_27_gram1620 box27686_27_gram1621
private theorem box27686_27_gram1619_checked : box27686_27_gram1619.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1615_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1619_run box27686_27_gram1619_left_eq box27686_27_gram1619_right_eq box27686_27_gram1620_checked box27686_27_gram1621_checked

def box27686_27_gram1615 : Tree 12 := .split 4 0x547175a1a4717031 3 7 (85303353836932) box27686_27_gram1616 box27686_27_gram1619
private theorem box27686_27_gram1615_checked : box27686_27_gram1615.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1607_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1615_run box27686_27_gram1615_left_eq box27686_27_gram1615_right_eq box27686_27_gram1616_checked box27686_27_gram1619_checked

def box27686_27_gram1607 : Tree 12 := .split 0 0x0 1 7 (-39416545444152) box27686_27_gram1608 box27686_27_gram1615
theorem box27686_27_gram1607_checked : box27686_27_gram1607.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1591_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1607_run box27686_27_gram1607_left_eq box27686_27_gram1607_right_eq box27686_27_gram1608_checked box27686_27_gram1615_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
