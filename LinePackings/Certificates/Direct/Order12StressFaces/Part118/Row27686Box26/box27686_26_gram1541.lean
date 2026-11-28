module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_26_gram1541_run : box27686_26_gram1525_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1525_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1525_right

private def box27686_26_gram1541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1525_right 0 0 1 7 (-38946335238856) false).map Grid.toRows)
private def box27686_26_gram1541_left : Option (Grid 12) := box27686_26_gram1541_leftRows.map Grid.ofRows
private theorem box27686_26_gram1541_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1525_right 0 0 1 7 (-38946335238856) false = box27686_26_gram1541_left := by decide +kernel

private def box27686_26_gram1541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1525_right 0 0 1 7 (-38946335238856) true).map Grid.toRows)
private def box27686_26_gram1541_right : Option (Grid 12) := box27686_26_gram1541_rightRows.map Grid.ofRows
private theorem box27686_26_gram1541_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1525_right 0 0 1 7 (-38946335238856) true = box27686_26_gram1541_right := by decide +kernel

private def box27686_26_gram1542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1541_left.bind (run row27686Orientation.signs 9 0x98408073403184a743a787a375a1a471a371))).map Grid.toRows)
private def box27686_26_gram1542_run0 : Option (Grid 12) := box27686_26_gram1542_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1542_run0_eq : (box27686_26_gram1541_left.bind (run row27686Orientation.signs 9 0x98408073403184a743a787a375a1a471a371)) = box27686_26_gram1542_run0 := by decide +kernel

private theorem box27686_26_gram1542_run : box27686_26_gram1541_left.bind (run row27686Orientation.signs 9 0x98408073403184a743a787a375a1a471a371) = box27686_26_gram1542_run0 :=
  box27686_26_gram1542_run0_eq

private def box27686_26_gram1542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1542_run0 0 0 3 7 (84961771122275) false).map Grid.toRows)
private def box27686_26_gram1542_left : Option (Grid 12) := box27686_26_gram1542_leftRows.map Grid.ofRows
private theorem box27686_26_gram1542_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1542_run0 0 0 3 7 (84961771122275) false = box27686_26_gram1542_left := by decide +kernel

private def box27686_26_gram1542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1542_run0 0 0 3 7 (84961771122275) true).map Grid.toRows)
private def box27686_26_gram1542_right : Option (Grid 12) := box27686_26_gram1542_rightRows.map Grid.ofRows
private theorem box27686_26_gram1542_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1542_run0 0 0 3 7 (84961771122275) true = box27686_26_gram1542_right := by decide +kernel

private def box27686_26_gram1543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1542_left.bind (run row27686Orientation.signs 19 0x984084938193217391436372403198a084a03270a940a983a0738073a072a371537143717031))).map Grid.toRows)
private def box27686_26_gram1543_run0 : Option (Grid 12) := box27686_26_gram1543_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1543_run0_eq : (box27686_26_gram1542_left.bind (run row27686Orientation.signs 19 0x984084938193217391436372403198a084a03270a940a983a0738073a072a371537143717031)) = box27686_26_gram1543_run0 := by decide +kernel

private theorem box27686_26_gram1543_run : box27686_26_gram1542_left.bind (run row27686Orientation.signs 19 0x984084938193217391436372403198a084a03270a940a983a0738073a072a371537143717031) = box27686_26_gram1543_run0 :=
  box27686_26_gram1543_run0_eq

private def box27686_26_gram1543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1543_run0 0 0 1 10 (112569624499098) false).map Grid.toRows)
private def box27686_26_gram1543_left : Option (Grid 12) := box27686_26_gram1543_leftRows.map Grid.ofRows
private theorem box27686_26_gram1543_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1543_run0 0 0 1 10 (112569624499098) false = box27686_26_gram1543_left := by decide +kernel

private def box27686_26_gram1543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1543_run0 0 0 1 10 (112569624499098) true).map Grid.toRows)
private def box27686_26_gram1543_right : Option (Grid 12) := box27686_26_gram1543_rightRows.map Grid.ofRows
private theorem box27686_26_gram1543_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1543_run0 0 0 1 10 (112569624499098) true = box27686_26_gram1543_right := by decide +kernel

private def box27686_26_gram1544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1543_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b89675617598a380739671957186217621a94061a59753a6537653914363525371954143a7978382735273a07387a175a154a1a471a371))).map Grid.toRows)
private def box27686_26_gram1544_run0 : Option (Grid 12) := box27686_26_gram1544_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1544_run0_eq : (box27686_26_gram1543_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b89675617598a380739671957186217621a94061a59753a6537653914363525371954143a7978382735273a07387a175a154a1a471a371)) = box27686_26_gram1544_run0 := by decide +kernel

private theorem box27686_26_gram1544_run : box27686_26_gram1543_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b89675617598a380739671957186217621a94061a59753a6537653914363525371954143a7978382735273a07387a175a154a1a471a371) = box27686_26_gram1544_run0 :=
  box27686_26_gram1544_run0_eq

def box27686_26_gram1544 : Tree 12 := .close 32 0x70627681608186b996b89675617598a380739671957186217621a94061a59753a6537653914363525371954143a7978382735273a07387a175a154a1a471a371
private theorem box27686_26_gram1544_checked : box27686_26_gram1544.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1543_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1544_run (by decide +kernel)

private def box27686_26_gram1545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1543_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b896758675617598a385738073975387a185a1967195418621762161a581939783a6537653914363525371a94043a787a3a98382735273a07375a154a1a471a371))).map Grid.toRows)
private def box27686_26_gram1545_run0 : Option (Grid 12) := box27686_26_gram1545_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1545_run0_eq : (box27686_26_gram1543_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b896758675617598a385738073975387a185a1967195418621762161a581939783a6537653914363525371a94043a787a3a98382735273a07375a154a1a471a371)) = box27686_26_gram1545_run0 := by decide +kernel

private def box27686_26_gram1545_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1545_run0.bind (run row27686Orientation.signs 5 0x70627681608186b996b8))).map Grid.toRows)
private def box27686_26_gram1545_run32 : Option (Grid 12) := box27686_26_gram1545_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1545_run32_eq : (box27686_26_gram1545_run0.bind (run row27686Orientation.signs 5 0x70627681608186b996b8)) = box27686_26_gram1545_run32 := by decide +kernel

private theorem box27686_26_gram1545_run : box27686_26_gram1543_right.bind (run row27686Orientation.signs 37 0x70627681608186b996b896758675617598a385738073975387a185a1967195418621762161a581939783a6537653914363525371a94043a787a3a98382735273a07375a154a1a471a371) = box27686_26_gram1545_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x70627681608186b996b896758675617598a385738073975387a185a1967195418621762161a581939783a6537653914363525371a94043a787a3a98382735273a07375a154a1a471a371 box27686_26_gram1545_run0_eq (box27686_26_gram1545_run32_eq)

def box27686_26_gram1545 : Tree 12 := .close 37 0x70627681608186b996b896758675617598a385738073975387a185a1967195418621762161a581939783a6537653914363525371a94043a787a3a98382735273a07375a154a1a471a371
private theorem box27686_26_gram1545_checked : box27686_26_gram1545.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1543_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1545_run (by decide +kernel)

def box27686_26_gram1543 : Tree 12 := .split 19 0x984084938193217391436372403198a084a03270a940a983a0738073a072a371537143717031 1 10 (112569624499098) box27686_26_gram1544 box27686_26_gram1545
private theorem box27686_26_gram1543_checked : box27686_26_gram1543.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1542_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1543_run box27686_26_gram1543_left_eq box27686_26_gram1543_right_eq box27686_26_gram1544_checked box27686_26_gram1545_checked

private def box27686_26_gram1546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1542_right.bind (run row27686Orientation.signs 12 0x6372984021737653637284a03270a0738073a07253717031))).map Grid.toRows)
private def box27686_26_gram1546_run0 : Option (Grid 12) := box27686_26_gram1546_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1546_run0_eq : (box27686_26_gram1542_right.bind (run row27686Orientation.signs 12 0x6372984021737653637284a03270a0738073a07253717031)) = box27686_26_gram1546_run0 := by decide +kernel

private theorem box27686_26_gram1546_run : box27686_26_gram1542_right.bind (run row27686Orientation.signs 12 0x6372984021737653637284a03270a0738073a07253717031) = box27686_26_gram1546_run0 :=
  box27686_26_gram1546_run0_eq

private def box27686_26_gram1546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1546_run0 0 0 1 10 (112569624499098) false).map Grid.toRows)
private def box27686_26_gram1546_left : Option (Grid 12) := box27686_26_gram1546_leftRows.map Grid.ofRows
private theorem box27686_26_gram1546_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1546_run0 0 0 1 10 (112569624499098) false = box27686_26_gram1546_left := by decide +kernel

private def box27686_26_gram1546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1546_run0 0 0 1 10 (112569624499098) true).map Grid.toRows)
private def box27686_26_gram1546_right : Option (Grid 12) := box27686_26_gram1546_rightRows.map Grid.ofRows
private theorem box27686_26_gram1546_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1546_run0 0 0 1 10 (112569624499098) true = box27686_26_gram1546_right := by decide +kernel

private def box27686_26_gram1547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1546_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762196b88675617598a3857397539571954186217621a94061a5a6537653914363525371403143a787a3a983978382735273a07387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_26_gram1547_run0 : Option (Grid 12) := box27686_26_gram1547_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1547_run0_eq : (box27686_26_gram1546_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762196b88675617598a3857397539571954186217621a94061a5a6537653914363525371403143a787a3a983978382735273a07387a175a154a182a1a471a371)) = box27686_26_gram1547_run0 := by decide +kernel

private def box27686_26_gram1547_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1547_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967563758671))).map Grid.toRows)
private def box27686_26_gram1547_run32 : Option (Grid 12) := box27686_26_gram1547_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1547_run32_eq : (box27686_26_gram1547_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967563758671)) = box27686_26_gram1547_run32 := by decide +kernel

private theorem box27686_26_gram1547_run : box27686_26_gram1546_left.bind (run row27686Orientation.signs 39 0x63b996b8b39898b6967563758671762196b88675617598a3857397539571954186217621a94061a5a6537653914363525371403143a787a3a983978382735273a07387a175a154a182a1a471a371) = box27686_26_gram1547_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x63b996b8b39898b6967563758671762196b88675617598a3857397539571954186217621a94061a5a6537653914363525371403143a787a3a983978382735273a07387a175a154a182a1a471a371 box27686_26_gram1547_run0_eq (box27686_26_gram1547_run32_eq)

def box27686_26_gram1547 : Tree 12 := .close 39 0x63b996b8b39898b6967563758671762196b88675617598a3857397539571954186217621a94061a5a6537653914363525371403143a787a3a983978382735273a07387a175a154a182a1a471a371
private theorem box27686_26_gram1547_checked : box27686_26_gram1547.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1546_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1547_run (by decide +kernel)

private def box27686_26_gram1548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1546_right.bind (run row27686Orientation.signs 32 0x98b6967598a3a38286718261762121a0a94086b996b896758675617598a38573975387a185a19571a0519541503186217621a94061a58193978382735073a6537653914363525371403143a787a3a983a2735273a07375a154a1a471a371))).map Grid.toRows)
private def box27686_26_gram1548_run0 : Option (Grid 12) := box27686_26_gram1548_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1548_run0_eq : (box27686_26_gram1546_right.bind (run row27686Orientation.signs 32 0x98b6967598a3a38286718261762121a0a94086b996b896758675617598a38573975387a185a19571a0519541503186217621a94061a58193978382735073a6537653914363525371403143a787a3a983a2735273a07375a154a1a471a371)) = box27686_26_gram1548_run0 := by decide +kernel

private def box27686_26_gram1548_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1548_run0.bind (run row27686Orientation.signs 15 0x98b6967598a3a38286718261762121a0a94086b996b896758675617598a3))).map Grid.toRows)
private def box27686_26_gram1548_run32 : Option (Grid 12) := box27686_26_gram1548_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1548_run32_eq : (box27686_26_gram1548_run0.bind (run row27686Orientation.signs 15 0x98b6967598a3a38286718261762121a0a94086b996b896758675617598a3)) = box27686_26_gram1548_run32 := by decide +kernel

private theorem box27686_26_gram1548_run : box27686_26_gram1546_right.bind (run row27686Orientation.signs 47 0x98b6967598a3a38286718261762121a0a94086b996b896758675617598a38573975387a185a19571a0519541503186217621a94061a58193978382735073a6537653914363525371403143a787a3a983a2735273a07375a154a1a471a371) = box27686_26_gram1548_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x98b6967598a3a38286718261762121a0a94086b996b896758675617598a38573975387a185a19571a0519541503186217621a94061a58193978382735073a6537653914363525371403143a787a3a983a2735273a07375a154a1a471a371 box27686_26_gram1548_run0_eq (box27686_26_gram1548_run32_eq)

def box27686_26_gram1548 : Tree 12 := .close 47 0x98b6967598a3a38286718261762121a0a94086b996b896758675617598a38573975387a185a19571a0519541503186217621a94061a58193978382735073a6537653914363525371403143a787a3a983a2735273a07375a154a1a471a371
private theorem box27686_26_gram1548_checked : box27686_26_gram1548.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1546_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1548_run (by decide +kernel)

def box27686_26_gram1546 : Tree 12 := .split 12 0x6372984021737653637284a03270a0738073a07253717031 1 10 (112569624499098) box27686_26_gram1547 box27686_26_gram1548
private theorem box27686_26_gram1546_checked : box27686_26_gram1546.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1542_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1546_run box27686_26_gram1546_left_eq box27686_26_gram1546_right_eq box27686_26_gram1547_checked box27686_26_gram1548_checked

def box27686_26_gram1542 : Tree 12 := .split 9 0x98408073403184a743a787a375a1a471a371 3 7 (84961771122275) box27686_26_gram1543 box27686_26_gram1546
private theorem box27686_26_gram1542_checked : box27686_26_gram1542.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1541_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1542_run box27686_26_gram1542_left_eq box27686_26_gram1542_right_eq box27686_26_gram1543_checked box27686_26_gram1546_checked

private def box27686_26_gram1549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1541_right.bind (run row27686Orientation.signs 4 0x547175a1a4717031))).map Grid.toRows)
private def box27686_26_gram1549_run0 : Option (Grid 12) := box27686_26_gram1549_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1549_run0_eq : (box27686_26_gram1541_right.bind (run row27686Orientation.signs 4 0x547175a1a4717031)) = box27686_26_gram1549_run0 := by decide +kernel

private theorem box27686_26_gram1549_run : box27686_26_gram1541_right.bind (run row27686Orientation.signs 4 0x547175a1a4717031) = box27686_26_gram1549_run0 :=
  box27686_26_gram1549_run0_eq

private def box27686_26_gram1549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1549_run0 0 0 3 7 (84961771122275) false).map Grid.toRows)
private def box27686_26_gram1549_left : Option (Grid 12) := box27686_26_gram1549_leftRows.map Grid.ofRows
private theorem box27686_26_gram1549_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1549_run0 0 0 3 7 (84961771122275) false = box27686_26_gram1549_left := by decide +kernel

private def box27686_26_gram1549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1549_run0 0 0 3 7 (84961771122275) true).map Grid.toRows)
private def box27686_26_gram1549_right : Option (Grid 12) := box27686_26_gram1549_rightRows.map Grid.ofRows
private theorem box27686_26_gram1549_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1549_run0 0 0 3 7 (84961771122275) true = box27686_26_gram1549_right := by decide +kernel

private def box27686_26_gram1550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1549_left.bind (run row27686Orientation.signs 32 0x96b898b696718671762196b898b6617596718671762196b8617586717621617576219840617581738073975387a19541762184a0974061a5817321738073a653765391436352405150313270632084a743a787a35273a0735073a0726072a371537170313270))).map Grid.toRows)
private def box27686_26_gram1550_run0 : Option (Grid 12) := box27686_26_gram1550_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1550_run0_eq : (box27686_26_gram1549_left.bind (run row27686Orientation.signs 32 0x96b898b696718671762196b898b6617596718671762196b8617586717621617576219840617581738073975387a19541762184a0974061a5817321738073a653765391436352405150313270632084a743a787a35273a0735073a0726072a371537170313270)) = box27686_26_gram1550_run0 := by decide +kernel

private def box27686_26_gram1550_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1550_run0.bind (run row27686Orientation.signs 19 0x96b898b696718671762196b898b6617596718671762196b86175867176216175762198406175))).map Grid.toRows)
private def box27686_26_gram1550_run32 : Option (Grid 12) := box27686_26_gram1550_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1550_run32_eq : (box27686_26_gram1550_run0.bind (run row27686Orientation.signs 19 0x96b898b696718671762196b898b6617596718671762196b86175867176216175762198406175)) = box27686_26_gram1550_run32 := by decide +kernel

private theorem box27686_26_gram1550_run : box27686_26_gram1549_left.bind (run row27686Orientation.signs 51 0x96b898b696718671762196b898b6617596718671762196b8617586717621617576219840617581738073975387a19541762184a0974061a5817321738073a653765391436352405150313270632084a743a787a35273a0735073a0726072a371537170313270) = box27686_26_gram1550_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x96b898b696718671762196b898b6617596718671762196b8617586717621617576219840617581738073975387a19541762184a0974061a5817321738073a653765391436352405150313270632084a743a787a35273a0735073a0726072a371537170313270 box27686_26_gram1550_run0_eq (box27686_26_gram1550_run32_eq)

private def box27686_26_gram1550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1550_run32 0 0 1 10 (112569624499098) false).map Grid.toRows)
private def box27686_26_gram1550_left : Option (Grid 12) := box27686_26_gram1550_leftRows.map Grid.ofRows
private theorem box27686_26_gram1550_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1550_run32 0 0 1 10 (112569624499098) false = box27686_26_gram1550_left := by decide +kernel

private def box27686_26_gram1550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1550_run32 0 0 1 10 (112569624499098) true).map Grid.toRows)
private def box27686_26_gram1550_right : Option (Grid 12) := box27686_26_gram1550_rightRows.map Grid.ofRows
private theorem box27686_26_gram1550_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1550_run32 0 0 1 10 (112569624499098) true = box27686_26_gram1550_right := by decide +kernel

private def box27686_26_gram1551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1550_left.bind (run row27686Orientation.signs 18 0x86b996b898b69675978397538671537195417621984061758173807387a175a184a154a1))).map Grid.toRows)
private def box27686_26_gram1551_run0 : Option (Grid 12) := box27686_26_gram1551_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1551_run0_eq : (box27686_26_gram1550_left.bind (run row27686Orientation.signs 18 0x86b996b898b69675978397538671537195417621984061758173807387a175a184a154a1)) = box27686_26_gram1551_run0 := by decide +kernel

private theorem box27686_26_gram1551_run : box27686_26_gram1550_left.bind (run row27686Orientation.signs 18 0x86b996b898b69675978397538671537195417621984061758173807387a175a184a154a1) = box27686_26_gram1551_run0 :=
  box27686_26_gram1551_run0_eq

def box27686_26_gram1551 : Tree 12 := .close 18 0x86b996b898b69675978397538671537195417621984061758173807387a175a184a154a1
private theorem box27686_26_gram1551_checked : box27686_26_gram1551.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1550_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1551_run (by decide +kernel)

private def box27686_26_gram1552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1550_right.bind (run row27686Orientation.signs 23 0x86b996b898b69675978397538671537195417621984096b898b6617587a38173807387a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_26_gram1552_run0 : Option (Grid 12) := box27686_26_gram1552_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1552_run0_eq : (box27686_26_gram1550_right.bind (run row27686Orientation.signs 23 0x86b996b898b69675978397538671537195417621984096b898b6617587a38173807387a175a184a154a1a471a371)) = box27686_26_gram1552_run0 := by decide +kernel

private theorem box27686_26_gram1552_run : box27686_26_gram1550_right.bind (run row27686Orientation.signs 23 0x86b996b898b69675978397538671537195417621984096b898b6617587a38173807387a175a184a154a1a471a371) = box27686_26_gram1552_run0 :=
  box27686_26_gram1552_run0_eq

def box27686_26_gram1552 : Tree 12 := .close 23 0x86b996b898b69675978397538671537195417621984096b898b6617587a38173807387a175a184a154a1a471a371
private theorem box27686_26_gram1552_checked : box27686_26_gram1552.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1550_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1552_run (by decide +kernel)

def box27686_26_gram1550 : Tree 12 := .split 51 0x96b898b696718671762196b898b6617596718671762196b8617586717621617576219840617581738073975387a19541762184a0974061a5817321738073a653765391436352405150313270632084a743a787a35273a0735073a0726072a371537170313270 1 10 (112569624499098) box27686_26_gram1551 box27686_26_gram1552
private theorem box27686_26_gram1550_checked : box27686_26_gram1550.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1549_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1550_run box27686_26_gram1550_left_eq box27686_26_gram1550_right_eq box27686_26_gram1551_checked box27686_26_gram1552_checked

private def box27686_26_gram1553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1549_right.bind (run row27686Orientation.signs 19 0x635284a06320527381732173807387a14031327084a743a787a3a073a0726072a37153717031))).map Grid.toRows)
private def box27686_26_gram1553_run0 : Option (Grid 12) := box27686_26_gram1553_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1553_run0_eq : (box27686_26_gram1549_right.bind (run row27686Orientation.signs 19 0x635284a06320527381732173807387a14031327084a743a787a3a073a0726072a37153717031)) = box27686_26_gram1553_run0 := by decide +kernel

private theorem box27686_26_gram1553_run : box27686_26_gram1549_right.bind (run row27686Orientation.signs 19 0x635284a06320527381732173807387a14031327084a743a787a3a073a0726072a37153717031) = box27686_26_gram1553_run0 :=
  box27686_26_gram1553_run0_eq

private def box27686_26_gram1553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1553_run0 0 0 1 10 (112569624499098) false).map Grid.toRows)
private def box27686_26_gram1553_left : Option (Grid 12) := box27686_26_gram1553_leftRows.map Grid.ofRows
private theorem box27686_26_gram1553_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1553_run0 0 0 1 10 (112569624499098) false = box27686_26_gram1553_left := by decide +kernel

private def box27686_26_gram1553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1553_run0 0 0 1 10 (112569624499098) true).map Grid.toRows)
private def box27686_26_gram1553_right : Option (Grid 12) := box27686_26_gram1553_rightRows.map Grid.ofRows
private theorem box27686_26_gram1553_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1553_run0 0 0 1 10 (112569624499098) true = box27686_26_gram1553_right := by decide +kernel

private def box27686_26_gram1554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1553_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b6967561759783975387a1867195417621984096b886756175857381738073914387a185a184a15371405186217621984043a761a587a38273817380735073a653765387a175a184a154a150a1a471a371))).map Grid.toRows)
private def box27686_26_gram1554_run0 : Option (Grid 12) := box27686_26_gram1554_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1554_run0_eq : (box27686_26_gram1553_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b6967561759783975387a1867195417621984096b886756175857381738073914387a185a184a15371405186217621984043a761a587a38273817380735073a653765387a175a184a154a150a1a471a371)) = box27686_26_gram1554_run0 := by decide +kernel

private def box27686_26_gram1554_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1554_run0.bind (run row27686Orientation.signs 14 0x70627681608186b996b898b6967561759783975387a1867195417621))).map Grid.toRows)
private def box27686_26_gram1554_run32 : Option (Grid 12) := box27686_26_gram1554_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1554_run32_eq : (box27686_26_gram1554_run0.bind (run row27686Orientation.signs 14 0x70627681608186b996b898b6967561759783975387a1867195417621)) = box27686_26_gram1554_run32 := by decide +kernel

private theorem box27686_26_gram1554_run : box27686_26_gram1553_left.bind (run row27686Orientation.signs 46 0x70627681608186b996b898b6967561759783975387a1867195417621984096b886756175857381738073914387a185a184a15371405186217621984043a761a587a38273817380735073a653765387a175a184a154a150a1a471a371) = box27686_26_gram1554_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x70627681608186b996b898b6967561759783975387a1867195417621984096b886756175857381738073914387a185a184a15371405186217621984043a761a587a38273817380735073a653765387a175a184a154a150a1a471a371 box27686_26_gram1554_run0_eq (box27686_26_gram1554_run32_eq)

def box27686_26_gram1554 : Tree 12 := .close 46 0x70627681608186b996b898b6967561759783975387a1867195417621984096b886756175857381738073914387a185a184a15371405186217621984043a761a587a38273817380735073a653765387a175a184a154a150a1a471a371
private theorem box27686_26_gram1554_checked : box27686_26_gram1554.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1553_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1554_run (by decide +kernel)

private def box27686_26_gram1555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1553_right.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617582739753867195417621984097406175817321738073914384a153714051762132a043a721a761a587a3a2738173a0735073a653765387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_26_gram1555_run0 : Option (Grid 12) := box27686_26_gram1555_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1555_run0_eq : (box27686_26_gram1553_right.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617582739753867195417621984097406175817321738073914384a153714051762132a043a721a761a587a3a2738173a0735073a653765387a175a154a150a1a471a371)) = box27686_26_gram1555_run0 := by decide +kernel

private def box27686_26_gram1555_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1555_run0.bind (run row27686Orientation.signs 7 0x826186b996b898b6967561758273))).map Grid.toRows)
private def box27686_26_gram1555_run32 : Option (Grid 12) := box27686_26_gram1555_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1555_run32_eq : (box27686_26_gram1555_run0.bind (run row27686Orientation.signs 7 0x826186b996b898b6967561758273)) = box27686_26_gram1555_run32 := by decide +kernel

private theorem box27686_26_gram1555_run : box27686_26_gram1553_right.bind (run row27686Orientation.signs 39 0x826186b996b898b69675617582739753867195417621984097406175817321738073914384a153714051762132a043a721a761a587a3a2738173a0735073a653765387a175a154a150a1a471a371) = box27686_26_gram1555_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x826186b996b898b69675617582739753867195417621984097406175817321738073914384a153714051762132a043a721a761a587a3a2738173a0735073a653765387a175a154a150a1a471a371 box27686_26_gram1555_run0_eq (box27686_26_gram1555_run32_eq)

def box27686_26_gram1555 : Tree 12 := .close 39 0x826186b996b898b69675617582739753867195417621984097406175817321738073914384a153714051762132a043a721a761a587a3a2738173a0735073a653765387a175a154a150a1a471a371
private theorem box27686_26_gram1555_checked : box27686_26_gram1555.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1553_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1555_run (by decide +kernel)

def box27686_26_gram1553 : Tree 12 := .split 19 0x635284a06320527381732173807387a14031327084a743a787a3a073a0726072a37153717031 1 10 (112569624499098) box27686_26_gram1554 box27686_26_gram1555
private theorem box27686_26_gram1553_checked : box27686_26_gram1553.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1549_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1553_run box27686_26_gram1553_left_eq box27686_26_gram1553_right_eq box27686_26_gram1554_checked box27686_26_gram1555_checked

def box27686_26_gram1549 : Tree 12 := .split 4 0x547175a1a4717031 3 7 (84961771122275) box27686_26_gram1550 box27686_26_gram1553
private theorem box27686_26_gram1549_checked : box27686_26_gram1549.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1541_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1549_run box27686_26_gram1549_left_eq box27686_26_gram1549_right_eq box27686_26_gram1550_checked box27686_26_gram1553_checked

def box27686_26_gram1541 : Tree 12 := .split 0 0x0 1 7 (-38946335238856) box27686_26_gram1542 box27686_26_gram1549
theorem box27686_26_gram1541_checked : box27686_26_gram1541.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1525_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1541_run box27686_26_gram1541_left_eq box27686_26_gram1541_right_eq box27686_26_gram1542_checked box27686_26_gram1549_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
