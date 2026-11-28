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
private theorem box27686_25_gram1535_run : box27686_25_gram1519_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1519_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1519_right

private def box27686_25_gram1535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1519_right 0 0 1 10 (106521794291261) false).map Grid.toRows)
private def box27686_25_gram1535_left : Option (Grid 12) := box27686_25_gram1535_leftRows.map Grid.ofRows
private theorem box27686_25_gram1535_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1519_right 0 0 1 10 (106521794291261) false = box27686_25_gram1535_left := by decide +kernel

private def box27686_25_gram1535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1519_right 0 0 1 10 (106521794291261) true).map Grid.toRows)
private def box27686_25_gram1535_right : Option (Grid 12) := box27686_25_gram1535_rightRows.map Grid.ofRows
private theorem box27686_25_gram1535_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1519_right 0 0 1 10 (106521794291261) true = box27686_25_gram1535_right := by decide +kernel

private def box27686_25_gram1536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1535_left.bind (run row27686Orientation.signs 2 0x547175a1))).map Grid.toRows)
private def box27686_25_gram1536_run0 : Option (Grid 12) := box27686_25_gram1536_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1536_run0_eq : (box27686_25_gram1535_left.bind (run row27686Orientation.signs 2 0x547175a1)) = box27686_25_gram1536_run0 := by decide +kernel

private theorem box27686_25_gram1536_run : box27686_25_gram1535_left.bind (run row27686Orientation.signs 2 0x547175a1) = box27686_25_gram1536_run0 :=
  box27686_25_gram1536_run0_eq

private def box27686_25_gram1536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1536_run0 0 0 3 7 (96427529165306) false).map Grid.toRows)
private def box27686_25_gram1536_left : Option (Grid 12) := box27686_25_gram1536_leftRows.map Grid.ofRows
private theorem box27686_25_gram1536_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1536_run0 0 0 3 7 (96427529165306) false = box27686_25_gram1536_left := by decide +kernel

private def box27686_25_gram1536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1536_run0 0 0 3 7 (96427529165306) true).map Grid.toRows)
private def box27686_25_gram1536_right : Option (Grid 12) := box27686_25_gram1536_rightRows.map Grid.ofRows
private theorem box27686_25_gram1536_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1536_run0 0 0 3 7 (96427529165306) true = box27686_25_gram1536_right := by decide +kernel

private def box27686_25_gram1537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1536_left.bind (run row27686Orientation.signs 8 0x40515031327087a35073a37153717031))).map Grid.toRows)
private def box27686_25_gram1537_run0 : Option (Grid 12) := box27686_25_gram1537_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1537_run0_eq : (box27686_25_gram1536_left.bind (run row27686Orientation.signs 8 0x40515031327087a35073a37153717031)) = box27686_25_gram1537_run0 := by decide +kernel

private theorem box27686_25_gram1537_run : box27686_25_gram1536_left.bind (run row27686Orientation.signs 8 0x40515031327087a35073a37153717031) = box27686_25_gram1537_run0 :=
  box27686_25_gram1537_run0_eq

private def box27686_25_gram1537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1537_run0 0 0 1 7 (-32805470775377) false).map Grid.toRows)
private def box27686_25_gram1537_left : Option (Grid 12) := box27686_25_gram1537_leftRows.map Grid.ofRows
private theorem box27686_25_gram1537_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1537_run0 0 0 1 7 (-32805470775377) false = box27686_25_gram1537_left := by decide +kernel

private def box27686_25_gram1537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1537_run0 0 0 1 7 (-32805470775377) true).map Grid.toRows)
private def box27686_25_gram1537_right : Option (Grid 12) := box27686_25_gram1537_rightRows.map Grid.ofRows
private theorem box27686_25_gram1537_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1537_run0 0 0 1 7 (-32805470775377) true = box27686_25_gram1537_right := by decide +kernel

private def box27686_25_gram1538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1537_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967586759753984386719541762184a0984061a5857321738073a6537653914363525471537143713270632084a743a787a35273a073607275a1a471a37153717031))).map Grid.toRows)
private def box27686_25_gram1538_run0 : Option (Grid 12) := box27686_25_gram1538_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1538_run0_eq : (box27686_25_gram1537_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967586759753984386719541762184a0984061a5857321738073a6537653914363525471537143713270632084a743a787a35273a073607275a1a471a37153717031)) = box27686_25_gram1538_run0 := by decide +kernel

private def box27686_25_gram1538_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1538_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69675))).map Grid.toRows)
private def box27686_25_gram1538_run32 : Option (Grid 12) := box27686_25_gram1538_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1538_run32_eq : (box27686_25_gram1538_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69675)) = box27686_25_gram1538_run32 := by decide +kernel

private theorem box27686_25_gram1538_run : box27686_25_gram1537_left.bind (run row27686Orientation.signs 36 0x86b996b898b6967586759753984386719541762184a0984061a5857321738073a6537653914363525471537143713270632084a743a787a35273a073607275a1a471a37153717031) = box27686_25_gram1538_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x86b996b898b6967586759753984386719541762184a0984061a5857321738073a6537653914363525471537143713270632084a743a787a35273a073607275a1a471a37153717031 box27686_25_gram1538_run0_eq (box27686_25_gram1538_run32_eq)

def box27686_25_gram1538 : Tree 12 := .close 36 0x86b996b898b6967586759753984386719541762184a0984061a5857321738073a6537653914363525471537143713270632084a743a787a35273a073607275a1a471a37153717031
private theorem box27686_25_gram1538_checked : box27686_25_gram1538.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1537_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1538_run (by decide +kernel)

private def box27686_25_gram1539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1537_right.bind (run row27686Orientation.signs 32 0x6082807260727681608186718261762186b996b89675867561758573827381739753954186217621984061a521738073a653765391436352547153714051503184a082a03270632043a787a3a2735273a0738073a072607287a175a1a4718471a371537143717031))).map Grid.toRows)
private def box27686_25_gram1539_run0 : Option (Grid 12) := box27686_25_gram1539_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1539_run0_eq : (box27686_25_gram1537_right.bind (run row27686Orientation.signs 32 0x6082807260727681608186718261762186b996b89675867561758573827381739753954186217621984061a521738073a653765391436352547153714051503184a082a03270632043a787a3a2735273a0738073a072607287a175a1a4718471a371537143717031)) = box27686_25_gram1539_run0 := by decide +kernel

private def box27686_25_gram1539_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1539_run0.bind (run row27686Orientation.signs 20 0x6082807260727681608186718261762186b996b89675867561758573827381739753954186217621))).map Grid.toRows)
private def box27686_25_gram1539_run32 : Option (Grid 12) := box27686_25_gram1539_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1539_run32_eq : (box27686_25_gram1539_run0.bind (run row27686Orientation.signs 20 0x6082807260727681608186718261762186b996b89675867561758573827381739753954186217621)) = box27686_25_gram1539_run32 := by decide +kernel

private theorem box27686_25_gram1539_run : box27686_25_gram1537_right.bind (run row27686Orientation.signs 52 0x6082807260727681608186718261762186b996b89675867561758573827381739753954186217621984061a521738073a653765391436352547153714051503184a082a03270632043a787a3a2735273a0738073a072607287a175a1a4718471a371537143717031) = box27686_25_gram1539_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x6082807260727681608186718261762186b996b89675867561758573827381739753954186217621984061a521738073a653765391436352547153714051503184a082a03270632043a787a3a2735273a0738073a072607287a175a1a4718471a371537143717031 box27686_25_gram1539_run0_eq (box27686_25_gram1539_run32_eq)

def box27686_25_gram1539 : Tree 12 := .close 52 0x6082807260727681608186718261762186b996b89675867561758573827381739753954186217621984061a521738073a653765391436352547153714051503184a082a03270632043a787a3a2735273a0738073a072607287a175a1a4718471a371537143717031
private theorem box27686_25_gram1539_checked : box27686_25_gram1539.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1537_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1539_run (by decide +kernel)

def box27686_25_gram1537 : Tree 12 := .split 8 0x40515031327087a35073a37153717031 1 7 (-32805470775377) box27686_25_gram1538 box27686_25_gram1539
private theorem box27686_25_gram1537_checked : box27686_25_gram1537.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1536_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1537_run box27686_25_gram1537_left_eq box27686_25_gram1537_right_eq box27686_25_gram1538_checked box27686_25_gram1539_checked

private def box27686_25_gram1540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1536_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_25_gram1540_run0 : Option (Grid 12) := box27686_25_gram1540_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1540_run0_eq : (box27686_25_gram1536_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_25_gram1540_run0 := by decide +kernel

private theorem box27686_25_gram1540_run : box27686_25_gram1536_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_25_gram1540_run0 :=
  box27686_25_gram1540_run0_eq

private def box27686_25_gram1540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1540_run0 0 0 1 7 (-32805470775377) false).map Grid.toRows)
private def box27686_25_gram1540_left : Option (Grid 12) := box27686_25_gram1540_leftRows.map Grid.ofRows
private theorem box27686_25_gram1540_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1540_run0 0 0 1 7 (-32805470775377) false = box27686_25_gram1540_left := by decide +kernel

private def box27686_25_gram1540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1540_run0 0 0 1 7 (-32805470775377) true).map Grid.toRows)
private def box27686_25_gram1540_right : Option (Grid 12) := box27686_25_gram1540_rightRows.map Grid.ofRows
private theorem box27686_25_gram1540_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1540_run0 0 0 1 7 (-32805470775377) true = box27686_25_gram1540_right := by decide +kernel

private def box27686_25_gram1541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1540_left.bind (run row27686Orientation.signs 32 0x649096806480846086b996b864a59675867586736073984390436471954185414031a621762184a0984061a58573a273217380739753a65376539143635254715371437140519541503132709740632084a743a732a7a67587a35273a07350739143a072607275a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_25_gram1541_run0 : Option (Grid 12) := box27686_25_gram1541_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1541_run0_eq : (box27686_25_gram1540_left.bind (run row27686Orientation.signs 32 0x649096806480846086b996b864a59675867586736073984390436471954185414031a621762184a0984061a58573a273217380739753a65376539143635254715371437140519541503132709740632084a743a732a7a67587a35273a07350739143a072607275a1a4715471a3716371537143717031)) = box27686_25_gram1541_run0 := by decide +kernel

private def box27686_25_gram1541_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1541_run0.bind (run row27686Orientation.signs 27 0x649096806480846086b996b864a59675867586736073984390436471954185414031a621762184a0984061a58573a273217380739753))).map Grid.toRows)
private def box27686_25_gram1541_run32 : Option (Grid 12) := box27686_25_gram1541_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1541_run32_eq : (box27686_25_gram1541_run0.bind (run row27686Orientation.signs 27 0x649096806480846086b996b864a59675867586736073984390436471954185414031a621762184a0984061a58573a273217380739753)) = box27686_25_gram1541_run32 := by decide +kernel

private theorem box27686_25_gram1541_run : box27686_25_gram1540_left.bind (run row27686Orientation.signs 59 0x649096806480846086b996b864a59675867586736073984390436471954185414031a621762184a0984061a58573a273217380739753a65376539143635254715371437140519541503132709740632084a743a732a7a67587a35273a07350739143a072607275a1a4715471a3716371537143717031) = box27686_25_gram1541_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x649096806480846086b996b864a59675867586736073984390436471954185414031a621762184a0984061a58573a273217380739753a65376539143635254715371437140519541503132709740632084a743a732a7a67587a35273a07350739143a072607275a1a4715471a3716371537143717031 box27686_25_gram1541_run0_eq (box27686_25_gram1541_run32_eq)

def box27686_25_gram1541 : Tree 12 := .close 59 0x649096806480846086b996b864a59675867586736073984390436471954185414031a621762184a0984061a58573a273217380739753a65376539143635254715371437140519541503132709740632084a743a732a7a67587a35273a07350739143a072607275a1a4715471a3716371537143717031
private theorem box27686_25_gram1541_checked : box27686_25_gram1541.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1540_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1541_run (by decide +kernel)

private def box27686_25_gram1542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1540_right.bind (run row27686Orientation.signs 32 0x98b696718671762186b996b89675867561759753954176219830861021a761a58573a273817321738073a653765391436352547153713270632087a35273607275a1a371537143717031))).map Grid.toRows)
private def box27686_25_gram1542_run0 : Option (Grid 12) := box27686_25_gram1542_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1542_run0_eq : (box27686_25_gram1540_right.bind (run row27686Orientation.signs 32 0x98b696718671762186b996b89675867561759753954176219830861021a761a58573a273817321738073a653765391436352547153713270632087a35273607275a1a371537143717031)) = box27686_25_gram1542_run0 := by decide +kernel

private def box27686_25_gram1542_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1542_run0.bind (run row27686Orientation.signs 5 0x98b696718671762186b9))).map Grid.toRows)
private def box27686_25_gram1542_run32 : Option (Grid 12) := box27686_25_gram1542_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1542_run32_eq : (box27686_25_gram1542_run0.bind (run row27686Orientation.signs 5 0x98b696718671762186b9)) = box27686_25_gram1542_run32 := by decide +kernel

private theorem box27686_25_gram1542_run : box27686_25_gram1540_right.bind (run row27686Orientation.signs 37 0x98b696718671762186b996b89675867561759753954176219830861021a761a58573a273817321738073a653765391436352547153713270632087a35273607275a1a371537143717031) = box27686_25_gram1542_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x98b696718671762186b996b89675867561759753954176219830861021a761a58573a273817321738073a653765391436352547153713270632087a35273607275a1a371537143717031 box27686_25_gram1542_run0_eq (box27686_25_gram1542_run32_eq)

def box27686_25_gram1542 : Tree 12 := .close 37 0x98b696718671762186b996b89675867561759753954176219830861021a761a58573a273817321738073a653765391436352547153713270632087a35273607275a1a371537143717031
private theorem box27686_25_gram1542_checked : box27686_25_gram1542.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1540_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1542_run (by decide +kernel)

def box27686_25_gram1540 : Tree 12 := .split 2 0x32707031 1 7 (-32805470775377) box27686_25_gram1541 box27686_25_gram1542
private theorem box27686_25_gram1540_checked : box27686_25_gram1540.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1536_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1540_run box27686_25_gram1540_left_eq box27686_25_gram1540_right_eq box27686_25_gram1541_checked box27686_25_gram1542_checked

def box27686_25_gram1536 : Tree 12 := .split 2 0x547175a1 3 7 (96427529165306) box27686_25_gram1537 box27686_25_gram1540
private theorem box27686_25_gram1536_checked : box27686_25_gram1536.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1535_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1536_run box27686_25_gram1536_left_eq box27686_25_gram1536_right_eq box27686_25_gram1537_checked box27686_25_gram1540_checked

private def box27686_25_gram1543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1535_right.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_25_gram1543_run0 : Option (Grid 12) := box27686_25_gram1543_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1543_run0_eq : (box27686_25_gram1535_right.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_25_gram1543_run0 := by decide +kernel

private theorem box27686_25_gram1543_run : box27686_25_gram1535_right.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_25_gram1543_run0 :=
  box27686_25_gram1543_run0_eq

private def box27686_25_gram1543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1543_run0 0 0 3 7 (96427529165306) false).map Grid.toRows)
private def box27686_25_gram1543_left : Option (Grid 12) := box27686_25_gram1543_leftRows.map Grid.ofRows
private theorem box27686_25_gram1543_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1543_run0 0 0 3 7 (96427529165306) false = box27686_25_gram1543_left := by decide +kernel

private def box27686_25_gram1543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1543_run0 0 0 3 7 (96427529165306) true).map Grid.toRows)
private def box27686_25_gram1543_right : Option (Grid 12) := box27686_25_gram1543_rightRows.map Grid.ofRows
private theorem box27686_25_gram1543_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1543_run0 0 0 3 7 (96427529165306) true = box27686_25_gram1543_right := by decide +kernel

private def box27686_25_gram1544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1543_left.bind (run row27686Orientation.signs 13 0x6320527340515031327043a732a787a350736072a37153717031))).map Grid.toRows)
private def box27686_25_gram1544_run0 : Option (Grid 12) := box27686_25_gram1544_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1544_run0_eq : (box27686_25_gram1543_left.bind (run row27686Orientation.signs 13 0x6320527340515031327043a732a787a350736072a37153717031)) = box27686_25_gram1544_run0 := by decide +kernel

private theorem box27686_25_gram1544_run : box27686_25_gram1543_left.bind (run row27686Orientation.signs 13 0x6320527340515031327043a732a787a350736072a37153717031) = box27686_25_gram1544_run0 :=
  box27686_25_gram1544_run0_eq

private def box27686_25_gram1544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1544_run0 0 0 1 7 (-32805470775377) false).map Grid.toRows)
private def box27686_25_gram1544_left : Option (Grid 12) := box27686_25_gram1544_leftRows.map Grid.ofRows
private theorem box27686_25_gram1544_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1544_run0 0 0 1 7 (-32805470775377) false = box27686_25_gram1544_left := by decide +kernel

private def box27686_25_gram1544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1544_run0 0 0 1 7 (-32805470775377) true).map Grid.toRows)
private def box27686_25_gram1544_right : Option (Grid 12) := box27686_25_gram1544_rightRows.map Grid.ofRows
private theorem box27686_25_gram1544_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1544_run0 0 0 1 7 (-32805470775377) true = box27686_25_gram1544_right := by decide +kernel

private def box27686_25_gram1545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1544_left.bind (run row27686Orientation.signs 32 0x826186b996b821a796758675617598a38573a273827381732173975386715371954185419731762198a084a021a03270a94032a721a761a587a3a273a0738073a65376539143a072635275a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_25_gram1545_run0 : Option (Grid 12) := box27686_25_gram1545_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1545_run0_eq : (box27686_25_gram1544_left.bind (run row27686Orientation.signs 32 0x826186b996b821a796758675617598a38573a273827381732173975386715371954185419731762198a084a021a03270a94032a721a761a587a3a273a0738073a65376539143a072635275a1a4715471a371537143717031)) = box27686_25_gram1545_run0 := by decide +kernel

private def box27686_25_gram1545_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1545_run0.bind (run row27686Orientation.signs 12 0x826186b996b821a796758675617598a38573a27382738173))).map Grid.toRows)
private def box27686_25_gram1545_run32 : Option (Grid 12) := box27686_25_gram1545_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1545_run32_eq : (box27686_25_gram1545_run0.bind (run row27686Orientation.signs 12 0x826186b996b821a796758675617598a38573a27382738173)) = box27686_25_gram1545_run32 := by decide +kernel

private theorem box27686_25_gram1545_run : box27686_25_gram1544_left.bind (run row27686Orientation.signs 44 0x826186b996b821a796758675617598a38573a273827381732173975386715371954185419731762198a084a021a03270a94032a721a761a587a3a273a0738073a65376539143a072635275a1a4715471a371537143717031) = box27686_25_gram1545_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x826186b996b821a796758675617598a38573a273827381732173975386715371954185419731762198a084a021a03270a94032a721a761a587a3a273a0738073a65376539143a072635275a1a4715471a371537143717031 box27686_25_gram1545_run0_eq (box27686_25_gram1545_run32_eq)

def box27686_25_gram1545 : Tree 12 := .close 44 0x826186b996b821a796758675617598a38573a273827381732173975386715371954185419731762198a084a021a03270a94032a721a761a587a3a273a0738073a65376539143a072635275a1a4715471a371537143717031
private theorem box27686_25_gram1545_checked : box27686_25_gram1545.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1544_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1545_run (by decide +kernel)

private def box27686_25_gram1546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1544_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967598a3975386719541762198a0a9409740213021a761a5a2738173a653765391436352327043a732a787a35273a0738073a07275a1a4715471a37153717031))).map Grid.toRows)
private def box27686_25_gram1546_run0 : Option (Grid 12) := box27686_25_gram1546_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1546_run0_eq : (box27686_25_gram1544_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967598a3975386719541762198a0a9409740213021a761a5a2738173a653765391436352327043a732a787a35273a0738073a07275a1a4715471a37153717031)) = box27686_25_gram1546_run0 := by decide +kernel

private def box27686_25_gram1546_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1546_run0.bind (run row27686Orientation.signs 3 0x86b996b898b6))).map Grid.toRows)
private def box27686_25_gram1546_run32 : Option (Grid 12) := box27686_25_gram1546_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1546_run32_eq : (box27686_25_gram1546_run0.bind (run row27686Orientation.signs 3 0x86b996b898b6)) = box27686_25_gram1546_run32 := by decide +kernel

private theorem box27686_25_gram1546_run : box27686_25_gram1544_right.bind (run row27686Orientation.signs 35 0x86b996b898b6967598a3975386719541762198a0a9409740213021a761a5a2738173a653765391436352327043a732a787a35273a0738073a07275a1a4715471a37153717031) = box27686_25_gram1546_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x86b996b898b6967598a3975386719541762198a0a9409740213021a761a5a2738173a653765391436352327043a732a787a35273a0738073a07275a1a4715471a37153717031 box27686_25_gram1546_run0_eq (box27686_25_gram1546_run32_eq)

def box27686_25_gram1546 : Tree 12 := .close 35 0x86b996b898b6967598a3975386719541762198a0a9409740213021a761a5a2738173a653765391436352327043a732a787a35273a0738073a07275a1a4715471a37153717031
private theorem box27686_25_gram1546_checked : box27686_25_gram1546.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1544_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1546_run (by decide +kernel)

def box27686_25_gram1544 : Tree 12 := .split 13 0x6320527340515031327043a732a787a350736072a37153717031 1 7 (-32805470775377) box27686_25_gram1545 box27686_25_gram1546
private theorem box27686_25_gram1544_checked : box27686_25_gram1544.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1543_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1544_run box27686_25_gram1544_left_eq box27686_25_gram1544_right_eq box27686_25_gram1545_checked box27686_25_gram1546_checked

private def box27686_25_gram1547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1543_right.bind (run row27686Orientation.signs 5 0x327043a732a7a3717031))).map Grid.toRows)
private def box27686_25_gram1547_run0 : Option (Grid 12) := box27686_25_gram1547_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1547_run0_eq : (box27686_25_gram1543_right.bind (run row27686Orientation.signs 5 0x327043a732a7a3717031)) = box27686_25_gram1547_run0 := by decide +kernel

private theorem box27686_25_gram1547_run : box27686_25_gram1543_right.bind (run row27686Orientation.signs 5 0x327043a732a7a3717031) = box27686_25_gram1547_run0 :=
  box27686_25_gram1547_run0_eq

private def box27686_25_gram1547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1547_run0 0 0 1 7 (-32805470775377) false).map Grid.toRows)
private def box27686_25_gram1547_left : Option (Grid 12) := box27686_25_gram1547_leftRows.map Grid.ofRows
private theorem box27686_25_gram1547_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1547_run0 0 0 1 7 (-32805470775377) false = box27686_25_gram1547_left := by decide +kernel

private def box27686_25_gram1547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1547_run0 0 0 1 7 (-32805470775377) true).map Grid.toRows)
private def box27686_25_gram1547_right : Option (Grid 12) := box27686_25_gram1547_rightRows.map Grid.ofRows
private theorem box27686_25_gram1547_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1547_run0 0 0 1 7 (-32805470775377) true = box27686_25_gram1547_right := by decide +kernel

private def box27686_25_gram1548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1547_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758675637597539843867195418541762198a084a09740213021a761a585738073a653769263525471403192a03270a940632032a787a3a2735273a0739143a072607275a1a471a3715371437197317031))).map Grid.toRows)
private def box27686_25_gram1548_run0 : Option (Grid 12) := box27686_25_gram1548_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1548_run0_eq : (box27686_25_gram1547_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758675637597539843867195418541762198a084a09740213021a761a585738073a653769263525471403192a03270a940632032a787a3a2735273a0739143a072607275a1a471a3715371437197317031)) = box27686_25_gram1548_run0 := by decide +kernel

private def box27686_25_gram1548_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1548_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b6967586756375975398438671954185417621))).map Grid.toRows)
private def box27686_25_gram1548_run32 : Option (Grid 12) := box27686_25_gram1548_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1548_run32_eq : (box27686_25_gram1548_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b6967586756375975398438671954185417621)) = box27686_25_gram1548_run32 := by decide +kernel

private theorem box27686_25_gram1548_run : box27686_25_gram1547_left.bind (run row27686Orientation.signs 45 0x63b996b8b39898b696758675637597539843867195418541762198a084a09740213021a761a585738073a653769263525471403192a03270a940632032a787a3a2735273a0739143a072607275a1a471a3715371437197317031) = box27686_25_gram1548_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x63b996b8b39898b696758675637597539843867195418541762198a084a09740213021a761a585738073a653769263525471403192a03270a940632032a787a3a2735273a0739143a072607275a1a471a3715371437197317031 box27686_25_gram1548_run0_eq (box27686_25_gram1548_run32_eq)

def box27686_25_gram1548 : Tree 12 := .close 45 0x63b996b8b39898b696758675637597539843867195418541762198a084a09740213021a761a585738073a653769263525471403192a03270a940632032a787a3a2735273a0739143a072607275a1a471a3715371437197317031
private theorem box27686_25_gram1548_checked : box27686_25_gram1548.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1547_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1548_run (by decide +kernel)

private def box27686_25_gram1549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1547_right.bind (run row27686Orientation.signs 32 0x96b898b6967598a39753a3728671a2719541762198a0a94097402130321021a761a581738073a65391439043635252a154715371a2714051503132a02130632043a732a721a787a3a2735273a0735073a072607275a15471a371537143717031))).map Grid.toRows)
private def box27686_25_gram1549_run0 : Option (Grid 12) := box27686_25_gram1549_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1549_run0_eq : (box27686_25_gram1547_right.bind (run row27686Orientation.signs 32 0x96b898b6967598a39753a3728671a2719541762198a0a94097402130321021a761a581738073a65391439043635252a154715371a2714051503132a02130632043a732a721a787a3a2735273a0735073a072607275a15471a371537143717031)) = box27686_25_gram1549_run0 := by decide +kernel

private def box27686_25_gram1549_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1549_run0.bind (run row27686Orientation.signs 16 0x96b898b6967598a39753a3728671a2719541762198a0a94097402130321021a7))).map Grid.toRows)
private def box27686_25_gram1549_run32 : Option (Grid 12) := box27686_25_gram1549_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1549_run32_eq : (box27686_25_gram1549_run0.bind (run row27686Orientation.signs 16 0x96b898b6967598a39753a3728671a2719541762198a0a94097402130321021a7)) = box27686_25_gram1549_run32 := by decide +kernel

private theorem box27686_25_gram1549_run : box27686_25_gram1547_right.bind (run row27686Orientation.signs 48 0x96b898b6967598a39753a3728671a2719541762198a0a94097402130321021a761a581738073a65391439043635252a154715371a2714051503132a02130632043a732a721a787a3a2735273a0735073a072607275a15471a371537143717031) = box27686_25_gram1549_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x96b898b6967598a39753a3728671a2719541762198a0a94097402130321021a761a581738073a65391439043635252a154715371a2714051503132a02130632043a732a721a787a3a2735273a0735073a072607275a15471a371537143717031 box27686_25_gram1549_run0_eq (box27686_25_gram1549_run32_eq)

def box27686_25_gram1549 : Tree 12 := .close 48 0x96b898b6967598a39753a3728671a2719541762198a0a94097402130321021a761a581738073a65391439043635252a154715371a2714051503132a02130632043a732a721a787a3a2735273a0735073a072607275a15471a371537143717031
private theorem box27686_25_gram1549_checked : box27686_25_gram1549.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1547_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1549_run (by decide +kernel)

def box27686_25_gram1547 : Tree 12 := .split 5 0x327043a732a7a3717031 1 7 (-32805470775377) box27686_25_gram1548 box27686_25_gram1549
private theorem box27686_25_gram1547_checked : box27686_25_gram1547.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1543_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1547_run box27686_25_gram1547_left_eq box27686_25_gram1547_right_eq box27686_25_gram1548_checked box27686_25_gram1549_checked

def box27686_25_gram1543 : Tree 12 := .split 3 0x75a154a1a471 3 7 (96427529165306) box27686_25_gram1544 box27686_25_gram1547
private theorem box27686_25_gram1543_checked : box27686_25_gram1543.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1535_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1543_run box27686_25_gram1543_left_eq box27686_25_gram1543_right_eq box27686_25_gram1544_checked box27686_25_gram1547_checked

def box27686_25_gram1535 : Tree 12 := .split 0 0x0 1 10 (106521794291261) box27686_25_gram1536 box27686_25_gram1543
theorem box27686_25_gram1535_checked : box27686_25_gram1535.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1519_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1535_run box27686_25_gram1535_left_eq box27686_25_gram1535_right_eq box27686_25_gram1536_checked box27686_25_gram1543_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
