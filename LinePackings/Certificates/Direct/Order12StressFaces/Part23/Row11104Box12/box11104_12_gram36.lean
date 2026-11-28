module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box12.Bounds

/-! # Gram checks for row 11104 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11104_12_gram36_run : box11104_12_gram35_left.bind (run row11104Orientation.signs 0 0x0) = box11104_12_gram35_left :=
  run_from_zero row11104Orientation.signs 0 box11104_12_gram35_left

private def box11104_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram35_left 0 0 3 4 (46096731560641) false).map Grid.toRows)
private def box11104_12_gram36_left : Option (Grid 12) := box11104_12_gram36_leftRows.map Grid.ofRows
private theorem box11104_12_gram36_left_eq : splitChild? row11104Orientation.signs box11104_12_gram35_left 0 0 3 4 (46096731560641) false = box11104_12_gram36_left := by decide +kernel

private def box11104_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram35_left 0 0 3 4 (46096731560641) true).map Grid.toRows)
private def box11104_12_gram36_right : Option (Grid 12) := box11104_12_gram36_rightRows.map Grid.ofRows
private theorem box11104_12_gram36_right_eq : splitChild? row11104Orientation.signs box11104_12_gram35_left 0 0 3 4 (46096731560641) true = box11104_12_gram36_right := by decide +kernel

private def box11104_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram36_left.bind (run row11104Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11104_12_gram37_run0 : Option (Grid 12) := box11104_12_gram37_run0Rows.map Grid.ofRows
private theorem box11104_12_gram37_run0_eq : (box11104_12_gram36_left.bind (run row11104Orientation.signs 1 0x4031)) = box11104_12_gram37_run0 := by decide +kernel

private theorem box11104_12_gram37_run : box11104_12_gram36_left.bind (run row11104Orientation.signs 1 0x4031) = box11104_12_gram37_run0 :=
  box11104_12_gram37_run0_eq

private def box11104_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram37_run0 0 0 3 6 (79800996518553) false).map Grid.toRows)
private def box11104_12_gram37_left : Option (Grid 12) := box11104_12_gram37_leftRows.map Grid.ofRows
private theorem box11104_12_gram37_left_eq : splitChild? row11104Orientation.signs box11104_12_gram37_run0 0 0 3 6 (79800996518553) false = box11104_12_gram37_left := by decide +kernel

private def box11104_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram37_run0 0 0 3 6 (79800996518553) true).map Grid.toRows)
private def box11104_12_gram37_right : Option (Grid 12) := box11104_12_gram37_rightRows.map Grid.ofRows
private theorem box11104_12_gram37_right_eq : splitChild? row11104Orientation.signs box11104_12_gram37_run0 0 0 3 6 (79800996518553) true = box11104_12_gram37_right := by decide +kernel

private def box11104_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram37_left.bind (run row11104Orientation.signs 7 0x8193b6737063b397936460436031))).map Grid.toRows)
private def box11104_12_gram38_run0 : Option (Grid 12) := box11104_12_gram38_run0Rows.map Grid.ofRows
private theorem box11104_12_gram38_run0_eq : (box11104_12_gram37_left.bind (run row11104Orientation.signs 7 0x8193b6737063b397936460436031)) = box11104_12_gram38_run0 := by decide +kernel

private theorem box11104_12_gram38_run : box11104_12_gram37_left.bind (run row11104Orientation.signs 7 0x8193b6737063b397936460436031) = box11104_12_gram38_run0 :=
  box11104_12_gram38_run0_eq

private def box11104_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram38_run0 0 0 3 4 (36342446522549) false).map Grid.toRows)
private def box11104_12_gram38_left : Option (Grid 12) := box11104_12_gram38_leftRows.map Grid.ofRows
private theorem box11104_12_gram38_left_eq : splitChild? row11104Orientation.signs box11104_12_gram38_run0 0 0 3 4 (36342446522549) false = box11104_12_gram38_left := by decide +kernel

private def box11104_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram38_run0 0 0 3 4 (36342446522549) true).map Grid.toRows)
private def box11104_12_gram38_right : Option (Grid 12) := box11104_12_gram38_rightRows.map Grid.ofRows
private theorem box11104_12_gram38_right_eq : splitChild? row11104Orientation.signs box11104_12_gram38_run0 0 0 3 4 (36342446522549) true = box11104_12_gram38_right := by decide +kernel

private def box11104_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram38_left.bind (run row11104Orientation.signs 32 0x75b88790b4838763b563864380436532b6719031752132602140b197849372635163706375439143904360313260b39797649364b18374637163654381436143604340317430))).map Grid.toRows)
private def box11104_12_gram39_run0 : Option (Grid 12) := box11104_12_gram39_run0Rows.map Grid.ofRows
private theorem box11104_12_gram39_run0_eq : (box11104_12_gram38_left.bind (run row11104Orientation.signs 32 0x75b88790b4838763b563864380436532b6719031752132602140b197849372635163706375439143904360313260b39797649364b18374637163654381436143604340317430)) = box11104_12_gram39_run0 := by decide +kernel

private def box11104_12_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram39_run0.bind (run row11104Orientation.signs 3 0x75b88790b483))).map Grid.toRows)
private def box11104_12_gram39_run32 : Option (Grid 12) := box11104_12_gram39_run32Rows.map Grid.ofRows
private theorem box11104_12_gram39_run32_eq : (box11104_12_gram39_run0.bind (run row11104Orientation.signs 3 0x75b88790b483)) = box11104_12_gram39_run32 := by decide +kernel

private theorem box11104_12_gram39_run : box11104_12_gram38_left.bind (run row11104Orientation.signs 35 0x75b88790b4838763b563864380436532b6719031752132602140b197849372635163706375439143904360313260b39797649364b18374637163654381436143604340317430) = box11104_12_gram39_run32 :=
  run_from_eq row11104Orientation.signs 32 3 0x75b88790b4838763b563864380436532b6719031752132602140b197849372635163706375439143904360313260b39797649364b18374637163654381436143604340317430 box11104_12_gram39_run0_eq (box11104_12_gram39_run32_eq)

private def box11104_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram39_run32 0 0 3 6 (74479713015143) false).map Grid.toRows)
private def box11104_12_gram39_left : Option (Grid 12) := box11104_12_gram39_leftRows.map Grid.ofRows
private theorem box11104_12_gram39_left_eq : splitChild? row11104Orientation.signs box11104_12_gram39_run32 0 0 3 6 (74479713015143) false = box11104_12_gram39_left := by decide +kernel

private def box11104_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram39_run32 0 0 3 6 (74479713015143) true).map Grid.toRows)
private def box11104_12_gram39_right : Option (Grid 12) := box11104_12_gram39_rightRows.map Grid.ofRows
private theorem box11104_12_gram39_right_eq : splitChild? row11104Orientation.signs box11104_12_gram39_run32 0 0 3 6 (74479713015143) true = box11104_12_gram39_right := by decide +kernel

private def box11104_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram39_left.bind (run row11104Orientation.signs 17 0x75a4756354636532326054baa7b9b4979764b573b563756374636043653260313260))).map Grid.toRows)
private def box11104_12_gram40_run0 : Option (Grid 12) := box11104_12_gram40_run0Rows.map Grid.ofRows
private theorem box11104_12_gram40_run0_eq : (box11104_12_gram39_left.bind (run row11104Orientation.signs 17 0x75a4756354636532326054baa7b9b4979764b573b563756374636043653260313260)) = box11104_12_gram40_run0 := by decide +kernel

private theorem box11104_12_gram40_run : box11104_12_gram39_left.bind (run row11104Orientation.signs 17 0x75a4756354636532326054baa7b9b4979764b573b563756374636043653260313260) = box11104_12_gram40_run0 :=
  box11104_12_gram40_run0_eq

def box11104_12_gram40 : Tree 12 := .close 17 0x75a4756354636532326054baa7b9b4979764b573b563756374636043653260313260
private theorem box11104_12_gram40_checked : box11104_12_gram40.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram39_left = true :=
  Tree.checkToFrom_close_eq box11104_12_gram40_run (by decide +kernel)

private def box11104_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram39_right.bind (run row11104Orientation.signs 32 0x32a4a354a2545463653254ba5376a37575a43254b57375635463426365436532326054baa7b975b8b497b397a376a674a7649764b5738763b563756374636043653260313260))).map Grid.toRows)
private def box11104_12_gram41_run0 : Option (Grid 12) := box11104_12_gram41_run0Rows.map Grid.ofRows
private theorem box11104_12_gram41_run0_eq : (box11104_12_gram39_right.bind (run row11104Orientation.signs 32 0x32a4a354a2545463653254ba5376a37575a43254b57375635463426365436532326054baa7b975b8b497b397a376a674a7649764b5738763b563756374636043653260313260)) = box11104_12_gram41_run0 := by decide +kernel

private def box11104_12_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram41_run0.bind (run row11104Orientation.signs 3 0x32a4a354a254))).map Grid.toRows)
private def box11104_12_gram41_run32 : Option (Grid 12) := box11104_12_gram41_run32Rows.map Grid.ofRows
private theorem box11104_12_gram41_run32_eq : (box11104_12_gram41_run0.bind (run row11104Orientation.signs 3 0x32a4a354a254)) = box11104_12_gram41_run32 := by decide +kernel

private theorem box11104_12_gram41_run : box11104_12_gram39_right.bind (run row11104Orientation.signs 35 0x32a4a354a2545463653254ba5376a37575a43254b57375635463426365436532326054baa7b975b8b497b397a376a674a7649764b5738763b563756374636043653260313260) = box11104_12_gram41_run32 :=
  run_from_eq row11104Orientation.signs 32 3 0x32a4a354a2545463653254ba5376a37575a43254b57375635463426365436532326054baa7b975b8b497b397a376a674a7649764b5738763b563756374636043653260313260 box11104_12_gram41_run0_eq (box11104_12_gram41_run32_eq)

def box11104_12_gram41 : Tree 12 := .close 35 0x32a4a354a2545463653254ba5376a37575a43254b57375635463426365436532326054baa7b975b8b497b397a376a674a7649764b5738763b563756374636043653260313260
private theorem box11104_12_gram41_checked : box11104_12_gram41.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram39_right = true :=
  Tree.checkToFrom_close_eq box11104_12_gram41_run (by decide +kernel)

def box11104_12_gram39 : Tree 12 := .split 35 0x75b88790b4838763b563864380436532b6719031752132602140b197849372635163706375439143904360313260b39797649364b18374637163654381436143604340317430 3 6 (74479713015143) box11104_12_gram40 box11104_12_gram41
private theorem box11104_12_gram39_checked : box11104_12_gram39.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram38_left = true :=
  Tree.checkToFrom_split_eq box11104_12_gram39_run box11104_12_gram39_left_eq box11104_12_gram39_right_eq box11104_12_gram40_checked box11104_12_gram41_checked

private def box11104_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram38_right.bind (run row11104Orientation.signs 24 0xa25454a35463a2436532a3415376a375a17575a47563546351637543653254323240a7b9a376a6749764746340317430))).map Grid.toRows)
private def box11104_12_gram42_run0 : Option (Grid 12) := box11104_12_gram42_run0Rows.map Grid.ofRows
private theorem box11104_12_gram42_run0_eq : (box11104_12_gram38_right.bind (run row11104Orientation.signs 24 0xa25454a35463a2436532a3415376a375a17575a47563546351637543653254323240a7b9a376a6749764746340317430)) = box11104_12_gram42_run0 := by decide +kernel

private theorem box11104_12_gram42_run : box11104_12_gram38_right.bind (run row11104Orientation.signs 24 0xa25454a35463a2436532a3415376a375a17575a47563546351637543653254323240a7b9a376a6749764746340317430) = box11104_12_gram42_run0 :=
  box11104_12_gram42_run0_eq

def box11104_12_gram42 : Tree 12 := .close 24 0xa25454a35463a2436532a3415376a375a17575a47563546351637543653254323240a7b9a376a6749764746340317430
private theorem box11104_12_gram42_checked : box11104_12_gram42.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram38_right = true :=
  Tree.checkToFrom_close_eq box11104_12_gram42_run (by decide +kernel)

def box11104_12_gram38 : Tree 12 := .split 7 0x8193b6737063b397936460436031 3 4 (36342446522549) box11104_12_gram39 box11104_12_gram42
private theorem box11104_12_gram38_checked : box11104_12_gram38.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram37_left = true :=
  Tree.checkToFrom_split_eq box11104_12_gram38_run box11104_12_gram38_left_eq box11104_12_gram38_right_eq box11104_12_gram39_checked box11104_12_gram42_checked

private def box11104_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram37_right.bind (run row11104Orientation.signs 6 0x706360316194914393646043))).map Grid.toRows)
private def box11104_12_gram43_run0 : Option (Grid 12) := box11104_12_gram43_run0Rows.map Grid.ofRows
private theorem box11104_12_gram43_run0_eq : (box11104_12_gram37_right.bind (run row11104Orientation.signs 6 0x706360316194914393646043)) = box11104_12_gram43_run0 := by decide +kernel

private theorem box11104_12_gram43_run : box11104_12_gram37_right.bind (run row11104Orientation.signs 6 0x706360316194914393646043) = box11104_12_gram43_run0 :=
  box11104_12_gram43_run0_eq

private def box11104_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram43_run0 0 0 3 4 (36342446522549) false).map Grid.toRows)
private def box11104_12_gram43_left : Option (Grid 12) := box11104_12_gram43_leftRows.map Grid.ofRows
private theorem box11104_12_gram43_left_eq : splitChild? row11104Orientation.signs box11104_12_gram43_run0 0 0 3 4 (36342446522549) false = box11104_12_gram43_left := by decide +kernel

private def box11104_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram43_run0 0 0 3 4 (36342446522549) true).map Grid.toRows)
private def box11104_12_gram43_right : Option (Grid 12) := box11104_12_gram43_rightRows.map Grid.ofRows
private theorem box11104_12_gram43_right_eq : splitChild? row11104Orientation.signs box11104_12_gram43_run0 0 0 3 4 (36342446522549) true = box11104_12_gram43_right := by decide +kernel

private def box11104_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram43_left.bind (run row11104Orientation.signs 29 0x75212170b18372637163516370638043726190313260b5938493819395437543904360312140b397936491647463654361436043a34140317430))).map Grid.toRows)
private def box11104_12_gram44_run0 : Option (Grid 12) := box11104_12_gram44_run0Rows.map Grid.ofRows
private theorem box11104_12_gram44_run0_eq : (box11104_12_gram43_left.bind (run row11104Orientation.signs 29 0x75212170b18372637163516370638043726190313260b5938493819395437543904360312140b397936491647463654361436043a34140317430)) = box11104_12_gram44_run0 := by decide +kernel

private theorem box11104_12_gram44_run : box11104_12_gram43_left.bind (run row11104Orientation.signs 29 0x75212170b18372637163516370638043726190313260b5938493819395437543904360312140b397936491647463654361436043a34140317430) = box11104_12_gram44_run0 :=
  box11104_12_gram44_run0_eq

private def box11104_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram44_run0 0 0 3 6 (85122280021962) false).map Grid.toRows)
private def box11104_12_gram44_left : Option (Grid 12) := box11104_12_gram44_leftRows.map Grid.ofRows
private theorem box11104_12_gram44_left_eq : splitChild? row11104Orientation.signs box11104_12_gram44_run0 0 0 3 6 (85122280021962) false = box11104_12_gram44_left := by decide +kernel

private def box11104_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram44_run0 0 0 3 6 (85122280021962) true).map Grid.toRows)
private def box11104_12_gram44_right : Option (Grid 12) := box11104_12_gram44_rightRows.map Grid.ofRows
private theorem box11104_12_gram44_right_eq : splitChild? row11104Orientation.signs box11104_12_gram44_run0 0 0 3 6 (85122280021962) true = box11104_12_gram44_right := by decide +kernel

private def box11104_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram44_left.bind (run row11104Orientation.signs 32 0x607575a45463706350626052653265715170536032603254426370635062605254ba3254b5736573504354ba75b8b5738763756386436532326075b8b4978493b483b5737563653260318790326075baa7b9b397a764976493648763746342637163706386436143604360313260))).map Grid.toRows)
private def box11104_12_gram45_run0 : Option (Grid 12) := box11104_12_gram45_run0Rows.map Grid.ofRows
private theorem box11104_12_gram45_run0_eq : (box11104_12_gram44_left.bind (run row11104Orientation.signs 32 0x607575a45463706350626052653265715170536032603254426370635062605254ba3254b5736573504354ba75b8b5738763756386436532326075b8b4978493b483b5737563653260318790326075baa7b9b397a764976493648763746342637163706386436143604360313260)) = box11104_12_gram45_run0 := by decide +kernel

private def box11104_12_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram45_run0.bind (run row11104Orientation.signs 23 0x607575a45463706350626052653265715170536032603254426370635062605254ba3254b5736573504354ba75b8))).map Grid.toRows)
private def box11104_12_gram45_run32 : Option (Grid 12) := box11104_12_gram45_run32Rows.map Grid.ofRows
private theorem box11104_12_gram45_run32_eq : (box11104_12_gram45_run0.bind (run row11104Orientation.signs 23 0x607575a45463706350626052653265715170536032603254426370635062605254ba3254b5736573504354ba75b8)) = box11104_12_gram45_run32 := by decide +kernel

private theorem box11104_12_gram45_run : box11104_12_gram44_left.bind (run row11104Orientation.signs 55 0x607575a45463706350626052653265715170536032603254426370635062605254ba3254b5736573504354ba75b8b5738763756386436532326075b8b4978493b483b5737563653260318790326075baa7b9b397a764976493648763746342637163706386436143604360313260) = box11104_12_gram45_run32 :=
  run_from_eq row11104Orientation.signs 32 23 0x607575a45463706350626052653265715170536032603254426370635062605254ba3254b5736573504354ba75b8b5738763756386436532326075b8b4978493b483b5737563653260318790326075baa7b9b397a764976493648763746342637163706386436143604360313260 box11104_12_gram45_run0_eq (box11104_12_gram45_run32_eq)

def box11104_12_gram45 : Tree 12 := .close 55 0x607575a45463706350626052653265715170536032603254426370635062605254ba3254b5736573504354ba75b8b5738763756386436532326075b8b4978493b483b5737563653260318790326075baa7b9b397a764976493648763746342637163706386436143604360313260
private theorem box11104_12_gram45_checked : box11104_12_gram45.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram44_left = true :=
  Tree.checkToFrom_close_eq box11104_12_gram45_run (by decide +kernel)

private def box11104_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram44_right.bind (run row11104Orientation.signs 32 0xb072b062706272b1b671b27172612130b097b1a63276b2a5b0a5a164a254a1547063a643a2436052b671a361725151702170326054bab597a097a3764276b1a4a164a15465737563726351637063506260526532657172515170217032607063a64350435062605254bab597a37665739543504354ba75b8b597b497b483876375637263516386436532326075b8a674b593849395838763954360318790a7b9b397b19797649364746371637063864361436043))).map Grid.toRows)
private def box11104_12_gram46_run0 : Option (Grid 12) := box11104_12_gram46_run0Rows.map Grid.ofRows
private theorem box11104_12_gram46_run0_eq : (box11104_12_gram44_right.bind (run row11104Orientation.signs 32 0xb072b062706272b1b671b27172612130b097b1a63276b2a5b0a5a164a254a1547063a643a2436052b671a361725151702170326054bab597a097a3764276b1a4a164a15465737563726351637063506260526532657172515170217032607063a64350435062605254bab597a37665739543504354ba75b8b597b497b483876375637263516386436532326075b8a674b593849395838763954360318790a7b9b397b19797649364746371637063864361436043)) = box11104_12_gram46_run0 := by decide +kernel

private def box11104_12_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram46_run0.bind (run row11104Orientation.signs 32 0xb072b062706272b1b671b27172612130b097b1a63276b2a5b0a5a164a254a1547063a643a2436052b671a361725151702170326054bab597a097a3764276b1a4a164a15465737563726351637063506260526532657172515170217032607063a64350435062605254bab597a376657395435043))).map Grid.toRows)
private def box11104_12_gram46_run32 : Option (Grid 12) := box11104_12_gram46_run32Rows.map Grid.ofRows
private theorem box11104_12_gram46_run32_eq : (box11104_12_gram46_run0.bind (run row11104Orientation.signs 32 0xb072b062706272b1b671b27172612130b097b1a63276b2a5b0a5a164a254a1547063a643a2436052b671a361725151702170326054bab597a097a3764276b1a4a164a15465737563726351637063506260526532657172515170217032607063a64350435062605254bab597a376657395435043)) = box11104_12_gram46_run32 := by decide +kernel

private def box11104_12_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram46_run32.bind (run row11104Orientation.signs 26 0xb072b062706272b1b671b27172612130b097b1a63276b2a5b0a5a164a254a1547063a643a2436052b671a3617251517021703260))).map Grid.toRows)
private def box11104_12_gram46_run64 : Option (Grid 12) := box11104_12_gram46_run64Rows.map Grid.ofRows
private theorem box11104_12_gram46_run64_eq : (box11104_12_gram46_run32.bind (run row11104Orientation.signs 26 0xb072b062706272b1b671b27172612130b097b1a63276b2a5b0a5a164a254a1547063a643a2436052b671a3617251517021703260)) = box11104_12_gram46_run64 := by decide +kernel

private theorem box11104_12_gram46_run : box11104_12_gram44_right.bind (run row11104Orientation.signs 90 0xb072b062706272b1b671b27172612130b097b1a63276b2a5b0a5a164a254a1547063a643a2436052b671a361725151702170326054bab597a097a3764276b1a4a164a15465737563726351637063506260526532657172515170217032607063a64350435062605254bab597a37665739543504354ba75b8b597b497b483876375637263516386436532326075b8a674b593849395838763954360318790a7b9b397b19797649364746371637063864361436043) = box11104_12_gram46_run64 :=
  run_from_eq row11104Orientation.signs 32 58 0xb072b062706272b1b671b27172612130b097b1a63276b2a5b0a5a164a254a1547063a643a2436052b671a361725151702170326054bab597a097a3764276b1a4a164a15465737563726351637063506260526532657172515170217032607063a64350435062605254bab597a37665739543504354ba75b8b597b497b483876375637263516386436532326075b8a674b593849395838763954360318790a7b9b397b19797649364746371637063864361436043 box11104_12_gram46_run0_eq (run_from_eq row11104Orientation.signs 32 26 0xb072b062706272b1b671b27172612130b097b1a63276b2a5b0a5a164a254a1547063a643a2436052b671a361725151702170326054bab597a097a3764276b1a4a164a15465737563726351637063506260526532657172515170217032607063a64350435062605254bab597a376657395435043 box11104_12_gram46_run32_eq (box11104_12_gram46_run64_eq))

def box11104_12_gram46 : Tree 12 := .close 90 0xb072b062706272b1b671b27172612130b097b1a63276b2a5b0a5a164a254a1547063a643a2436052b671a361725151702170326054bab597a097a3764276b1a4a164a15465737563726351637063506260526532657172515170217032607063a64350435062605254bab597a37665739543504354ba75b8b597b497b483876375637263516386436532326075b8a674b593849395838763954360318790a7b9b397b19797649364746371637063864361436043
private theorem box11104_12_gram46_checked : box11104_12_gram46.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram44_right = true :=
  Tree.checkToFrom_close_eq box11104_12_gram46_run (by decide +kernel)

def box11104_12_gram44 : Tree 12 := .split 29 0x75212170b18372637163516370638043726190313260b5938493819395437543904360312140b397936491647463654361436043a34140317430 3 6 (85122280021962) box11104_12_gram45 box11104_12_gram46
private theorem box11104_12_gram44_checked : box11104_12_gram44.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram43_left = true :=
  Tree.checkToFrom_split_eq box11104_12_gram44_run box11104_12_gram44_left_eq box11104_12_gram44_right_eq box11104_12_gram45_checked box11104_12_gram46_checked

private def box11104_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram43_right.bind (run row11104Orientation.signs 22 0x42a5a243a37575a454a375634263754365325432a3413240a7b9a197a376a674976474637163654340317430))).map Grid.toRows)
private def box11104_12_gram47_run0 : Option (Grid 12) := box11104_12_gram47_run0Rows.map Grid.ofRows
private theorem box11104_12_gram47_run0_eq : (box11104_12_gram43_right.bind (run row11104Orientation.signs 22 0x42a5a243a37575a454a375634263754365325432a3413240a7b9a197a376a674976474637163654340317430)) = box11104_12_gram47_run0 := by decide +kernel

private theorem box11104_12_gram47_run : box11104_12_gram43_right.bind (run row11104Orientation.signs 22 0x42a5a243a37575a454a375634263754365325432a3413240a7b9a197a376a674976474637163654340317430) = box11104_12_gram47_run0 :=
  box11104_12_gram47_run0_eq

def box11104_12_gram47 : Tree 12 := .close 22 0x42a5a243a37575a454a375634263754365325432a3413240a7b9a197a376a674976474637163654340317430
private theorem box11104_12_gram47_checked : box11104_12_gram47.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram43_right = true :=
  Tree.checkToFrom_close_eq box11104_12_gram47_run (by decide +kernel)

def box11104_12_gram43 : Tree 12 := .split 6 0x706360316194914393646043 3 4 (36342446522549) box11104_12_gram44 box11104_12_gram47
private theorem box11104_12_gram43_checked : box11104_12_gram43.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram37_right = true :=
  Tree.checkToFrom_split_eq box11104_12_gram43_run box11104_12_gram43_left_eq box11104_12_gram43_right_eq box11104_12_gram44_checked box11104_12_gram47_checked

def box11104_12_gram37 : Tree 12 := .split 1 0x4031 3 6 (79800996518553) box11104_12_gram38 box11104_12_gram43
private theorem box11104_12_gram37_checked : box11104_12_gram37.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram36_left = true :=
  Tree.checkToFrom_split_eq box11104_12_gram37_run box11104_12_gram37_left_eq box11104_12_gram37_right_eq box11104_12_gram38_checked box11104_12_gram43_checked

private def box11104_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram36_right.bind (run row11104Orientation.signs 8 0x92437562653274327263324093644031))).map Grid.toRows)
private def box11104_12_gram48_run0 : Option (Grid 12) := box11104_12_gram48_run0Rows.map Grid.ofRows
private theorem box11104_12_gram48_run0_eq : (box11104_12_gram36_right.bind (run row11104Orientation.signs 8 0x92437562653274327263324093644031)) = box11104_12_gram48_run0 := by decide +kernel

private theorem box11104_12_gram48_run : box11104_12_gram36_right.bind (run row11104Orientation.signs 8 0x92437562653274327263324093644031) = box11104_12_gram48_run0 :=
  box11104_12_gram48_run0_eq

private def box11104_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram48_run0 0 0 3 6 (79800996518553) false).map Grid.toRows)
private def box11104_12_gram48_left : Option (Grid 12) := box11104_12_gram48_leftRows.map Grid.ofRows
private theorem box11104_12_gram48_left_eq : splitChild? row11104Orientation.signs box11104_12_gram48_run0 0 0 3 6 (79800996518553) false = box11104_12_gram48_left := by decide +kernel

private def box11104_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram48_run0 0 0 3 6 (79800996518553) true).map Grid.toRows)
private def box11104_12_gram48_right : Option (Grid 12) := box11104_12_gram48_rightRows.map Grid.ofRows
private theorem box11104_12_gram48_right_eq : splitChild? row11104Orientation.signs box11104_12_gram48_run0 0 0 3 6 (79800996518553) true = box11104_12_gram48_right := by decide +kernel

private def box11104_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram48_left.bind (run row11104Orientation.signs 12 0xa197a376a6749143a7b997649364a2547463546342637163))).map Grid.toRows)
private def box11104_12_gram49_run0 : Option (Grid 12) := box11104_12_gram49_run0Rows.map Grid.ofRows
private theorem box11104_12_gram49_run0_eq : (box11104_12_gram48_left.bind (run row11104Orientation.signs 12 0xa197a376a6749143a7b997649364a2547463546342637163)) = box11104_12_gram49_run0 := by decide +kernel

private theorem box11104_12_gram49_run : box11104_12_gram48_left.bind (run row11104Orientation.signs 12 0xa197a376a6749143a7b997649364a2547463546342637163) = box11104_12_gram49_run0 :=
  box11104_12_gram49_run0_eq

private def box11104_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram49_run0 0 0 3 4 (55851016598732) false).map Grid.toRows)
private def box11104_12_gram49_left : Option (Grid 12) := box11104_12_gram49_leftRows.map Grid.ofRows
private theorem box11104_12_gram49_left_eq : splitChild? row11104Orientation.signs box11104_12_gram49_run0 0 0 3 4 (55851016598732) false = box11104_12_gram49_left := by decide +kernel

private def box11104_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram49_run0 0 0 3 4 (55851016598732) true).map Grid.toRows)
private def box11104_12_gram49_right : Option (Grid 12) := box11104_12_gram49_rightRows.map Grid.ofRows
private theorem box11104_12_gram49_right_eq : splitChild? row11104Orientation.signs box11104_12_gram49_run0 0 0 3 4 (55851016598732) true = box11104_12_gram49_right := by decide +kernel

private def box11104_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram49_left.bind (run row11104Orientation.signs 17 0xa253a243a3425376a375a27575a4a7647563746354637263a653a2536532a3413240))).map Grid.toRows)
private def box11104_12_gram50_run0 : Option (Grid 12) := box11104_12_gram50_run0Rows.map Grid.ofRows
private theorem box11104_12_gram50_run0_eq : (box11104_12_gram49_left.bind (run row11104Orientation.signs 17 0xa253a243a3425376a375a27575a4a7647563746354637263a653a2536532a3413240)) = box11104_12_gram50_run0 := by decide +kernel

private theorem box11104_12_gram50_run : box11104_12_gram49_left.bind (run row11104Orientation.signs 17 0xa253a243a3425376a375a27575a4a7647563746354637263a653a2536532a3413240) = box11104_12_gram50_run0 :=
  box11104_12_gram50_run0_eq

def box11104_12_gram50 : Tree 12 := .close 17 0xa253a243a3425376a375a27575a4a7647563746354637263a653a2536532a3413240
private theorem box11104_12_gram50_checked : box11104_12_gram50.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram49_left = true :=
  Tree.checkToFrom_close_eq box11104_12_gram50_run (by decide +kernel)

private def box11104_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram49_right.bind (run row11104Orientation.signs 26 0xa25454a34263a243a3525432a3413240a1975376a36575a4a674a274a76497647463546372634263a65365325432a34140313240))).map Grid.toRows)
private def box11104_12_gram51_run0 : Option (Grid 12) := box11104_12_gram51_run0Rows.map Grid.ofRows
private theorem box11104_12_gram51_run0_eq : (box11104_12_gram49_right.bind (run row11104Orientation.signs 26 0xa25454a34263a243a3525432a3413240a1975376a36575a4a674a274a76497647463546372634263a65365325432a34140313240)) = box11104_12_gram51_run0 := by decide +kernel

private theorem box11104_12_gram51_run : box11104_12_gram49_right.bind (run row11104Orientation.signs 26 0xa25454a34263a243a3525432a3413240a1975376a36575a4a674a274a76497647463546372634263a65365325432a34140313240) = box11104_12_gram51_run0 :=
  box11104_12_gram51_run0_eq

def box11104_12_gram51 : Tree 12 := .close 26 0xa25454a34263a243a3525432a3413240a1975376a36575a4a674a274a76497647463546372634263a65365325432a34140313240
private theorem box11104_12_gram51_checked : box11104_12_gram51.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram49_right = true :=
  Tree.checkToFrom_close_eq box11104_12_gram51_run (by decide +kernel)

def box11104_12_gram49 : Tree 12 := .split 12 0xa197a376a6749143a7b997649364a2547463546342637163 3 4 (55851016598732) box11104_12_gram50 box11104_12_gram51
private theorem box11104_12_gram49_checked : box11104_12_gram49.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram48_left = true :=
  Tree.checkToFrom_split_eq box11104_12_gram49_run box11104_12_gram49_left_eq box11104_12_gram49_right_eq box11104_12_gram50_checked box11104_12_gram51_checked

private def box11104_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram48_right.bind (run row11104Orientation.signs 32 0x75b8b57372638753a253a3413240b5a8a197a376a87575a4a674a64391435432a341a840a7b9b398a197a097a274976493649164a254876375637463546372634263716370636143906265326031))).map Grid.toRows)
private def box11104_12_gram52_run0 : Option (Grid 12) := box11104_12_gram52_run0Rows.map Grid.ofRows
private theorem box11104_12_gram52_run0_eq : (box11104_12_gram48_right.bind (run row11104Orientation.signs 32 0x75b8b57372638753a253a3413240b5a8a197a376a87575a4a674a64391435432a341a840a7b9b398a197a097a274976493649164a254876375637463546372634263716370636143906265326031)) = box11104_12_gram52_run0 := by decide +kernel

private def box11104_12_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram52_run0.bind (run row11104Orientation.signs 7 0x75b8b57372638753a253a3413240))).map Grid.toRows)
private def box11104_12_gram52_run32 : Option (Grid 12) := box11104_12_gram52_run32Rows.map Grid.ofRows
private theorem box11104_12_gram52_run32_eq : (box11104_12_gram52_run0.bind (run row11104Orientation.signs 7 0x75b8b57372638753a253a3413240)) = box11104_12_gram52_run32 := by decide +kernel

private theorem box11104_12_gram52_run : box11104_12_gram48_right.bind (run row11104Orientation.signs 39 0x75b8b57372638753a253a3413240b5a8a197a376a87575a4a674a64391435432a341a840a7b9b398a197a097a274976493649164a254876375637463546372634263716370636143906265326031) = box11104_12_gram52_run32 :=
  run_from_eq row11104Orientation.signs 32 7 0x75b8b57372638753a253a3413240b5a8a197a376a87575a4a674a64391435432a341a840a7b9b398a197a097a274976493649164a254876375637463546372634263716370636143906265326031 box11104_12_gram52_run0_eq (box11104_12_gram52_run32_eq)

private def box11104_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram52_run32 0 0 3 4 (55851016598732) false).map Grid.toRows)
private def box11104_12_gram52_left : Option (Grid 12) := box11104_12_gram52_leftRows.map Grid.ofRows
private theorem box11104_12_gram52_left_eq : splitChild? row11104Orientation.signs box11104_12_gram52_run32 0 0 3 4 (55851016598732) false = box11104_12_gram52_left := by decide +kernel

private def box11104_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram52_run32 0 0 3 4 (55851016598732) true).map Grid.toRows)
private def box11104_12_gram52_right : Option (Grid 12) := box11104_12_gram52_rightRows.map Grid.ofRows
private theorem box11104_12_gram52_right_eq : splitChild? row11104Orientation.signs box11104_12_gram52_run32 0 0 3 4 (55851016598732) true = box11104_12_gram52_right := by decide +kernel

private def box11104_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram52_left.bind (run row11104Orientation.signs 13 0xa352a3425376a275327575a4a274a7647463a6435432a3413240))).map Grid.toRows)
private def box11104_12_gram53_run0 : Option (Grid 12) := box11104_12_gram53_run0Rows.map Grid.ofRows
private theorem box11104_12_gram53_run0_eq : (box11104_12_gram52_left.bind (run row11104Orientation.signs 13 0xa352a3425376a275327575a4a274a7647463a6435432a3413240)) = box11104_12_gram53_run0 := by decide +kernel

private theorem box11104_12_gram53_run : box11104_12_gram52_left.bind (run row11104Orientation.signs 13 0xa352a3425376a275327575a4a274a7647463a6435432a3413240) = box11104_12_gram53_run0 :=
  box11104_12_gram53_run0_eq

def box11104_12_gram53 : Tree 12 := .close 13 0xa352a3425376a275327575a4a274a7647463a6435432a3413240
private theorem box11104_12_gram53_checked : box11104_12_gram53.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram52_left = true :=
  Tree.checkToFrom_close_eq box11104_12_gram53_run (by decide +kernel)

private def box11104_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram52_right.bind (run row11104Orientation.signs 13 0x637575a454a3a7637463a753a643a372a73265325432a3413240))).map Grid.toRows)
private def box11104_12_gram54_run0 : Option (Grid 12) := box11104_12_gram54_run0Rows.map Grid.ofRows
private theorem box11104_12_gram54_run0_eq : (box11104_12_gram52_right.bind (run row11104Orientation.signs 13 0x637575a454a3a7637463a753a643a372a73265325432a3413240)) = box11104_12_gram54_run0 := by decide +kernel

private theorem box11104_12_gram54_run : box11104_12_gram52_right.bind (run row11104Orientation.signs 13 0x637575a454a3a7637463a753a643a372a73265325432a3413240) = box11104_12_gram54_run0 :=
  box11104_12_gram54_run0_eq

def box11104_12_gram54 : Tree 12 := .close 13 0x637575a454a3a7637463a753a643a372a73265325432a3413240
private theorem box11104_12_gram54_checked : box11104_12_gram54.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram52_right = true :=
  Tree.checkToFrom_close_eq box11104_12_gram54_run (by decide +kernel)

def box11104_12_gram52 : Tree 12 := .split 39 0x75b8b57372638753a253a3413240b5a8a197a376a87575a4a674a64391435432a341a840a7b9b398a197a097a274976493649164a254876375637463546372634263716370636143906265326031 3 4 (55851016598732) box11104_12_gram53 box11104_12_gram54
private theorem box11104_12_gram52_checked : box11104_12_gram52.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram48_right = true :=
  Tree.checkToFrom_split_eq box11104_12_gram52_run box11104_12_gram52_left_eq box11104_12_gram52_right_eq box11104_12_gram53_checked box11104_12_gram54_checked

def box11104_12_gram48 : Tree 12 := .split 8 0x92437562653274327263324093644031 3 6 (79800996518553) box11104_12_gram49 box11104_12_gram52
private theorem box11104_12_gram48_checked : box11104_12_gram48.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram36_right = true :=
  Tree.checkToFrom_split_eq box11104_12_gram48_run box11104_12_gram48_left_eq box11104_12_gram48_right_eq box11104_12_gram49_checked box11104_12_gram52_checked

def box11104_12_gram36 : Tree 12 := .split 0 0x0 3 4 (46096731560641) box11104_12_gram37 box11104_12_gram48
theorem box11104_12_gram36_checked : box11104_12_gram36.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram35_left = true :=
  Tree.checkToFrom_split_eq box11104_12_gram36_run box11104_12_gram36_left_eq box11104_12_gram36_right_eq box11104_12_gram37_checked box11104_12_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
