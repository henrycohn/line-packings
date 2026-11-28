module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_19_gram1518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1490_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_19_gram1518_run0 : Option (Grid 12) := box27686_19_gram1518_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1518_run0_eq : (box27686_19_gram1490_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_19_gram1518_run0 := by decide +kernel

private theorem box27686_19_gram1518_run : box27686_19_gram1490_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_19_gram1518_run0 :=
  box27686_19_gram1518_run0_eq

private def box27686_19_gram1518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1518_run0 0 0 3 7 (76643224788993) false).map Grid.toRows)
private def box27686_19_gram1518_left : Option (Grid 12) := box27686_19_gram1518_leftRows.map Grid.ofRows
private theorem box27686_19_gram1518_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1518_run0 0 0 3 7 (76643224788993) false = box27686_19_gram1518_left := by decide +kernel

private def box27686_19_gram1518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1518_run0 0 0 3 7 (76643224788993) true).map Grid.toRows)
private def box27686_19_gram1518_right : Option (Grid 12) := box27686_19_gram1518_rightRows.map Grid.ofRows
private theorem box27686_19_gram1518_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1518_run0 0 0 3 7 (76643224788993) true = box27686_19_gram1518_right := by decide +kernel

private def box27686_19_gram1519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1518_left.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_19_gram1519_run0 : Option (Grid 12) := box27686_19_gram1519_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1519_run0_eq : (box27686_19_gram1518_left.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_19_gram1519_run0 := by decide +kernel

private theorem box27686_19_gram1519_run : box27686_19_gram1518_left.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_19_gram1519_run0 :=
  box27686_19_gram1519_run0_eq

private def box27686_19_gram1519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1519_run0 0 0 1 7 (-58290243255845) false).map Grid.toRows)
private def box27686_19_gram1519_left : Option (Grid 12) := box27686_19_gram1519_leftRows.map Grid.ofRows
private theorem box27686_19_gram1519_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1519_run0 0 0 1 7 (-58290243255845) false = box27686_19_gram1519_left := by decide +kernel

private def box27686_19_gram1519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1519_run0 0 0 1 7 (-58290243255845) true).map Grid.toRows)
private def box27686_19_gram1519_right : Option (Grid 12) := box27686_19_gram1519_rightRows.map Grid.ofRows
private theorem box27686_19_gram1519_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1519_run0 0 0 1 7 (-58290243255845) true = box27686_19_gram1519_right := by decide +kernel

private def box27686_19_gram1520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1519_left.bind (run row27686Orientation.signs 6 0x76a2a2733270a07397317031))).map Grid.toRows)
private def box27686_19_gram1520_run0 : Option (Grid 12) := box27686_19_gram1520_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1520_run0_eq : (box27686_19_gram1519_left.bind (run row27686Orientation.signs 6 0x76a2a2733270a07397317031)) = box27686_19_gram1520_run0 := by decide +kernel

private theorem box27686_19_gram1520_run : box27686_19_gram1519_left.bind (run row27686Orientation.signs 6 0x76a2a2733270a07397317031) = box27686_19_gram1520_run0 :=
  box27686_19_gram1520_run0_eq

private def box27686_19_gram1520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1520_run0 0 0 1 10 (150100704149380) false).map Grid.toRows)
private def box27686_19_gram1520_left : Option (Grid 12) := box27686_19_gram1520_leftRows.map Grid.ofRows
private theorem box27686_19_gram1520_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1520_run0 0 0 1 10 (150100704149380) false = box27686_19_gram1520_left := by decide +kernel

private def box27686_19_gram1520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1520_run0 0 0 1 10 (150100704149380) true).map Grid.toRows)
private def box27686_19_gram1520_right : Option (Grid 12) := box27686_19_gram1520_rightRows.map Grid.ofRows
private theorem box27686_19_gram1520_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1520_run0 0 0 1 10 (150100704149380) true = box27686_19_gram1520_right := by decide +kernel

private def box27686_19_gram1521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1520_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_19_gram1521_run0 : Option (Grid 12) := box27686_19_gram1521_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1521_run0_eq : (box27686_19_gram1520_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_19_gram1521_run0 := by decide +kernel

private theorem box27686_19_gram1521_run : box27686_19_gram1520_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_19_gram1521_run0 :=
  box27686_19_gram1521_run0_eq

private def box27686_19_gram1521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1521_run0 0 0 3 7 (70695996724500) false).map Grid.toRows)
private def box27686_19_gram1521_left : Option (Grid 12) := box27686_19_gram1521_leftRows.map Grid.ofRows
private theorem box27686_19_gram1521_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1521_run0 0 0 3 7 (70695996724500) false = box27686_19_gram1521_left := by decide +kernel

private def box27686_19_gram1521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1521_run0 0 0 3 7 (70695996724500) true).map Grid.toRows)
private def box27686_19_gram1521_right : Option (Grid 12) := box27686_19_gram1521_rightRows.map Grid.ofRows
private theorem box27686_19_gram1521_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1521_run0 0 0 3 7 (70695996724500) true = box27686_19_gram1521_right := by decide +kernel

private def box27686_19_gram1522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1521_left.bind (run row27686Orientation.signs 31 0x86b996b898b696718621762161a581939873a6219840974061a5a273827321738073a6539143904363524031327084a743a787a352736372a37153717031))).map Grid.toRows)
private def box27686_19_gram1522_run0 : Option (Grid 12) := box27686_19_gram1522_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1522_run0_eq : (box27686_19_gram1521_left.bind (run row27686Orientation.signs 31 0x86b996b898b696718621762161a581939873a6219840974061a5a273827321738073a6539143904363524031327084a743a787a352736372a37153717031)) = box27686_19_gram1522_run0 := by decide +kernel

private theorem box27686_19_gram1522_run : box27686_19_gram1521_left.bind (run row27686Orientation.signs 31 0x86b996b898b696718621762161a581939873a6219840974061a5a273827321738073a6539143904363524031327084a743a787a352736372a37153717031) = box27686_19_gram1522_run0 :=
  box27686_19_gram1522_run0_eq

def box27686_19_gram1522 : Tree 12 := .close 31 0x86b996b898b696718621762161a581939873a6219840974061a5a273827321738073a6539143904363524031327084a743a787a352736372a37153717031
private theorem box27686_19_gram1522_checked : box27686_19_gram1522.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1521_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1522_run (by decide +kernel)

private def box27686_19_gram1523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1521_right.bind (run row27686Orientation.signs 32 0x819798b687a3a382873296718261862186b996756175819398739671957176219840974061a5a273827321738073a65376539143904363524031327084a743a732a787a352736372a37153717031))).map Grid.toRows)
private def box27686_19_gram1523_run0 : Option (Grid 12) := box27686_19_gram1523_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1523_run0_eq : (box27686_19_gram1521_right.bind (run row27686Orientation.signs 32 0x819798b687a3a382873296718261862186b996756175819398739671957176219840974061a5a273827321738073a65376539143904363524031327084a743a732a787a352736372a37153717031)) = box27686_19_gram1523_run0 := by decide +kernel

private def box27686_19_gram1523_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1523_run0.bind (run row27686Orientation.signs 7 0x819798b687a3a382873296718261))).map Grid.toRows)
private def box27686_19_gram1523_run32 : Option (Grid 12) := box27686_19_gram1523_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1523_run32_eq : (box27686_19_gram1523_run0.bind (run row27686Orientation.signs 7 0x819798b687a3a382873296718261)) = box27686_19_gram1523_run32 := by decide +kernel

private theorem box27686_19_gram1523_run : box27686_19_gram1521_right.bind (run row27686Orientation.signs 39 0x819798b687a3a382873296718261862186b996756175819398739671957176219840974061a5a273827321738073a65376539143904363524031327084a743a732a787a352736372a37153717031) = box27686_19_gram1523_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x819798b687a3a382873296718261862186b996756175819398739671957176219840974061a5a273827321738073a65376539143904363524031327084a743a732a787a352736372a37153717031 box27686_19_gram1523_run0_eq (box27686_19_gram1523_run32_eq)

def box27686_19_gram1523 : Tree 12 := .close 39 0x819798b687a3a382873296718261862186b996756175819398739671957176219840974061a5a273827321738073a65376539143904363524031327084a743a732a787a352736372a37153717031
private theorem box27686_19_gram1523_checked : box27686_19_gram1523.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1521_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1523_run (by decide +kernel)

def box27686_19_gram1521 : Tree 12 := .split 2 0x75a1a471 3 7 (70695996724500) box27686_19_gram1522 box27686_19_gram1523
private theorem box27686_19_gram1521_checked : box27686_19_gram1521.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1520_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1521_run box27686_19_gram1521_left_eq box27686_19_gram1521_right_eq box27686_19_gram1522_checked box27686_19_gram1523_checked

private def box27686_19_gram1524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1520_right.bind (run row27686Orientation.signs 26 0x6175762121a76175762161a5a62161a5a62161a5a273a653765363525273637253714031213043a732a787a387a175a1a471a371))).map Grid.toRows)
private def box27686_19_gram1524_run0 : Option (Grid 12) := box27686_19_gram1524_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1524_run0_eq : (box27686_19_gram1520_right.bind (run row27686Orientation.signs 26 0x6175762121a76175762161a5a62161a5a62161a5a273a653765363525273637253714031213043a732a787a387a175a1a471a371)) = box27686_19_gram1524_run0 := by decide +kernel

private theorem box27686_19_gram1524_run : box27686_19_gram1520_right.bind (run row27686Orientation.signs 26 0x6175762121a76175762161a5a62161a5a62161a5a273a653765363525273637253714031213043a732a787a387a175a1a471a371) = box27686_19_gram1524_run0 :=
  box27686_19_gram1524_run0_eq

private def box27686_19_gram1524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1524_run0 0 0 3 7 (70695996724500) false).map Grid.toRows)
private def box27686_19_gram1524_left : Option (Grid 12) := box27686_19_gram1524_leftRows.map Grid.ofRows
private theorem box27686_19_gram1524_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1524_run0 0 0 3 7 (70695996724500) false = box27686_19_gram1524_left := by decide +kernel

private def box27686_19_gram1524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1524_run0 0 0 3 7 (70695996724500) true).map Grid.toRows)
private def box27686_19_gram1524_right : Option (Grid 12) := box27686_19_gram1524_rightRows.map Grid.ofRows
private theorem box27686_19_gram1524_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1524_run0 0 0 3 7 (70695996724500) true = box27686_19_gram1524_right := by decide +kernel

private def box27686_19_gram1525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1524_left.bind (run row27686Orientation.signs 32 0x96b898b696718621762198409740213086b921a761a5a273827380739143904382a196714031a621762132a098409740213084a743a732a721a787a3a273807391439043a072a371437170313270))).map Grid.toRows)
private def box27686_19_gram1525_run0 : Option (Grid 12) := box27686_19_gram1525_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1525_run0_eq : (box27686_19_gram1524_left.bind (run row27686Orientation.signs 32 0x96b898b696718621762198409740213086b921a761a5a273827380739143904382a196714031a621762132a098409740213084a743a732a721a787a3a273807391439043a072a371437170313270)) = box27686_19_gram1525_run0 := by decide +kernel

private def box27686_19_gram1525_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1525_run0.bind (run row27686Orientation.signs 7 0x96b898b696718621762198409740))).map Grid.toRows)
private def box27686_19_gram1525_run32 : Option (Grid 12) := box27686_19_gram1525_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1525_run32_eq : (box27686_19_gram1525_run0.bind (run row27686Orientation.signs 7 0x96b898b696718621762198409740)) = box27686_19_gram1525_run32 := by decide +kernel

private theorem box27686_19_gram1525_run : box27686_19_gram1524_left.bind (run row27686Orientation.signs 39 0x96b898b696718621762198409740213086b921a761a5a273827380739143904382a196714031a621762132a098409740213084a743a732a721a787a3a273807391439043a072a371437170313270) = box27686_19_gram1525_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x96b898b696718621762198409740213086b921a761a5a273827380739143904382a196714031a621762132a098409740213084a743a732a721a787a3a273807391439043a072a371437170313270 box27686_19_gram1525_run0_eq (box27686_19_gram1525_run32_eq)

def box27686_19_gram1525 : Tree 12 := .close 39 0x96b898b696718621762198409740213086b921a761a5a273827380739143904382a196714031a621762132a098409740213084a743a732a721a787a3a273807391439043a072a371437170313270
private theorem box27686_19_gram1525_checked : box27686_19_gram1525.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1524_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1525_run (by decide +kernel)

private def box27686_19_gram1526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1524_right.bind (run row27686Orientation.signs 31 0x96b898b696718621762198409740213086b921a761a5a273827391439043a671967140317621327098409740213084a743a732a780739143a37143717031))).map Grid.toRows)
private def box27686_19_gram1526_run0 : Option (Grid 12) := box27686_19_gram1526_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1526_run0_eq : (box27686_19_gram1524_right.bind (run row27686Orientation.signs 31 0x96b898b696718621762198409740213086b921a761a5a273827391439043a671967140317621327098409740213084a743a732a780739143a37143717031)) = box27686_19_gram1526_run0 := by decide +kernel

private theorem box27686_19_gram1526_run : box27686_19_gram1524_right.bind (run row27686Orientation.signs 31 0x96b898b696718621762198409740213086b921a761a5a273827391439043a671967140317621327098409740213084a743a732a780739143a37143717031) = box27686_19_gram1526_run0 :=
  box27686_19_gram1526_run0_eq

def box27686_19_gram1526 : Tree 12 := .close 31 0x96b898b696718621762198409740213086b921a761a5a273827391439043a671967140317621327098409740213084a743a732a780739143a37143717031
private theorem box27686_19_gram1526_checked : box27686_19_gram1526.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1524_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1526_run (by decide +kernel)

def box27686_19_gram1524 : Tree 12 := .split 26 0x6175762121a76175762161a5a62161a5a62161a5a273a653765363525273637253714031213043a732a787a387a175a1a471a371 3 7 (70695996724500) box27686_19_gram1525 box27686_19_gram1526
private theorem box27686_19_gram1524_checked : box27686_19_gram1524.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1520_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1524_run box27686_19_gram1524_left_eq box27686_19_gram1524_right_eq box27686_19_gram1525_checked box27686_19_gram1526_checked

def box27686_19_gram1520 : Tree 12 := .split 6 0x76a2a2733270a07397317031 1 10 (150100704149380) box27686_19_gram1521 box27686_19_gram1524
private theorem box27686_19_gram1520_checked : box27686_19_gram1520.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1519_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1520_run box27686_19_gram1520_left_eq box27686_19_gram1520_right_eq box27686_19_gram1521_checked box27686_19_gram1524_checked

private def box27686_19_gram1527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1519_right.bind (run row27686Orientation.signs 9 0x637276536372537140313270a07275a17031))).map Grid.toRows)
private def box27686_19_gram1527_run0 : Option (Grid 12) := box27686_19_gram1527_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1527_run0_eq : (box27686_19_gram1519_right.bind (run row27686Orientation.signs 9 0x637276536372537140313270a07275a17031)) = box27686_19_gram1527_run0 := by decide +kernel

private theorem box27686_19_gram1527_run : box27686_19_gram1519_right.bind (run row27686Orientation.signs 9 0x637276536372537140313270a07275a17031) = box27686_19_gram1527_run0 :=
  box27686_19_gram1527_run0_eq

private def box27686_19_gram1527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1527_run0 0 0 1 10 (150100704149380) false).map Grid.toRows)
private def box27686_19_gram1527_left : Option (Grid 12) := box27686_19_gram1527_leftRows.map Grid.ofRows
private theorem box27686_19_gram1527_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1527_run0 0 0 1 10 (150100704149380) false = box27686_19_gram1527_left := by decide +kernel

private def box27686_19_gram1527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1527_run0 0 0 1 10 (150100704149380) true).map Grid.toRows)
private def box27686_19_gram1527_right : Option (Grid 12) := box27686_19_gram1527_rightRows.map Grid.ofRows
private theorem box27686_19_gram1527_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1527_run0 0 0 1 10 (150100704149380) true = box27686_19_gram1527_right := by decide +kernel

private def box27686_19_gram1528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1527_left.bind (run row27686Orientation.signs 31 0x6175762121a76175a2732173762132a021a761a5a273a0515031a62132a061a5a27321735073a65376536352537132a0a2735273a07387a175a1a471a371))).map Grid.toRows)
private def box27686_19_gram1528_run0 : Option (Grid 12) := box27686_19_gram1528_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1528_run0_eq : (box27686_19_gram1527_left.bind (run row27686Orientation.signs 31 0x6175762121a76175a2732173762132a021a761a5a273a0515031a62132a061a5a27321735073a65376536352537132a0a2735273a07387a175a1a471a371)) = box27686_19_gram1528_run0 := by decide +kernel

private theorem box27686_19_gram1528_run : box27686_19_gram1527_left.bind (run row27686Orientation.signs 31 0x6175762121a76175a2732173762132a021a761a5a273a0515031a62132a061a5a27321735073a65376536352537132a0a2735273a07387a175a1a471a371) = box27686_19_gram1528_run0 :=
  box27686_19_gram1528_run0_eq

private def box27686_19_gram1528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1528_run0 0 0 3 7 (70695996724500) false).map Grid.toRows)
private def box27686_19_gram1528_left : Option (Grid 12) := box27686_19_gram1528_leftRows.map Grid.ofRows
private theorem box27686_19_gram1528_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1528_run0 0 0 3 7 (70695996724500) false = box27686_19_gram1528_left := by decide +kernel

private def box27686_19_gram1528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1528_run0 0 0 3 7 (70695996724500) true).map Grid.toRows)
private def box27686_19_gram1528_right : Option (Grid 12) := box27686_19_gram1528_rightRows.map Grid.ofRows
private theorem box27686_19_gram1528_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1528_run0 0 0 3 7 (70695996724500) true = box27686_19_gram1528_right := by decide +kernel

private def box27686_19_gram1529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1528_left.bind (run row27686Orientation.signs 32 0x409884a798b687a390a380a3a073a382a372873296718261862186b921a798b661a582732173967182619731a6218621762198a032a0a940a2738273217380739143904382a1403132a043a732a721a787a3a273a072a37143717031))).map Grid.toRows)
private def box27686_19_gram1529_run0 : Option (Grid 12) := box27686_19_gram1529_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1529_run0_eq : (box27686_19_gram1528_left.bind (run row27686Orientation.signs 32 0x409884a798b687a390a380a3a073a382a372873296718261862186b921a798b661a582732173967182619731a6218621762198a032a0a940a2738273217380739143904382a1403132a043a732a721a787a3a273a072a37143717031)) = box27686_19_gram1529_run0 := by decide +kernel

private def box27686_19_gram1529_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1529_run0.bind (run row27686Orientation.signs 14 0x409884a798b687a390a380a3a073a382a372873296718261862186b9))).map Grid.toRows)
private def box27686_19_gram1529_run32 : Option (Grid 12) := box27686_19_gram1529_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1529_run32_eq : (box27686_19_gram1529_run0.bind (run row27686Orientation.signs 14 0x409884a798b687a390a380a3a073a382a372873296718261862186b9)) = box27686_19_gram1529_run32 := by decide +kernel

private theorem box27686_19_gram1529_run : box27686_19_gram1528_left.bind (run row27686Orientation.signs 46 0x409884a798b687a390a380a3a073a382a372873296718261862186b921a798b661a582732173967182619731a6218621762198a032a0a940a2738273217380739143904382a1403132a043a732a721a787a3a273a072a37143717031) = box27686_19_gram1529_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x409884a798b687a390a380a3a073a382a372873296718261862186b921a798b661a582732173967182619731a6218621762198a032a0a940a2738273217380739143904382a1403132a043a732a721a787a3a273a072a37143717031 box27686_19_gram1529_run0_eq (box27686_19_gram1529_run32_eq)

def box27686_19_gram1529 : Tree 12 := .close 46 0x409884a798b687a390a380a3a073a382a372873296718261862186b921a798b661a582732173967182619731a6218621762198a032a0a940a2738273217380739143904382a1403132a043a732a721a787a3a273a072a37143717031
private theorem box27686_19_gram1529_checked : box27686_19_gram1529.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1528_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1529_run (by decide +kernel)

private def box27686_19_gram1530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1528_right.bind (run row27686Orientation.signs 32 0x409884a798b687a390a380a380a2a382a372873296718671826197314031762198a032a0a940213086b943a721a798b661a587a380a3a273827391439043a372a67196718671a051973150314031762198a032a0a940213043a732a721a787a380a3a273a07380739143a072a371537143717031))).map Grid.toRows)
private def box27686_19_gram1530_run0 : Option (Grid 12) := box27686_19_gram1530_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1530_run0_eq : (box27686_19_gram1528_right.bind (run row27686Orientation.signs 32 0x409884a798b687a390a380a380a2a382a372873296718671826197314031762198a032a0a940213086b943a721a798b661a587a380a3a273827391439043a372a67196718671a051973150314031762198a032a0a940213043a732a721a787a380a3a273a07380739143a072a371537143717031)) = box27686_19_gram1530_run0 := by decide +kernel

private def box27686_19_gram1530_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1530_run0.bind (run row27686Orientation.signs 26 0x409884a798b687a390a380a380a2a382a372873296718671826197314031762198a032a0a940213086b943a721a798b661a587a3))).map Grid.toRows)
private def box27686_19_gram1530_run32 : Option (Grid 12) := box27686_19_gram1530_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1530_run32_eq : (box27686_19_gram1530_run0.bind (run row27686Orientation.signs 26 0x409884a798b687a390a380a380a2a382a372873296718671826197314031762198a032a0a940213086b943a721a798b661a587a3)) = box27686_19_gram1530_run32 := by decide +kernel

private theorem box27686_19_gram1530_run : box27686_19_gram1528_right.bind (run row27686Orientation.signs 58 0x409884a798b687a390a380a380a2a382a372873296718671826197314031762198a032a0a940213086b943a721a798b661a587a380a3a273827391439043a372a67196718671a051973150314031762198a032a0a940213043a732a721a787a380a3a273a07380739143a072a371537143717031) = box27686_19_gram1530_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x409884a798b687a390a380a380a2a382a372873296718671826197314031762198a032a0a940213086b943a721a798b661a587a380a3a273827391439043a372a67196718671a051973150314031762198a032a0a940213043a732a721a787a380a3a273a07380739143a072a371537143717031 box27686_19_gram1530_run0_eq (box27686_19_gram1530_run32_eq)

def box27686_19_gram1530 : Tree 12 := .close 58 0x409884a798b687a390a380a380a2a382a372873296718671826197314031762198a032a0a940213086b943a721a798b661a587a380a3a273827391439043a372a67196718671a051973150314031762198a032a0a940213043a732a721a787a380a3a273a07380739143a072a371537143717031
private theorem box27686_19_gram1530_checked : box27686_19_gram1530.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1528_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1530_run (by decide +kernel)

def box27686_19_gram1528 : Tree 12 := .split 31 0x6175762121a76175a2732173762132a021a761a5a273a0515031a62132a061a5a27321735073a65376536352537132a0a2735273a07387a175a1a471a371 3 7 (70695996724500) box27686_19_gram1529 box27686_19_gram1530
private theorem box27686_19_gram1528_checked : box27686_19_gram1528.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1527_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1528_run box27686_19_gram1528_left_eq box27686_19_gram1528_right_eq box27686_19_gram1529_checked box27686_19_gram1530_checked

private def box27686_19_gram1531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1527_right.bind (run row27686Orientation.signs 16 0x312032a721a7a273a372a3212130321021a7a27332a0213032a7a273a073a371))).map Grid.toRows)
private def box27686_19_gram1531_run0 : Option (Grid 12) := box27686_19_gram1531_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1531_run0_eq : (box27686_19_gram1527_right.bind (run row27686Orientation.signs 16 0x312032a721a7a273a372a3212130321021a7a27332a0213032a7a273a073a371)) = box27686_19_gram1531_run0 := by decide +kernel

private theorem box27686_19_gram1531_run : box27686_19_gram1527_right.bind (run row27686Orientation.signs 16 0x312032a721a7a273a372a3212130321021a7a27332a0213032a7a273a073a371) = box27686_19_gram1531_run0 :=
  box27686_19_gram1531_run0_eq

def box27686_19_gram1531 : Tree 12 := .close 16 0x312032a721a7a273a372a3212130321021a7a27332a0213032a7a273a073a371
private theorem box27686_19_gram1531_checked : box27686_19_gram1531.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1527_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1531_run (by decide +kernel)

def box27686_19_gram1527 : Tree 12 := .split 9 0x637276536372537140313270a07275a17031 1 10 (150100704149380) box27686_19_gram1528 box27686_19_gram1531
private theorem box27686_19_gram1527_checked : box27686_19_gram1527.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1519_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1527_run box27686_19_gram1527_left_eq box27686_19_gram1527_right_eq box27686_19_gram1528_checked box27686_19_gram1531_checked

def box27686_19_gram1519 : Tree 12 := .split 2 0x43a7a371 1 7 (-58290243255845) box27686_19_gram1520 box27686_19_gram1527
private theorem box27686_19_gram1519_checked : box27686_19_gram1519.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1518_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1519_run box27686_19_gram1519_left_eq box27686_19_gram1519_right_eq box27686_19_gram1520_checked box27686_19_gram1527_checked

private def box27686_19_gram1532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1518_right.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_19_gram1532_run0 : Option (Grid 12) := box27686_19_gram1532_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1532_run0_eq : (box27686_19_gram1518_right.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_19_gram1532_run0 := by decide +kernel

private theorem box27686_19_gram1532_run : box27686_19_gram1518_right.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_19_gram1532_run0 :=
  box27686_19_gram1532_run0_eq

private def box27686_19_gram1532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1532_run0 0 0 1 7 (-58290243255845) false).map Grid.toRows)
private def box27686_19_gram1532_left : Option (Grid 12) := box27686_19_gram1532_leftRows.map Grid.ofRows
private theorem box27686_19_gram1532_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1532_run0 0 0 1 7 (-58290243255845) false = box27686_19_gram1532_left := by decide +kernel

private def box27686_19_gram1532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1532_run0 0 0 1 7 (-58290243255845) true).map Grid.toRows)
private def box27686_19_gram1532_right : Option (Grid 12) := box27686_19_gram1532_rightRows.map Grid.ofRows
private theorem box27686_19_gram1532_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1532_run0 0 0 1 7 (-58290243255845) true = box27686_19_gram1532_right := by decide +kernel

private def box27686_19_gram1533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1532_left.bind (run row27686Orientation.signs 10 0x50315371327032a7507375a1a371437197317031))).map Grid.toRows)
private def box27686_19_gram1533_run0 : Option (Grid 12) := box27686_19_gram1533_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1533_run0_eq : (box27686_19_gram1532_left.bind (run row27686Orientation.signs 10 0x50315371327032a7507375a1a371437197317031)) = box27686_19_gram1533_run0 := by decide +kernel

private theorem box27686_19_gram1533_run : box27686_19_gram1532_left.bind (run row27686Orientation.signs 10 0x50315371327032a7507375a1a371437197317031) = box27686_19_gram1533_run0 :=
  box27686_19_gram1533_run0_eq

private def box27686_19_gram1533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1533_run0 0 0 1 10 (150100704149380) false).map Grid.toRows)
private def box27686_19_gram1533_left : Option (Grid 12) := box27686_19_gram1533_leftRows.map Grid.ofRows
private theorem box27686_19_gram1533_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1533_run0 0 0 1 10 (150100704149380) false = box27686_19_gram1533_left := by decide +kernel

private def box27686_19_gram1533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1533_run0 0 0 1 10 (150100704149380) true).map Grid.toRows)
private def box27686_19_gram1533_right : Option (Grid 12) := box27686_19_gram1533_rightRows.map Grid.ofRows
private theorem box27686_19_gram1533_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1533_run0 0 0 1 10 (150100704149380) true = box27686_19_gram1533_right := by decide +kernel

private def box27686_19_gram1534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1533_left.bind (run row27686Orientation.signs 4 0x705175a182a1a471))).map Grid.toRows)
private def box27686_19_gram1534_run0 : Option (Grid 12) := box27686_19_gram1534_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1534_run0_eq : (box27686_19_gram1533_left.bind (run row27686Orientation.signs 4 0x705175a182a1a471)) = box27686_19_gram1534_run0 := by decide +kernel

private theorem box27686_19_gram1534_run : box27686_19_gram1533_left.bind (run row27686Orientation.signs 4 0x705175a182a1a471) = box27686_19_gram1534_run0 :=
  box27686_19_gram1534_run0_eq

private def box27686_19_gram1534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1534_run0 0 0 3 7 (82590452853486) false).map Grid.toRows)
private def box27686_19_gram1534_left : Option (Grid 12) := box27686_19_gram1534_leftRows.map Grid.ofRows
private theorem box27686_19_gram1534_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1534_run0 0 0 3 7 (82590452853486) false = box27686_19_gram1534_left := by decide +kernel

private def box27686_19_gram1534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1534_run0 0 0 3 7 (82590452853486) true).map Grid.toRows)
private def box27686_19_gram1534_right : Option (Grid 12) := box27686_19_gram1534_rightRows.map Grid.ofRows
private theorem box27686_19_gram1534_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1534_run0 0 0 3 7 (82590452853486) true = box27686_19_gram1534_right := by decide +kernel

private def box27686_19_gram1535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1534_left.bind (run row27686Orientation.signs 32 0x98b6967186217621984086b99675617581939571762198a084a0a9409740213061a5849382738073a6537653914390436352a051503140313270984084a743a732a787a3527380736372a371537170313270))).map Grid.toRows)
private def box27686_19_gram1535_run0 : Option (Grid 12) := box27686_19_gram1535_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1535_run0_eq : (box27686_19_gram1534_left.bind (run row27686Orientation.signs 32 0x98b6967186217621984086b99675617581939571762198a084a0a9409740213061a5849382738073a6537653914390436352a051503140313270984084a743a732a787a3527380736372a371537170313270)) = box27686_19_gram1535_run0 := by decide +kernel

private def box27686_19_gram1535_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1535_run0.bind (run row27686Orientation.signs 9 0x98b6967186217621984086b9967561758193))).map Grid.toRows)
private def box27686_19_gram1535_run32 : Option (Grid 12) := box27686_19_gram1535_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1535_run32_eq : (box27686_19_gram1535_run0.bind (run row27686Orientation.signs 9 0x98b6967186217621984086b9967561758193)) = box27686_19_gram1535_run32 := by decide +kernel

private theorem box27686_19_gram1535_run : box27686_19_gram1534_left.bind (run row27686Orientation.signs 41 0x98b6967186217621984086b99675617581939571762198a084a0a9409740213061a5849382738073a6537653914390436352a051503140313270984084a743a732a787a3527380736372a371537170313270) = box27686_19_gram1535_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x98b6967186217621984086b99675617581939571762198a084a0a9409740213061a5849382738073a6537653914390436352a051503140313270984084a743a732a787a3527380736372a371537170313270 box27686_19_gram1535_run0_eq (box27686_19_gram1535_run32_eq)

def box27686_19_gram1535 : Tree 12 := .close 41 0x98b6967186217621984086b99675617581939571762198a084a0a9409740213061a5849382738073a6537653914390436352a051503140313270984084a743a732a787a3527380736372a371537170313270
private theorem box27686_19_gram1535_checked : box27686_19_gram1535.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1534_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1535_run (by decide +kernel)

private def box27686_19_gram1536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1534_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b99675617581939571762198a0a9409740213061a582738073a6537653914390436352a0514031327043a732a787a352736372a371537170313270))).map Grid.toRows)
private def box27686_19_gram1536_run0 : Option (Grid 12) := box27686_19_gram1536_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1536_run0_eq : (box27686_19_gram1534_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b99675617581939571762198a0a9409740213061a582738073a6537653914390436352a0514031327043a732a787a352736372a371537170313270)) = box27686_19_gram1536_run0 := by decide +kernel

private def box27686_19_gram1536_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1536_run0.bind (run row27686Orientation.signs 2 0x98b69671))).map Grid.toRows)
private def box27686_19_gram1536_run32 : Option (Grid 12) := box27686_19_gram1536_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1536_run32_eq : (box27686_19_gram1536_run0.bind (run row27686Orientation.signs 2 0x98b69671)) = box27686_19_gram1536_run32 := by decide +kernel

private theorem box27686_19_gram1536_run : box27686_19_gram1534_right.bind (run row27686Orientation.signs 34 0x98b696718621762186b99675617581939571762198a0a9409740213061a582738073a6537653914390436352a0514031327043a732a787a352736372a371537170313270) = box27686_19_gram1536_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x98b696718621762186b99675617581939571762198a0a9409740213061a582738073a6537653914390436352a0514031327043a732a787a352736372a371537170313270 box27686_19_gram1536_run0_eq (box27686_19_gram1536_run32_eq)

def box27686_19_gram1536 : Tree 12 := .close 34 0x98b696718621762186b99675617581939571762198a0a9409740213061a582738073a6537653914390436352a0514031327043a732a787a352736372a371537170313270
private theorem box27686_19_gram1536_checked : box27686_19_gram1536.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1534_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1536_run (by decide +kernel)

def box27686_19_gram1534 : Tree 12 := .split 4 0x705175a182a1a471 3 7 (82590452853486) box27686_19_gram1535 box27686_19_gram1536
private theorem box27686_19_gram1534_checked : box27686_19_gram1534.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1533_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1534_run box27686_19_gram1534_left_eq box27686_19_gram1534_right_eq box27686_19_gram1535_checked box27686_19_gram1536_checked

private def box27686_19_gram1537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1533_right.bind (run row27686Orientation.signs 32 0x716464937653643163b996b8b39898b6967186217621984086b998b661a56375807370a2a6719671862176219740213086b921a761a5a273827370a2a67196716471a6217621327098409740213032a76175a273807370a2a351a051503176213270632061a5a273914376a2537170514031a621213084a743a732a761a5a675a27387a175a1a471a371))).map Grid.toRows)
private def box27686_19_gram1537_run0 : Option (Grid 12) := box27686_19_gram1537_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1537_run0_eq : (box27686_19_gram1533_right.bind (run row27686Orientation.signs 32 0x716464937653643163b996b8b39898b6967186217621984086b998b661a56375807370a2a6719671862176219740213086b921a761a5a273827370a2a67196716471a6217621327098409740213032a76175a273807370a2a351a051503176213270632061a5a273914376a2537170514031a621213084a743a732a761a5a675a27387a175a1a471a371)) = box27686_19_gram1537_run0 := by decide +kernel

private def box27686_19_gram1537_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1537_run0.bind (run row27686Orientation.signs 32 0x716464937653643163b996b8b39898b6967186217621984086b998b661a56375807370a2a6719671862176219740213086b921a761a5a273827370a2a67196716471a621762132709840))).map Grid.toRows)
private def box27686_19_gram1537_run32 : Option (Grid 12) := box27686_19_gram1537_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1537_run32_eq : (box27686_19_gram1537_run0.bind (run row27686Orientation.signs 32 0x716464937653643163b996b8b39898b6967186217621984086b998b661a56375807370a2a6719671862176219740213086b921a761a5a273827370a2a67196716471a621762132709840)) = box27686_19_gram1537_run32 := by decide +kernel

private def box27686_19_gram1537_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1537_run32.bind (run row27686Orientation.signs 5 0x716464937653643163b9))).map Grid.toRows)
private def box27686_19_gram1537_run64 : Option (Grid 12) := box27686_19_gram1537_run64Rows.map Grid.ofRows
private theorem box27686_19_gram1537_run64_eq : (box27686_19_gram1537_run32.bind (run row27686Orientation.signs 5 0x716464937653643163b9)) = box27686_19_gram1537_run64 := by decide +kernel

private theorem box27686_19_gram1537_run : box27686_19_gram1533_right.bind (run row27686Orientation.signs 69 0x716464937653643163b996b8b39898b6967186217621984086b998b661a56375807370a2a6719671862176219740213086b921a761a5a273827370a2a67196716471a6217621327098409740213032a76175a273807370a2a351a051503176213270632061a5a273914376a2537170514031a621213084a743a732a761a5a675a27387a175a1a471a371) = box27686_19_gram1537_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x716464937653643163b996b8b39898b6967186217621984086b998b661a56375807370a2a6719671862176219740213086b921a761a5a273827370a2a67196716471a6217621327098409740213032a76175a273807370a2a351a051503176213270632061a5a273914376a2537170514031a621213084a743a732a761a5a675a27387a175a1a471a371 box27686_19_gram1537_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x716464937653643163b996b8b39898b6967186217621984086b998b661a56375807370a2a6719671862176219740213086b921a761a5a273827370a2a67196716471a621762132709840 box27686_19_gram1537_run32_eq (box27686_19_gram1537_run64_eq))

def box27686_19_gram1537 : Tree 12 := .close 69 0x716464937653643163b996b8b39898b6967186217621984086b998b661a56375807370a2a6719671862176219740213086b921a761a5a273827370a2a67196716471a6217621327098409740213032a76175a273807370a2a351a051503176213270632061a5a273914376a2537170514031a621213084a743a732a761a5a675a27387a175a1a471a371
private theorem box27686_19_gram1537_checked : box27686_19_gram1537.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1533_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1537_run (by decide +kernel)

def box27686_19_gram1533 : Tree 12 := .split 10 0x50315371327032a7507375a1a371437197317031 1 10 (150100704149380) box27686_19_gram1534 box27686_19_gram1537
private theorem box27686_19_gram1533_checked : box27686_19_gram1533.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1532_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1533_run box27686_19_gram1533_left_eq box27686_19_gram1533_right_eq box27686_19_gram1534_checked box27686_19_gram1537_checked

private def box27686_19_gram1538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1532_right.bind (run row27686Orientation.signs 9 0x4031327032a75073a07275a1a37143717031))).map Grid.toRows)
private def box27686_19_gram1538_run0 : Option (Grid 12) := box27686_19_gram1538_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1538_run0_eq : (box27686_19_gram1532_right.bind (run row27686Orientation.signs 9 0x4031327032a75073a07275a1a37143717031)) = box27686_19_gram1538_run0 := by decide +kernel

private theorem box27686_19_gram1538_run : box27686_19_gram1532_right.bind (run row27686Orientation.signs 9 0x4031327032a75073a07275a1a37143717031) = box27686_19_gram1538_run0 :=
  box27686_19_gram1538_run0_eq

private def box27686_19_gram1538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1538_run0 0 0 1 10 (150100704149380) false).map Grid.toRows)
private def box27686_19_gram1538_left : Option (Grid 12) := box27686_19_gram1538_leftRows.map Grid.ofRows
private theorem box27686_19_gram1538_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1538_run0 0 0 1 10 (150100704149380) false = box27686_19_gram1538_left := by decide +kernel

private def box27686_19_gram1538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1538_run0 0 0 1 10 (150100704149380) true).map Grid.toRows)
private def box27686_19_gram1538_right : Option (Grid 12) := box27686_19_gram1538_rightRows.map Grid.ofRows
private theorem box27686_19_gram1538_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1538_run0 0 0 1 10 (150100704149380) true = box27686_19_gram1538_right := by decide +kernel

private def box27686_19_gram1539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1538_left.bind (run row27686Orientation.signs 32 0x61a5a67161a5a671762132a0213061a5a273a671762132a061a5a273a62132a061a5a621213021a761a5a27332a07653a0515031a2735371637287a175a1a471a371))).map Grid.toRows)
private def box27686_19_gram1539_run0 : Option (Grid 12) := box27686_19_gram1539_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1539_run0_eq : (box27686_19_gram1538_left.bind (run row27686Orientation.signs 32 0x61a5a67161a5a671762132a0213061a5a273a671762132a061a5a273a62132a061a5a621213021a761a5a27332a07653a0515031a2735371637287a175a1a471a371)) = box27686_19_gram1539_run0 := by decide +kernel

private def box27686_19_gram1539_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1539_run0.bind (run row27686Orientation.signs 1 0x61a5))).map Grid.toRows)
private def box27686_19_gram1539_run32 : Option (Grid 12) := box27686_19_gram1539_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1539_run32_eq : (box27686_19_gram1539_run0.bind (run row27686Orientation.signs 1 0x61a5)) = box27686_19_gram1539_run32 := by decide +kernel

private theorem box27686_19_gram1539_run : box27686_19_gram1538_left.bind (run row27686Orientation.signs 33 0x61a5a67161a5a671762132a0213061a5a273a671762132a061a5a273a62132a061a5a621213021a761a5a27332a07653a0515031a2735371637287a175a1a471a371) = box27686_19_gram1539_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x61a5a67161a5a671762132a0213061a5a273a671762132a061a5a273a62132a061a5a621213021a761a5a27332a07653a0515031a2735371637287a175a1a471a371 box27686_19_gram1539_run0_eq (box27686_19_gram1539_run32_eq)

private def box27686_19_gram1539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1539_run32 0 0 3 7 (82590452853486) false).map Grid.toRows)
private def box27686_19_gram1539_left : Option (Grid 12) := box27686_19_gram1539_leftRows.map Grid.ofRows
private theorem box27686_19_gram1539_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1539_run32 0 0 3 7 (82590452853486) false = box27686_19_gram1539_left := by decide +kernel

private def box27686_19_gram1539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1539_run32 0 0 3 7 (82590452853486) true).map Grid.toRows)
private def box27686_19_gram1539_right : Option (Grid 12) := box27686_19_gram1539_rightRows.map Grid.ofRows
private theorem box27686_19_gram1539_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1539_run32 0 0 3 7 (82590452853486) true = box27686_19_gram1539_right := by decide +kernel

private def box27686_19_gram1540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1539_left.bind (run row27686Orientation.signs 21 0x63b996b8b39898b68673967163719731762198a0a9409740213032a787a380a39143a072a37143717031))).map Grid.toRows)
private def box27686_19_gram1540_run0 : Option (Grid 12) := box27686_19_gram1540_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1540_run0_eq : (box27686_19_gram1539_left.bind (run row27686Orientation.signs 21 0x63b996b8b39898b68673967163719731762198a0a9409740213032a787a380a39143a072a37143717031)) = box27686_19_gram1540_run0 := by decide +kernel

private theorem box27686_19_gram1540_run : box27686_19_gram1539_left.bind (run row27686Orientation.signs 21 0x63b996b8b39898b68673967163719731762198a0a9409740213032a787a380a39143a072a37143717031) = box27686_19_gram1540_run0 :=
  box27686_19_gram1540_run0_eq

def box27686_19_gram1540 : Tree 12 := .close 21 0x63b996b8b39898b68673967163719731762198a0a9409740213032a787a380a39143a072a37143717031
private theorem box27686_19_gram1540_checked : box27686_19_gram1540.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1539_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1540_run (by decide +kernel)

private def box27686_19_gram1541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1539_right.bind (run row27686Orientation.signs 27 0x96b898b686739671637197317621632198a0a9409740213032a721a761a587a380a3a273a07380739143a372a072a671a37143717031))).map Grid.toRows)
private def box27686_19_gram1541_run0 : Option (Grid 12) := box27686_19_gram1541_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1541_run0_eq : (box27686_19_gram1539_right.bind (run row27686Orientation.signs 27 0x96b898b686739671637197317621632198a0a9409740213032a721a761a587a380a3a273a07380739143a372a072a671a37143717031)) = box27686_19_gram1541_run0 := by decide +kernel

private theorem box27686_19_gram1541_run : box27686_19_gram1539_right.bind (run row27686Orientation.signs 27 0x96b898b686739671637197317621632198a0a9409740213032a721a761a587a380a3a273a07380739143a372a072a671a37143717031) = box27686_19_gram1541_run0 :=
  box27686_19_gram1541_run0_eq

def box27686_19_gram1541 : Tree 12 := .close 27 0x96b898b686739671637197317621632198a0a9409740213032a721a761a587a380a3a273a07380739143a372a072a671a37143717031
private theorem box27686_19_gram1541_checked : box27686_19_gram1541.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1539_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1541_run (by decide +kernel)

def box27686_19_gram1539 : Tree 12 := .split 33 0x61a5a67161a5a671762132a0213061a5a273a671762132a061a5a273a62132a061a5a621213021a761a5a27332a07653a0515031a2735371637287a175a1a471a371 3 7 (82590452853486) box27686_19_gram1540 box27686_19_gram1541
private theorem box27686_19_gram1539_checked : box27686_19_gram1539.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1538_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1539_run box27686_19_gram1539_left_eq box27686_19_gram1539_right_eq box27686_19_gram1540_checked box27686_19_gram1541_checked

private def box27686_19_gram1542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1538_right.bind (run row27686Orientation.signs 10 0x21a7a273a3722130321032a721a7a273a3712130))).map Grid.toRows)
private def box27686_19_gram1542_run0 : Option (Grid 12) := box27686_19_gram1542_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1542_run0_eq : (box27686_19_gram1538_right.bind (run row27686Orientation.signs 10 0x21a7a273a3722130321032a721a7a273a3712130)) = box27686_19_gram1542_run0 := by decide +kernel

private theorem box27686_19_gram1542_run : box27686_19_gram1538_right.bind (run row27686Orientation.signs 10 0x21a7a273a3722130321032a721a7a273a3712130) = box27686_19_gram1542_run0 :=
  box27686_19_gram1542_run0_eq

def box27686_19_gram1542 : Tree 12 := .close 10 0x21a7a273a3722130321032a721a7a273a3712130
private theorem box27686_19_gram1542_checked : box27686_19_gram1542.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1538_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1542_run (by decide +kernel)

def box27686_19_gram1538 : Tree 12 := .split 9 0x4031327032a75073a07275a1a37143717031 1 10 (150100704149380) box27686_19_gram1539 box27686_19_gram1542
private theorem box27686_19_gram1538_checked : box27686_19_gram1538.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1532_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1538_run box27686_19_gram1538_left_eq box27686_19_gram1538_right_eq box27686_19_gram1539_checked box27686_19_gram1542_checked

def box27686_19_gram1532 : Tree 12 := .split 2 0x43a7a371 1 7 (-58290243255845) box27686_19_gram1533 box27686_19_gram1538
private theorem box27686_19_gram1532_checked : box27686_19_gram1532.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1518_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1532_run box27686_19_gram1532_left_eq box27686_19_gram1532_right_eq box27686_19_gram1533_checked box27686_19_gram1538_checked

def box27686_19_gram1518 : Tree 12 := .split 1 0xa471 3 7 (76643224788993) box27686_19_gram1519 box27686_19_gram1532
theorem box27686_19_gram1518_checked : box27686_19_gram1518.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1490_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1518_run box27686_19_gram1518_left_eq box27686_19_gram1518_right_eq box27686_19_gram1519_checked box27686_19_gram1532_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
