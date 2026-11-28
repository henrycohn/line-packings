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
private def box27686_28_gram1241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1229_right.bind (run row27686Orientation.signs 5 0x213032102130321075a1))).map Grid.toRows)
private def box27686_28_gram1241_run0 : Option (Grid 12) := box27686_28_gram1241_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1241_run0_eq : (box27686_28_gram1229_right.bind (run row27686Orientation.signs 5 0x213032102130321075a1)) = box27686_28_gram1241_run0 := by decide +kernel

private theorem box27686_28_gram1241_run : box27686_28_gram1229_right.bind (run row27686Orientation.signs 5 0x213032102130321075a1) = box27686_28_gram1241_run0 :=
  box27686_28_gram1241_run0_eq

private def box27686_28_gram1241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1241_run0 0 0 3 7 (32717475763326) false).map Grid.toRows)
private def box27686_28_gram1241_left : Option (Grid 12) := box27686_28_gram1241_leftRows.map Grid.ofRows
private theorem box27686_28_gram1241_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1241_run0 0 0 3 7 (32717475763326) false = box27686_28_gram1241_left := by decide +kernel

private def box27686_28_gram1241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1241_run0 0 0 3 7 (32717475763326) true).map Grid.toRows)
private def box27686_28_gram1241_right : Option (Grid 12) := box27686_28_gram1241_rightRows.map Grid.ofRows
private theorem box27686_28_gram1241_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1241_run0 0 0 3 7 (32717475763326) true = box27686_28_gram1241_right := by decide +kernel

private def box27686_28_gram1242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1241_left.bind (run row27686Orientation.signs 21 0x213032102173213032108573217321303210217387a12130321021732130321021736372213032102173))).map Grid.toRows)
private def box27686_28_gram1242_run0 : Option (Grid 12) := box27686_28_gram1242_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1242_run0_eq : (box27686_28_gram1241_left.bind (run row27686Orientation.signs 21 0x213032102173213032108573217321303210217387a12130321021732130321021736372213032102173)) = box27686_28_gram1242_run0 := by decide +kernel

private theorem box27686_28_gram1242_run : box27686_28_gram1241_left.bind (run row27686Orientation.signs 21 0x213032102173213032108573217321303210217387a12130321021732130321021736372213032102173) = box27686_28_gram1242_run0 :=
  box27686_28_gram1242_run0_eq

private def box27686_28_gram1242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1242_run0 0 0 1 10 (85142843986937) false).map Grid.toRows)
private def box27686_28_gram1242_left : Option (Grid 12) := box27686_28_gram1242_leftRows.map Grid.ofRows
private theorem box27686_28_gram1242_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1242_run0 0 0 1 10 (85142843986937) false = box27686_28_gram1242_left := by decide +kernel

private def box27686_28_gram1242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1242_run0 0 0 1 10 (85142843986937) true).map Grid.toRows)
private def box27686_28_gram1242_right : Option (Grid 12) := box27686_28_gram1242_rightRows.map Grid.ofRows
private theorem box27686_28_gram1242_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1242_run0 0 0 1 10 (85142843986937) true = box27686_28_gram1242_right := by decide +kernel

private def box27686_28_gram1243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1242_left.bind (run row27686Orientation.signs 21 0x84a761a5a68585a186218273817387a1817387a18173615287a152738173765387a15371817375a1a471))).map Grid.toRows)
private def box27686_28_gram1243_run0 : Option (Grid 12) := box27686_28_gram1243_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1243_run0_eq : (box27686_28_gram1242_left.bind (run row27686Orientation.signs 21 0x84a761a5a68585a186218273817387a1817387a18173615287a152738173765387a15371817375a1a471)) = box27686_28_gram1243_run0 := by decide +kernel

private theorem box27686_28_gram1243_run : box27686_28_gram1242_left.bind (run row27686Orientation.signs 21 0x84a761a5a68585a186218273817387a1817387a18173615287a152738173765387a15371817375a1a471) = box27686_28_gram1243_run0 :=
  box27686_28_gram1243_run0_eq

private def box27686_28_gram1243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1243_run0 0 0 1 7 (-39887057426491) false).map Grid.toRows)
private def box27686_28_gram1243_left : Option (Grid 12) := box27686_28_gram1243_leftRows.map Grid.ofRows
private theorem box27686_28_gram1243_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1243_run0 0 0 1 7 (-39887057426491) false = box27686_28_gram1243_left := by decide +kernel

private def box27686_28_gram1243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1243_run0 0 0 1 7 (-39887057426491) true).map Grid.toRows)
private def box27686_28_gram1243_right : Option (Grid 12) := box27686_28_gram1243_rightRows.map Grid.ofRows
private theorem box27686_28_gram1243_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1243_run0 0 0 1 7 (-39887057426491) true = box27686_28_gram1243_right := by decide +kernel

private def box27686_28_gram1244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1243_left.bind (run row27686Orientation.signs 32 0x826186b961a996b896a5a685a97495749174a98397839753a653984395436352615287a185a1847154715371437195418621984043a76387827352738173807387a175a184a154a1a471a3717031))).map Grid.toRows)
private def box27686_28_gram1244_run0 : Option (Grid 12) := box27686_28_gram1244_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1244_run0_eq : (box27686_28_gram1243_left.bind (run row27686Orientation.signs 32 0x826186b961a996b896a5a685a97495749174a98397839753a653984395436352615287a185a1847154715371437195418621984043a76387827352738173807387a175a184a154a1a471a3717031)) = box27686_28_gram1244_run0 := by decide +kernel

private def box27686_28_gram1244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1244_run0.bind (run row27686Orientation.signs 7 0x826186b961a996b896a5a685a974))).map Grid.toRows)
private def box27686_28_gram1244_run32 : Option (Grid 12) := box27686_28_gram1244_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1244_run32_eq : (box27686_28_gram1244_run0.bind (run row27686Orientation.signs 7 0x826186b961a996b896a5a685a974)) = box27686_28_gram1244_run32 := by decide +kernel

private theorem box27686_28_gram1244_run : box27686_28_gram1243_left.bind (run row27686Orientation.signs 39 0x826186b961a996b896a5a685a97495749174a98397839753a653984395436352615287a185a1847154715371437195418621984043a76387827352738173807387a175a184a154a1a471a3717031) = box27686_28_gram1244_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x826186b961a996b896a5a685a97495749174a98397839753a653984395436352615287a185a1847154715371437195418621984043a76387827352738173807387a175a184a154a1a471a3717031 box27686_28_gram1244_run0_eq (box27686_28_gram1244_run32_eq)

def box27686_28_gram1244 : Tree 12 := .close 39 0x826186b961a996b896a5a685a97495749174a98397839753a653984395436352615287a185a1847154715371437195418621984043a76387827352738173807387a175a184a154a1a471a3717031
private theorem box27686_28_gram1244_checked : box27686_28_gram1244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1243_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1244_run (by decide +kernel)

private def box27686_28_gram1245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1243_right.bind (run row27686Orientation.signs 32 0x2185826586735273817385626352763287a185a18671213032106387528661758673857382735273817321736352763287a185a1537121303210638752738173217387a175a1637153717621))).map Grid.toRows)
private def box27686_28_gram1245_run0 : Option (Grid 12) := box27686_28_gram1245_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1245_run0_eq : (box27686_28_gram1243_right.bind (run row27686Orientation.signs 32 0x2185826586735273817385626352763287a185a18671213032106387528661758673857382735273817321736352763287a185a1537121303210638752738173217387a175a1637153717621)) = box27686_28_gram1245_run0 := by decide +kernel

private def box27686_28_gram1245_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1245_run0.bind (run row27686Orientation.signs 6 0x218582658673527381738562))).map Grid.toRows)
private def box27686_28_gram1245_run32 : Option (Grid 12) := box27686_28_gram1245_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1245_run32_eq : (box27686_28_gram1245_run0.bind (run row27686Orientation.signs 6 0x218582658673527381738562)) = box27686_28_gram1245_run32 := by decide +kernel

private theorem box27686_28_gram1245_run : box27686_28_gram1243_right.bind (run row27686Orientation.signs 38 0x2185826586735273817385626352763287a185a18671213032106387528661758673857382735273817321736352763287a185a1537121303210638752738173217387a175a1637153717621) = box27686_28_gram1245_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x2185826586735273817385626352763287a185a18671213032106387528661758673857382735273817321736352763287a185a1537121303210638752738173217387a175a1637153717621 box27686_28_gram1245_run0_eq (box27686_28_gram1245_run32_eq)

def box27686_28_gram1245 : Tree 12 := .close 38 0x2185826586735273817385626352763287a185a18671213032106387528661758673857382735273817321736352763287a185a1537121303210638752738173217387a175a1637153717621
private theorem box27686_28_gram1245_checked : box27686_28_gram1245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1243_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1245_run (by decide +kernel)

def box27686_28_gram1243 : Tree 12 := .split 21 0x84a761a5a68585a186218273817387a1817387a18173615287a152738173765387a15371817375a1a471 1 7 (-39887057426491) box27686_28_gram1244 box27686_28_gram1245
private theorem box27686_28_gram1243_checked : box27686_28_gram1243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1242_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1243_run box27686_28_gram1243_left_eq box27686_28_gram1243_right_eq box27686_28_gram1244_checked box27686_28_gram1245_checked

private def box27686_28_gram1246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1242_right.bind (run row27686Orientation.signs 12 0x84a7615287a152738173765387a15371817387a175a1a471))).map Grid.toRows)
private def box27686_28_gram1246_run0 : Option (Grid 12) := box27686_28_gram1246_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1246_run0_eq : (box27686_28_gram1242_right.bind (run row27686Orientation.signs 12 0x84a7615287a152738173765387a15371817387a175a1a471)) = box27686_28_gram1246_run0 := by decide +kernel

private theorem box27686_28_gram1246_run : box27686_28_gram1242_right.bind (run row27686Orientation.signs 12 0x84a7615287a152738173765387a15371817387a175a1a471) = box27686_28_gram1246_run0 :=
  box27686_28_gram1246_run0_eq

private def box27686_28_gram1246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1246_run0 0 0 1 7 (-39887057426491) false).map Grid.toRows)
private def box27686_28_gram1246_left : Option (Grid 12) := box27686_28_gram1246_leftRows.map Grid.ofRows
private theorem box27686_28_gram1246_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1246_run0 0 0 1 7 (-39887057426491) false = box27686_28_gram1246_left := by decide +kernel

private def box27686_28_gram1246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1246_run0 0 0 1 7 (-39887057426491) true).map Grid.toRows)
private def box27686_28_gram1246_right : Option (Grid 12) := box27686_28_gram1246_rightRows.map Grid.ofRows
private theorem box27686_28_gram1246_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1246_run0 0 0 1 7 (-39887057426491) true = box27686_28_gram1246_right := by decide +kernel

private def box27686_28_gram1247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1246_left.bind (run row27686Orientation.signs 32 0x98b69671973186217621984096b861a5a6859174849397838273615287a185a18471437140318621984043a7827352738173807387a175a184a1a4718471a3715371437140717031))).map Grid.toRows)
private def box27686_28_gram1247_run0 : Option (Grid 12) := box27686_28_gram1247_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1247_run0_eq : (box27686_28_gram1246_left.bind (run row27686Orientation.signs 32 0x98b69671973186217621984096b861a5a6859174849397838273615287a185a18471437140318621984043a7827352738173807387a175a184a1a4718471a3715371437140717031)) = box27686_28_gram1247_run0 := by decide +kernel

private def box27686_28_gram1247_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1247_run0.bind (run row27686Orientation.signs 4 0x98b6967197318621))).map Grid.toRows)
private def box27686_28_gram1247_run32 : Option (Grid 12) := box27686_28_gram1247_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1247_run32_eq : (box27686_28_gram1247_run0.bind (run row27686Orientation.signs 4 0x98b6967197318621)) = box27686_28_gram1247_run32 := by decide +kernel

private theorem box27686_28_gram1247_run : box27686_28_gram1246_left.bind (run row27686Orientation.signs 36 0x98b69671973186217621984096b861a5a6859174849397838273615287a185a18471437140318621984043a7827352738173807387a175a184a1a4718471a3715371437140717031) = box27686_28_gram1247_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x98b69671973186217621984096b861a5a6859174849397838273615287a185a18471437140318621984043a7827352738173807387a175a184a1a4718471a3715371437140717031 box27686_28_gram1247_run0_eq (box27686_28_gram1247_run32_eq)

def box27686_28_gram1247 : Tree 12 := .close 36 0x98b69671973186217621984096b861a5a6859174849397838273615287a185a18471437140318621984043a7827352738173807387a175a184a1a4718471a3715371437140717031
private theorem box27686_28_gram1247_checked : box27686_28_gram1247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1246_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1247_run (by decide +kernel)

private def box27686_28_gram1248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1246_right.bind (run row27686Orientation.signs 32 0x5362321063b8b3a6ba865273a681a6218621632121303210638761a5a68561758573a27382738173217387a1537186217621632121303210617582738173217387a175a1a3717621))).map Grid.toRows)
private def box27686_28_gram1248_run0 : Option (Grid 12) := box27686_28_gram1248_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1248_run0_eq : (box27686_28_gram1246_right.bind (run row27686Orientation.signs 32 0x5362321063b8b3a6ba865273a681a6218621632121303210638761a5a68561758573a27382738173217387a1537186217621632121303210617582738173217387a175a1a3717621)) = box27686_28_gram1248_run0 := by decide +kernel

private def box27686_28_gram1248_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1248_run0.bind (run row27686Orientation.signs 4 0x5362321063b8b3a6))).map Grid.toRows)
private def box27686_28_gram1248_run32 : Option (Grid 12) := box27686_28_gram1248_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1248_run32_eq : (box27686_28_gram1248_run0.bind (run row27686Orientation.signs 4 0x5362321063b8b3a6)) = box27686_28_gram1248_run32 := by decide +kernel

private theorem box27686_28_gram1248_run : box27686_28_gram1246_right.bind (run row27686Orientation.signs 36 0x5362321063b8b3a6ba865273a681a6218621632121303210638761a5a68561758573a27382738173217387a1537186217621632121303210617582738173217387a175a1a3717621) = box27686_28_gram1248_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x5362321063b8b3a6ba865273a681a6218621632121303210638761a5a68561758573a27382738173217387a1537186217621632121303210617582738173217387a175a1a3717621 box27686_28_gram1248_run0_eq (box27686_28_gram1248_run32_eq)

def box27686_28_gram1248 : Tree 12 := .close 36 0x5362321063b8b3a6ba865273a681a6218621632121303210638761a5a68561758573a27382738173217387a1537186217621632121303210617582738173217387a175a1a3717621
private theorem box27686_28_gram1248_checked : box27686_28_gram1248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1246_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1248_run (by decide +kernel)

def box27686_28_gram1246 : Tree 12 := .split 12 0x84a7615287a152738173765387a15371817387a175a1a471 1 7 (-39887057426491) box27686_28_gram1247 box27686_28_gram1248
private theorem box27686_28_gram1246_checked : box27686_28_gram1246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1242_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1246_run box27686_28_gram1246_left_eq box27686_28_gram1246_right_eq box27686_28_gram1247_checked box27686_28_gram1248_checked

def box27686_28_gram1242 : Tree 12 := .split 21 0x213032102173213032108573217321303210217387a12130321021732130321021736372213032102173 1 10 (85142843986937) box27686_28_gram1243 box27686_28_gram1246
private theorem box27686_28_gram1242_checked : box27686_28_gram1242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1241_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1242_run box27686_28_gram1242_left_eq box27686_28_gram1242_right_eq box27686_28_gram1243_checked box27686_28_gram1246_checked

private def box27686_28_gram1249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1241_right.bind (run row27686Orientation.signs 19 0x2130321021732130321021303210217332102173637221303210217321303210217321303210))).map Grid.toRows)
private def box27686_28_gram1249_run0 : Option (Grid 12) := box27686_28_gram1249_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1249_run0_eq : (box27686_28_gram1241_right.bind (run row27686Orientation.signs 19 0x2130321021732130321021303210217332102173637221303210217321303210217321303210)) = box27686_28_gram1249_run0 := by decide +kernel

private theorem box27686_28_gram1249_run : box27686_28_gram1241_right.bind (run row27686Orientation.signs 19 0x2130321021732130321021303210217332102173637221303210217321303210217321303210) = box27686_28_gram1249_run0 :=
  box27686_28_gram1249_run0_eq

private def box27686_28_gram1249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1249_run0 0 0 1 10 (85142843986937) false).map Grid.toRows)
private def box27686_28_gram1249_left : Option (Grid 12) := box27686_28_gram1249_leftRows.map Grid.ofRows
private theorem box27686_28_gram1249_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1249_run0 0 0 1 10 (85142843986937) false = box27686_28_gram1249_left := by decide +kernel

private def box27686_28_gram1249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1249_run0 0 0 1 10 (85142843986937) true).map Grid.toRows)
private def box27686_28_gram1249_right : Option (Grid 12) := box27686_28_gram1249_rightRows.map Grid.ofRows
private theorem box27686_28_gram1249_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1249_run0 0 0 1 10 (85142843986937) true = box27686_28_gram1249_right := by decide +kernel

private def box27686_28_gram1250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1249_left.bind (run row27686Orientation.signs 12 0x84a7817387a15273817387a153718173765387a175a1a471))).map Grid.toRows)
private def box27686_28_gram1250_run0 : Option (Grid 12) := box27686_28_gram1250_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1250_run0_eq : (box27686_28_gram1249_left.bind (run row27686Orientation.signs 12 0x84a7817387a15273817387a153718173765387a175a1a471)) = box27686_28_gram1250_run0 := by decide +kernel

private theorem box27686_28_gram1250_run : box27686_28_gram1249_left.bind (run row27686Orientation.signs 12 0x84a7817387a15273817387a153718173765387a175a1a471) = box27686_28_gram1250_run0 :=
  box27686_28_gram1250_run0_eq

private def box27686_28_gram1250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1250_run0 0 0 1 7 (-39887057426491) false).map Grid.toRows)
private def box27686_28_gram1250_left : Option (Grid 12) := box27686_28_gram1250_leftRows.map Grid.ofRows
private theorem box27686_28_gram1250_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1250_run0 0 0 1 7 (-39887057426491) false = box27686_28_gram1250_left := by decide +kernel

private def box27686_28_gram1250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1250_run0 0 0 1 7 (-39887057426491) true).map Grid.toRows)
private def box27686_28_gram1250_right : Option (Grid 12) := box27686_28_gram1250_rightRows.map Grid.ofRows
private theorem box27686_28_gram1250_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1250_run0 0 0 1 7 (-39887057426491) true = box27686_28_gram1250_right := by decide +kernel

private def box27686_28_gram1251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1250_left.bind (run row27686Orientation.signs 32 0x528686a582658273527385628541862186b996b896a561a5a97495748493a9839783a65398438652635287a185a184715471537143718621984043a761a585738273527381738073a653635287a175a184a1a471a37153717031))).map Grid.toRows)
private def box27686_28_gram1251_run0 : Option (Grid 12) := box27686_28_gram1251_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1251_run0_eq : (box27686_28_gram1250_left.bind (run row27686Orientation.signs 32 0x528686a582658273527385628541862186b996b896a561a5a97495748493a9839783a65398438652635287a185a184715471537143718621984043a761a585738273527381738073a653635287a175a184a1a471a37153717031)) = box27686_28_gram1251_run0 := by decide +kernel

private def box27686_28_gram1251_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1251_run0.bind (run row27686Orientation.signs 13 0x528686a582658273527385628541862186b996b896a561a5a974))).map Grid.toRows)
private def box27686_28_gram1251_run32 : Option (Grid 12) := box27686_28_gram1251_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1251_run32_eq : (box27686_28_gram1251_run0.bind (run row27686Orientation.signs 13 0x528686a582658273527385628541862186b996b896a561a5a974)) = box27686_28_gram1251_run32 := by decide +kernel

private theorem box27686_28_gram1251_run : box27686_28_gram1250_left.bind (run row27686Orientation.signs 45 0x528686a582658273527385628541862186b996b896a561a5a97495748493a9839783a65398438652635287a185a184715471537143718621984043a761a585738273527381738073a653635287a175a184a1a471a37153717031) = box27686_28_gram1251_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x528686a582658273527385628541862186b996b896a561a5a97495748493a9839783a65398438652635287a185a184715471537143718621984043a761a585738273527381738073a653635287a175a184a1a471a37153717031 box27686_28_gram1251_run0_eq (box27686_28_gram1251_run32_eq)

def box27686_28_gram1251 : Tree 12 := .close 45 0x528686a582658273527385628541862186b996b896a561a5a97495748493a9839783a65398438652635287a185a184715471537143718621984043a761a585738273527381738073a653635287a175a184a1a471a37153717031
private theorem box27686_28_gram1251_checked : box27686_28_gram1251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1250_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1251_run (by decide +kernel)

private def box27686_28_gram1252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1250_right.bind (run row27686Orientation.signs 32 0x53b995b898b6b3a6ba86b586857696a5a675a9749574768386739573a963635276327532321096b863875286a685978382735273763287a185a1862198402130321063a8a6858273817321738073a65363526152703287a1857154715371403186212130321043a761a5a9748273527381732173a653635287a175a184a1a471a37153714371))).map Grid.toRows)
private def box27686_28_gram1252_run0 : Option (Grid 12) := box27686_28_gram1252_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1252_run0_eq : (box27686_28_gram1250_right.bind (run row27686Orientation.signs 32 0x53b995b898b6b3a6ba86b586857696a5a675a9749574768386739573a963635276327532321096b863875286a685978382735273763287a185a1862198402130321063a8a6858273817321738073a65363526152703287a1857154715371403186212130321043a761a5a9748273527381732173a653635287a175a184a1a471a37153714371)) = box27686_28_gram1252_run0 := by decide +kernel

private def box27686_28_gram1252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1252_run0.bind (run row27686Orientation.signs 32 0x53b995b898b6b3a6ba86b586857696a5a675a9749574768386739573a963635276327532321096b863875286a685978382735273763287a185a1862198402130321063a8a685))).map Grid.toRows)
private def box27686_28_gram1252_run32 : Option (Grid 12) := box27686_28_gram1252_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1252_run32_eq : (box27686_28_gram1252_run0.bind (run row27686Orientation.signs 32 0x53b995b898b6b3a6ba86b586857696a5a675a9749574768386739573a963635276327532321096b863875286a685978382735273763287a185a1862198402130321063a8a685)) = box27686_28_gram1252_run32 := by decide +kernel

private def box27686_28_gram1252_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1252_run32.bind (run row27686Orientation.signs 3 0x53b995b898b6))).map Grid.toRows)
private def box27686_28_gram1252_run64 : Option (Grid 12) := box27686_28_gram1252_run64Rows.map Grid.ofRows
private theorem box27686_28_gram1252_run64_eq : (box27686_28_gram1252_run32.bind (run row27686Orientation.signs 3 0x53b995b898b6)) = box27686_28_gram1252_run64 := by decide +kernel

private theorem box27686_28_gram1252_run : box27686_28_gram1250_right.bind (run row27686Orientation.signs 67 0x53b995b898b6b3a6ba86b586857696a5a675a9749574768386739573a963635276327532321096b863875286a685978382735273763287a185a1862198402130321063a8a6858273817321738073a65363526152703287a1857154715371403186212130321043a761a5a9748273527381732173a653635287a175a184a1a471a37153714371) = box27686_28_gram1252_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x53b995b898b6b3a6ba86b586857696a5a675a9749574768386739573a963635276327532321096b863875286a685978382735273763287a185a1862198402130321063a8a6858273817321738073a65363526152703287a1857154715371403186212130321043a761a5a9748273527381732173a653635287a175a184a1a471a37153714371 box27686_28_gram1252_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x53b995b898b6b3a6ba86b586857696a5a675a9749574768386739573a963635276327532321096b863875286a685978382735273763287a185a1862198402130321063a8a685 box27686_28_gram1252_run32_eq (box27686_28_gram1252_run64_eq))

def box27686_28_gram1252 : Tree 12 := .close 67 0x53b995b898b6b3a6ba86b586857696a5a675a9749574768386739573a963635276327532321096b863875286a685978382735273763287a185a1862198402130321063a8a6858273817321738073a65363526152703287a1857154715371403186212130321043a761a5a9748273527381732173a653635287a175a184a1a471a37153714371
private theorem box27686_28_gram1252_checked : box27686_28_gram1252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1250_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1252_run (by decide +kernel)

def box27686_28_gram1250 : Tree 12 := .split 12 0x84a7817387a15273817387a153718173765387a175a1a471 1 7 (-39887057426491) box27686_28_gram1251 box27686_28_gram1252
private theorem box27686_28_gram1250_checked : box27686_28_gram1250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1249_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1250_run box27686_28_gram1250_left_eq box27686_28_gram1250_right_eq box27686_28_gram1251_checked box27686_28_gram1252_checked

private def box27686_28_gram1253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1249_right.bind (run row27686Orientation.signs 15 0x84a7817387a181737653635287a15273817387a15371817387a175a1a471))).map Grid.toRows)
private def box27686_28_gram1253_run0 : Option (Grid 12) := box27686_28_gram1253_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1253_run0_eq : (box27686_28_gram1249_right.bind (run row27686Orientation.signs 15 0x84a7817387a181737653635287a15273817387a15371817387a175a1a471)) = box27686_28_gram1253_run0 := by decide +kernel

private theorem box27686_28_gram1253_run : box27686_28_gram1249_right.bind (run row27686Orientation.signs 15 0x84a7817387a181737653635287a15273817387a15371817387a175a1a471) = box27686_28_gram1253_run0 :=
  box27686_28_gram1253_run0_eq

private def box27686_28_gram1253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1253_run0 0 0 1 7 (-39887057426491) false).map Grid.toRows)
private def box27686_28_gram1253_left : Option (Grid 12) := box27686_28_gram1253_leftRows.map Grid.ofRows
private theorem box27686_28_gram1253_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1253_run0 0 0 1 7 (-39887057426491) false = box27686_28_gram1253_left := by decide +kernel

private def box27686_28_gram1253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1253_run0 0 0 1 7 (-39887057426491) true).map Grid.toRows)
private def box27686_28_gram1253_right : Option (Grid 12) := box27686_28_gram1253_rightRows.map Grid.ofRows
private theorem box27686_28_gram1253_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1253_run0 0 0 1 7 (-39887057426491) true = box27686_28_gram1253_right := by decide +kernel

private def box27686_28_gram1254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1253_left.bind (run row27686Orientation.signs 32 0x86b996b898b69671973186217621984096b861a591748493978382738173a6539843635287a184715371437140318621984043a761a58273527381738073a65387a175a184a1a471a371537143717031))).map Grid.toRows)
private def box27686_28_gram1254_run0 : Option (Grid 12) := box27686_28_gram1254_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1254_run0_eq : (box27686_28_gram1253_left.bind (run row27686Orientation.signs 32 0x86b996b898b69671973186217621984096b861a591748493978382738173a6539843635287a184715371437140318621984043a761a58273527381738073a65387a175a184a1a471a371537143717031)) = box27686_28_gram1254_run0 := by decide +kernel

private def box27686_28_gram1254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1254_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696719731862176219840))).map Grid.toRows)
private def box27686_28_gram1254_run32 : Option (Grid 12) := box27686_28_gram1254_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1254_run32_eq : (box27686_28_gram1254_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696719731862176219840)) = box27686_28_gram1254_run32 := by decide +kernel

private theorem box27686_28_gram1254_run : box27686_28_gram1253_left.bind (run row27686Orientation.signs 40 0x86b996b898b69671973186217621984096b861a591748493978382738173a6539843635287a184715371437140318621984043a761a58273527381738073a65387a175a184a1a471a371537143717031) = box27686_28_gram1254_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x86b996b898b69671973186217621984096b861a591748493978382738173a6539843635287a184715371437140318621984043a761a58273527381738073a65387a175a184a1a471a371537143717031 box27686_28_gram1254_run0_eq (box27686_28_gram1254_run32_eq)

def box27686_28_gram1254 : Tree 12 := .close 40 0x86b996b898b69671973186217621984096b861a591748493978382738173a6539843635287a184715371437140318621984043a761a58273527381738073a65387a175a184a1a471a371537143717031
private theorem box27686_28_gram1254_checked : box27686_28_gram1254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1253_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1254_run (by decide +kernel)

private def box27686_28_gram1255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1253_right.bind (run row27686Orientation.signs 32 0x87618731618781b6b1766175b193b7838673617375637653b36276326321321063b891b8b3a6ba86b18661a56175b193b283917381732173b162b3526352763287a1a681b281a621862198402130321063a8b58661a5b1659783b183a273827352738173217380736352703287a185a184a1a681a6218621984021303210b58661a5a6856175a273827352738173217387a185a184a1862176212130321061a5a6856175857381732173807387a185a15371403176212130321043a761a5827381732173a653635287a175a1a471a371537143717031))).map Grid.toRows)
private def box27686_28_gram1255_run0 : Option (Grid 12) := box27686_28_gram1255_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1255_run0_eq : (box27686_28_gram1253_right.bind (run row27686Orientation.signs 32 0x87618731618781b6b1766175b193b7838673617375637653b36276326321321063b891b8b3a6ba86b18661a56175b193b283917381732173b162b3526352763287a1a681b281a621862198402130321063a8b58661a5b1659783b183a273827352738173217380736352703287a185a184a1a681a6218621984021303210b58661a5a6856175a273827352738173217387a185a184a1862176212130321061a5a6856175857381732173807387a185a15371403176212130321043a761a5827381732173a653635287a175a1a471a371537143717031)) = box27686_28_gram1255_run0 := by decide +kernel

private def box27686_28_gram1255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1255_run0.bind (run row27686Orientation.signs 32 0x87618731618781b6b1766175b193b7838673617375637653b36276326321321063b891b8b3a6ba86b18661a56175b193b283917381732173b162b3526352763287a1a681b281a621862198402130321063a8b58661a5b1659783b183a273827352738173217380736352703287a185a184a1a681a6218621984021303210b58661a5a6856175a273827352738173217387a185a184a1))).map Grid.toRows)
private def box27686_28_gram1255_run32 : Option (Grid 12) := box27686_28_gram1255_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1255_run32_eq : (box27686_28_gram1255_run0.bind (run row27686Orientation.signs 32 0x87618731618781b6b1766175b193b7838673617375637653b36276326321321063b891b8b3a6ba86b18661a56175b193b283917381732173b162b3526352763287a1a681b281a621862198402130321063a8b58661a5b1659783b183a273827352738173217380736352703287a185a184a1a681a6218621984021303210b58661a5a6856175a273827352738173217387a185a184a1)) = box27686_28_gram1255_run32 := by decide +kernel

private def box27686_28_gram1255_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1255_run32.bind (run row27686Orientation.signs 32 0x87618731618781b6b1766175b193b7838673617375637653b36276326321321063b891b8b3a6ba86b18661a56175b193b283917381732173b162b3526352763287a1a681b281a621862198402130321063a8b58661a5))).map Grid.toRows)
private def box27686_28_gram1255_run64 : Option (Grid 12) := box27686_28_gram1255_run64Rows.map Grid.ofRows
private theorem box27686_28_gram1255_run64_eq : (box27686_28_gram1255_run32.bind (run row27686Orientation.signs 32 0x87618731618781b6b1766175b193b7838673617375637653b36276326321321063b891b8b3a6ba86b18661a56175b193b283917381732173b162b3526352763287a1a681b281a621862198402130321063a8b58661a5)) = box27686_28_gram1255_run64 := by decide +kernel

private def box27686_28_gram1255_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1255_run64.bind (run row27686Orientation.signs 11 0x87618731618781b6b1766175b193b783867361737563))).map Grid.toRows)
private def box27686_28_gram1255_run96 : Option (Grid 12) := box27686_28_gram1255_run96Rows.map Grid.ofRows
private theorem box27686_28_gram1255_run96_eq : (box27686_28_gram1255_run64.bind (run row27686Orientation.signs 11 0x87618731618781b6b1766175b193b783867361737563)) = box27686_28_gram1255_run96 := by decide +kernel

private theorem box27686_28_gram1255_run : box27686_28_gram1253_right.bind (run row27686Orientation.signs 107 0x87618731618781b6b1766175b193b7838673617375637653b36276326321321063b891b8b3a6ba86b18661a56175b193b283917381732173b162b3526352763287a1a681b281a621862198402130321063a8b58661a5b1659783b183a273827352738173217380736352703287a185a184a1a681a6218621984021303210b58661a5a6856175a273827352738173217387a185a184a1862176212130321061a5a6856175857381732173807387a185a15371403176212130321043a761a5827381732173a653635287a175a1a471a371537143717031) = box27686_28_gram1255_run96 :=
  run_from_eq row27686Orientation.signs 32 75 0x87618731618781b6b1766175b193b7838673617375637653b36276326321321063b891b8b3a6ba86b18661a56175b193b283917381732173b162b3526352763287a1a681b281a621862198402130321063a8b58661a5b1659783b183a273827352738173217380736352703287a185a184a1a681a6218621984021303210b58661a5a6856175a273827352738173217387a185a184a1862176212130321061a5a6856175857381732173807387a185a15371403176212130321043a761a5827381732173a653635287a175a1a471a371537143717031 box27686_28_gram1255_run0_eq (run_from_eq row27686Orientation.signs 32 43 0x87618731618781b6b1766175b193b7838673617375637653b36276326321321063b891b8b3a6ba86b18661a56175b193b283917381732173b162b3526352763287a1a681b281a621862198402130321063a8b58661a5b1659783b183a273827352738173217380736352703287a185a184a1a681a6218621984021303210b58661a5a6856175a273827352738173217387a185a184a1 box27686_28_gram1255_run32_eq (run_from_eq row27686Orientation.signs 32 11 0x87618731618781b6b1766175b193b7838673617375637653b36276326321321063b891b8b3a6ba86b18661a56175b193b283917381732173b162b3526352763287a1a681b281a621862198402130321063a8b58661a5 box27686_28_gram1255_run64_eq (box27686_28_gram1255_run96_eq)))

def box27686_28_gram1255 : Tree 12 := .close 107 0x87618731618781b6b1766175b193b7838673617375637653b36276326321321063b891b8b3a6ba86b18661a56175b193b283917381732173b162b3526352763287a1a681b281a621862198402130321063a8b58661a5b1659783b183a273827352738173217380736352703287a185a184a1a681a6218621984021303210b58661a5a6856175a273827352738173217387a185a184a1862176212130321061a5a6856175857381732173807387a185a15371403176212130321043a761a5827381732173a653635287a175a1a471a371537143717031
private theorem box27686_28_gram1255_checked : box27686_28_gram1255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1253_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1255_run (by decide +kernel)

def box27686_28_gram1253 : Tree 12 := .split 15 0x84a7817387a181737653635287a15273817387a15371817387a175a1a471 1 7 (-39887057426491) box27686_28_gram1254 box27686_28_gram1255
private theorem box27686_28_gram1253_checked : box27686_28_gram1253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1249_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1253_run box27686_28_gram1253_left_eq box27686_28_gram1253_right_eq box27686_28_gram1254_checked box27686_28_gram1255_checked

def box27686_28_gram1249 : Tree 12 := .split 19 0x2130321021732130321021303210217332102173637221303210217321303210217321303210 1 10 (85142843986937) box27686_28_gram1250 box27686_28_gram1253
private theorem box27686_28_gram1249_checked : box27686_28_gram1249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1241_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1249_run box27686_28_gram1249_left_eq box27686_28_gram1249_right_eq box27686_28_gram1250_checked box27686_28_gram1253_checked

def box27686_28_gram1241 : Tree 12 := .split 5 0x213032102130321075a1 3 7 (32717475763326) box27686_28_gram1242 box27686_28_gram1249
theorem box27686_28_gram1241_checked : box27686_28_gram1241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1229_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1241_run box27686_28_gram1241_left_eq box27686_28_gram1241_right_eq box27686_28_gram1242_checked box27686_28_gram1249_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
