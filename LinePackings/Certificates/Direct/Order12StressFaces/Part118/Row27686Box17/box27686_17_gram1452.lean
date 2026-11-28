module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram1452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1418_right.bind (run row27686Orientation.signs 1 0x4371))).map Grid.toRows)
private def box27686_17_gram1452_run0 : Option (Grid 12) := box27686_17_gram1452_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1452_run0_eq : (box27686_17_gram1418_right.bind (run row27686Orientation.signs 1 0x4371)) = box27686_17_gram1452_run0 := by decide +kernel

private theorem box27686_17_gram1452_run : box27686_17_gram1418_right.bind (run row27686Orientation.signs 1 0x4371) = box27686_17_gram1452_run0 :=
  box27686_17_gram1452_run0_eq

private def box27686_17_gram1452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1452_run0 0 0 1 10 (137985745758451) false).map Grid.toRows)
private def box27686_17_gram1452_left : Option (Grid 12) := box27686_17_gram1452_leftRows.map Grid.ofRows
private theorem box27686_17_gram1452_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1452_run0 0 0 1 10 (137985745758451) false = box27686_17_gram1452_left := by decide +kernel

private def box27686_17_gram1452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1452_run0 0 0 1 10 (137985745758451) true).map Grid.toRows)
private def box27686_17_gram1452_right : Option (Grid 12) := box27686_17_gram1452_rightRows.map Grid.ofRows
private theorem box27686_17_gram1452_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1452_run0 0 0 1 10 (137985745758451) true = box27686_17_gram1452_right := by decide +kernel

private def box27686_17_gram1453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1452_left.bind (run row27686Orientation.signs 2 0x54a1a471))).map Grid.toRows)
private def box27686_17_gram1453_run0 : Option (Grid 12) := box27686_17_gram1453_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1453_run0_eq : (box27686_17_gram1452_left.bind (run row27686Orientation.signs 2 0x54a1a471)) = box27686_17_gram1453_run0 := by decide +kernel

private theorem box27686_17_gram1453_run : box27686_17_gram1452_left.bind (run row27686Orientation.signs 2 0x54a1a471) = box27686_17_gram1453_run0 :=
  box27686_17_gram1453_run0_eq

private def box27686_17_gram1453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1453_run0 0 0 3 7 (99804057662636) false).map Grid.toRows)
private def box27686_17_gram1453_left : Option (Grid 12) := box27686_17_gram1453_leftRows.map Grid.ofRows
private theorem box27686_17_gram1453_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1453_run0 0 0 3 7 (99804057662636) false = box27686_17_gram1453_left := by decide +kernel

private def box27686_17_gram1453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1453_run0 0 0 3 7 (99804057662636) true).map Grid.toRows)
private def box27686_17_gram1453_right : Option (Grid 12) := box27686_17_gram1453_rightRows.map Grid.ofRows
private theorem box27686_17_gram1453_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1453_run0 0 0 3 7 (99804057662636) true = box27686_17_gram1453_right := by decide +kernel

private def box27686_17_gram1454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1453_left.bind (run row27686Orientation.signs 4 0x327043a7a3717031))).map Grid.toRows)
private def box27686_17_gram1454_run0 : Option (Grid 12) := box27686_17_gram1454_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1454_run0_eq : (box27686_17_gram1453_left.bind (run row27686Orientation.signs 4 0x327043a7a3717031)) = box27686_17_gram1454_run0 := by decide +kernel

private theorem box27686_17_gram1454_run : box27686_17_gram1453_left.bind (run row27686Orientation.signs 4 0x327043a7a3717031) = box27686_17_gram1454_run0 :=
  box27686_17_gram1454_run0_eq

private def box27686_17_gram1454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1454_run0 0 0 1 7 (-34295154944767) false).map Grid.toRows)
private def box27686_17_gram1454_left : Option (Grid 12) := box27686_17_gram1454_leftRows.map Grid.ofRows
private theorem box27686_17_gram1454_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1454_run0 0 0 1 7 (-34295154944767) false = box27686_17_gram1454_left := by decide +kernel

private def box27686_17_gram1454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1454_run0 0 0 1 7 (-34295154944767) true).map Grid.toRows)
private def box27686_17_gram1454_right : Option (Grid 12) := box27686_17_gram1454_rightRows.map Grid.ofRows
private theorem box27686_17_gram1454_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1454_run0 0 0 1 7 (-34295154944767) true = box27686_17_gram1454_right := by decide +kernel

private def box27686_17_gram1455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1454_left.bind (run row27686Orientation.signs 6 0x403132709143a07243717031))).map Grid.toRows)
private def box27686_17_gram1455_run0 : Option (Grid 12) := box27686_17_gram1455_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1455_run0_eq : (box27686_17_gram1454_left.bind (run row27686Orientation.signs 6 0x403132709143a07243717031)) = box27686_17_gram1455_run0 := by decide +kernel

private theorem box27686_17_gram1455_run : box27686_17_gram1454_left.bind (run row27686Orientation.signs 6 0x403132709143a07243717031) = box27686_17_gram1455_run0 :=
  box27686_17_gram1455_run0_eq

private def box27686_17_gram1455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1455_run0 0 0 1 10 (126464569001375) false).map Grid.toRows)
private def box27686_17_gram1455_left : Option (Grid 12) := box27686_17_gram1455_leftRows.map Grid.ofRows
private theorem box27686_17_gram1455_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1455_run0 0 0 1 10 (126464569001375) false = box27686_17_gram1455_left := by decide +kernel

private def box27686_17_gram1455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1455_run0 0 0 1 10 (126464569001375) true).map Grid.toRows)
private def box27686_17_gram1455_right : Option (Grid 12) := box27686_17_gram1455_rightRows.map Grid.ofRows
private theorem box27686_17_gram1455_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1455_run0 0 0 1 10 (126464569001375) true = box27686_17_gram1455_right := by decide +kernel

private def box27686_17_gram1456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1455_left.bind (run row27686Orientation.signs 5 0x87a375a154a1a471a371))).map Grid.toRows)
private def box27686_17_gram1456_run0 : Option (Grid 12) := box27686_17_gram1456_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1456_run0_eq : (box27686_17_gram1455_left.bind (run row27686Orientation.signs 5 0x87a375a154a1a471a371)) = box27686_17_gram1456_run0 := by decide +kernel

private theorem box27686_17_gram1456_run : box27686_17_gram1455_left.bind (run row27686Orientation.signs 5 0x87a375a154a1a471a371) = box27686_17_gram1456_run0 :=
  box27686_17_gram1456_run0_eq

private def box27686_17_gram1456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1456_run0 0 0 3 7 (93842460516065) false).map Grid.toRows)
private def box27686_17_gram1456_left : Option (Grid 12) := box27686_17_gram1456_leftRows.map Grid.ofRows
private theorem box27686_17_gram1456_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1456_run0 0 0 3 7 (93842460516065) false = box27686_17_gram1456_left := by decide +kernel

private def box27686_17_gram1456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1456_run0 0 0 3 7 (93842460516065) true).map Grid.toRows)
private def box27686_17_gram1456_right : Option (Grid 12) := box27686_17_gram1456_rightRows.map Grid.ofRows
private theorem box27686_17_gram1456_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1456_run0 0 0 3 7 (93842460516065) true = box27686_17_gram1456_right := by decide +kernel

private def box27686_17_gram1457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1456_left.bind (run row27686Orientation.signs 32 0x862186b996b898b6967586756175957186217621984061a59753a653765363529541854184a02130632021a78493819397838573a2738273527380739143403198a03270a94043a732a787a3a0738073a0726072a371537143717031))).map Grid.toRows)
private def box27686_17_gram1457_run0 : Option (Grid 12) := box27686_17_gram1457_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1457_run0_eq : (box27686_17_gram1456_left.bind (run row27686Orientation.signs 32 0x862186b996b898b6967586756175957186217621984061a59753a653765363529541854184a02130632021a78493819397838573a2738273527380739143403198a03270a94043a732a787a3a0738073a0726072a371537143717031)) = box27686_17_gram1457_run0 := by decide +kernel

private def box27686_17_gram1457_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1457_run0.bind (run row27686Orientation.signs 14 0x862186b996b898b6967586756175957186217621984061a59753a653))).map Grid.toRows)
private def box27686_17_gram1457_run32 : Option (Grid 12) := box27686_17_gram1457_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1457_run32_eq : (box27686_17_gram1457_run0.bind (run row27686Orientation.signs 14 0x862186b996b898b6967586756175957186217621984061a59753a653)) = box27686_17_gram1457_run32 := by decide +kernel

private theorem box27686_17_gram1457_run : box27686_17_gram1456_left.bind (run row27686Orientation.signs 46 0x862186b996b898b6967586756175957186217621984061a59753a653765363529541854184a02130632021a78493819397838573a2738273527380739143403198a03270a94043a732a787a3a0738073a0726072a371537143717031) = box27686_17_gram1457_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x862186b996b898b6967586756175957186217621984061a59753a653765363529541854184a02130632021a78493819397838573a2738273527380739143403198a03270a94043a732a787a3a0738073a0726072a371537143717031 box27686_17_gram1457_run0_eq (box27686_17_gram1457_run32_eq)

def box27686_17_gram1457 : Tree 12 := .close 46 0x862186b996b898b6967586756175957186217621984061a59753a653765363529541854184a02130632021a78493819397838573a2738273527380739143403198a03270a94043a732a787a3a0738073a0726072a371537143717031
private theorem box27686_17_gram1457_checked : box27686_17_gram1457.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1456_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1457_run (by decide +kernel)

private def box27686_17_gram1458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1456_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758675978395718621762182a0984061a5975376539541a62184a021306320612021a78573a273807391433270213043a732a787a38493a0736072a371537170313270))).map Grid.toRows)
private def box27686_17_gram1458_run0 : Option (Grid 12) := box27686_17_gram1458_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1458_run0_eq : (box27686_17_gram1456_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758675978395718621762182a0984061a5975376539541a62184a021306320612021a78573a273807391433270213043a732a787a38493a0736072a371537170313270)) = box27686_17_gram1458_run0 := by decide +kernel

private def box27686_17_gram1458_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1458_run0.bind (run row27686Orientation.signs 5 0x86b996b898b696758675))).map Grid.toRows)
private def box27686_17_gram1458_run32 : Option (Grid 12) := box27686_17_gram1458_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1458_run32_eq : (box27686_17_gram1458_run0.bind (run row27686Orientation.signs 5 0x86b996b898b696758675)) = box27686_17_gram1458_run32 := by decide +kernel

private theorem box27686_17_gram1458_run : box27686_17_gram1456_right.bind (run row27686Orientation.signs 37 0x86b996b898b696758675978395718621762182a0984061a5975376539541a62184a021306320612021a78573a273807391433270213043a732a787a38493a0736072a371537170313270) = box27686_17_gram1458_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x86b996b898b696758675978395718621762182a0984061a5975376539541a62184a021306320612021a78573a273807391433270213043a732a787a38493a0736072a371537170313270 box27686_17_gram1458_run0_eq (box27686_17_gram1458_run32_eq)

def box27686_17_gram1458 : Tree 12 := .close 37 0x86b996b898b696758675978395718621762182a0984061a5975376539541a62184a021306320612021a78573a273807391433270213043a732a787a38493a0736072a371537170313270
private theorem box27686_17_gram1458_checked : box27686_17_gram1458.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1456_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1458_run (by decide +kernel)

def box27686_17_gram1456 : Tree 12 := .split 5 0x87a375a154a1a471a371 3 7 (93842460516065) box27686_17_gram1457 box27686_17_gram1458
private theorem box27686_17_gram1456_checked : box27686_17_gram1456.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1455_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1456_run box27686_17_gram1456_left_eq box27686_17_gram1456_right_eq box27686_17_gram1457_checked box27686_17_gram1458_checked

private def box27686_17_gram1459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1455_right.bind (run row27686Orientation.signs 32 0x63b8b39898b696758675637598a387a385a3a98397838573a37286217621a32198a0a94097402130321021a761a59571a271a05195415031a62121306320321021a780735073615254715371a27182715271213082a732a721a787a3a27375a1a471a371))).map Grid.toRows)
private def box27686_17_gram1459_run0 : Option (Grid 12) := box27686_17_gram1459_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1459_run0_eq : (box27686_17_gram1455_right.bind (run row27686Orientation.signs 32 0x63b8b39898b696758675637598a387a385a3a98397838573a37286217621a32198a0a94097402130321021a761a59571a271a05195415031a62121306320321021a780735073615254715371a27182715271213082a732a721a787a3a27375a1a471a371)) = box27686_17_gram1459_run0 := by decide +kernel

private def box27686_17_gram1459_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1459_run0.bind (run row27686Orientation.signs 18 0x63b8b39898b696758675637598a387a385a3a98397838573a37286217621a32198a0a940))).map Grid.toRows)
private def box27686_17_gram1459_run32 : Option (Grid 12) := box27686_17_gram1459_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1459_run32_eq : (box27686_17_gram1459_run0.bind (run row27686Orientation.signs 18 0x63b8b39898b696758675637598a387a385a3a98397838573a37286217621a32198a0a940)) = box27686_17_gram1459_run32 := by decide +kernel

private theorem box27686_17_gram1459_run : box27686_17_gram1455_right.bind (run row27686Orientation.signs 50 0x63b8b39898b696758675637598a387a385a3a98397838573a37286217621a32198a0a94097402130321021a761a59571a271a05195415031a62121306320321021a780735073615254715371a27182715271213082a732a721a787a3a27375a1a471a371) = box27686_17_gram1459_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x63b8b39898b696758675637598a387a385a3a98397838573a37286217621a32198a0a94097402130321021a761a59571a271a05195415031a62121306320321021a780735073615254715371a27182715271213082a732a721a787a3a27375a1a471a371 box27686_17_gram1459_run0_eq (box27686_17_gram1459_run32_eq)

def box27686_17_gram1459 : Tree 12 := .close 50 0x63b8b39898b696758675637598a387a385a3a98397838573a37286217621a32198a0a94097402130321021a761a59571a271a05195415031a62121306320321021a780735073615254715371a27182715271213082a732a721a787a3a27375a1a471a371
private theorem box27686_17_gram1459_checked : box27686_17_gram1459.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1455_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1459_run (by decide +kernel)

def box27686_17_gram1455 : Tree 12 := .split 6 0x403132709143a07243717031 1 10 (126464569001375) box27686_17_gram1456 box27686_17_gram1459
private theorem box27686_17_gram1455_checked : box27686_17_gram1455.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1454_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1455_run box27686_17_gram1455_left_eq box27686_17_gram1455_right_eq box27686_17_gram1456_checked box27686_17_gram1459_checked

private def box27686_17_gram1460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1454_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762198a0a9402130321021a7617587a3a2738173a0738073a37287a176212130321021a761a587a3a2737653a3726352a621213063206120321021a7a2735273a37260722130321021a7a2737653a37221306320321021a7a273a37260722130321021a7a27397537653a372954132a0974021306320321021a7a273537140313270213043a732a7a974a0739143a072607275a15471a371437197317031))).map Grid.toRows)
private def box27686_17_gram1460_run0 : Option (Grid 12) := box27686_17_gram1460_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1460_run0_eq : (box27686_17_gram1454_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762198a0a9402130321021a7617587a3a2738173a0738073a37287a176212130321021a761a587a3a2737653a3726352a621213063206120321021a7a2735273a37260722130321021a7a2737653a37221306320321021a7a273a37260722130321021a7a27397537653a372954132a0974021306320321021a7a273537140313270213043a732a7a974a0739143a072607275a15471a371437197317031)) = box27686_17_gram1460_run0 := by decide +kernel

private def box27686_17_gram1460_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1460_run0.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762198a0a9402130321021a7617587a3a2738173a0738073a37287a176212130321021a761a587a3a2737653a3726352a621213063206120321021a7a2735273a37260722130321021a7a2737653a37221306320321021a7a273a3726072))).map Grid.toRows)
private def box27686_17_gram1460_run32 : Option (Grid 12) := box27686_17_gram1460_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1460_run32_eq : (box27686_17_gram1460_run0.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762198a0a9402130321021a7617587a3a2738173a0738073a37287a176212130321021a761a587a3a2737653a3726352a621213063206120321021a7a2735273a37260722130321021a7a2737653a37221306320321021a7a273a3726072)) = box27686_17_gram1460_run32 := by decide +kernel

private def box27686_17_gram1460_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1460_run32.bind (run row27686Orientation.signs 20 0x86b996b898b696758671762198a0a9402130321021a7617587a3a2738173a0738073a37287a17621))).map Grid.toRows)
private def box27686_17_gram1460_run64 : Option (Grid 12) := box27686_17_gram1460_run64Rows.map Grid.ofRows
private theorem box27686_17_gram1460_run64_eq : (box27686_17_gram1460_run32.bind (run row27686Orientation.signs 20 0x86b996b898b696758671762198a0a9402130321021a7617587a3a2738173a0738073a37287a17621)) = box27686_17_gram1460_run64 := by decide +kernel

private theorem box27686_17_gram1460_run : box27686_17_gram1454_right.bind (run row27686Orientation.signs 84 0x86b996b898b696758671762198a0a9402130321021a7617587a3a2738173a0738073a37287a176212130321021a761a587a3a2737653a3726352a621213063206120321021a7a2735273a37260722130321021a7a2737653a37221306320321021a7a273a37260722130321021a7a27397537653a372954132a0974021306320321021a7a273537140313270213043a732a7a974a0739143a072607275a15471a371437197317031) = box27686_17_gram1460_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0x86b996b898b696758671762198a0a9402130321021a7617587a3a2738173a0738073a37287a176212130321021a761a587a3a2737653a3726352a621213063206120321021a7a2735273a37260722130321021a7a2737653a37221306320321021a7a273a37260722130321021a7a27397537653a372954132a0974021306320321021a7a273537140313270213043a732a7a974a0739143a072607275a15471a371437197317031 box27686_17_gram1460_run0_eq (run_from_eq row27686Orientation.signs 32 20 0x86b996b898b696758671762198a0a9402130321021a7617587a3a2738173a0738073a37287a176212130321021a761a587a3a2737653a3726352a621213063206120321021a7a2735273a37260722130321021a7a2737653a37221306320321021a7a273a3726072 box27686_17_gram1460_run32_eq (box27686_17_gram1460_run64_eq))

def box27686_17_gram1460 : Tree 12 := .close 84 0x86b996b898b696758671762198a0a9402130321021a7617587a3a2738173a0738073a37287a176212130321021a761a587a3a2737653a3726352a621213063206120321021a7a2735273a37260722130321021a7a2737653a37221306320321021a7a273a37260722130321021a7a27397537653a372954132a0974021306320321021a7a273537140313270213043a732a7a974a0739143a072607275a15471a371437197317031
private theorem box27686_17_gram1460_checked : box27686_17_gram1460.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1454_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1460_run (by decide +kernel)

def box27686_17_gram1454 : Tree 12 := .split 4 0x327043a7a3717031 1 7 (-34295154944767) box27686_17_gram1455 box27686_17_gram1460
private theorem box27686_17_gram1454_checked : box27686_17_gram1454.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1453_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1454_run box27686_17_gram1454_left_eq box27686_17_gram1454_right_eq box27686_17_gram1455_checked box27686_17_gram1460_checked

private def box27686_17_gram1461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1453_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031))).map Grid.toRows)
private def box27686_17_gram1461_run0 : Option (Grid 12) := box27686_17_gram1461_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1461_run0_eq : (box27686_17_gram1453_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031)) = box27686_17_gram1461_run0 := by decide +kernel

private theorem box27686_17_gram1461_run : box27686_17_gram1453_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031) = box27686_17_gram1461_run0 :=
  box27686_17_gram1461_run0_eq

private def box27686_17_gram1461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1461_run0 0 0 1 7 (-34295154944767) false).map Grid.toRows)
private def box27686_17_gram1461_left : Option (Grid 12) := box27686_17_gram1461_leftRows.map Grid.ofRows
private theorem box27686_17_gram1461_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1461_run0 0 0 1 7 (-34295154944767) false = box27686_17_gram1461_left := by decide +kernel

private def box27686_17_gram1461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1461_run0 0 0 1 7 (-34295154944767) true).map Grid.toRows)
private def box27686_17_gram1461_right : Option (Grid 12) := box27686_17_gram1461_rightRows.map Grid.ofRows
private theorem box27686_17_gram1461_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1461_run0 0 0 1 7 (-34295154944767) true = box27686_17_gram1461_right := by decide +kernel

private def box27686_17_gram1462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1461_left.bind (run row27686Orientation.signs 14 0x21a7a27121a7a27121304371327084a743a732a787a3a072a3717031))).map Grid.toRows)
private def box27686_17_gram1462_run0 : Option (Grid 12) := box27686_17_gram1462_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1462_run0_eq : (box27686_17_gram1461_left.bind (run row27686Orientation.signs 14 0x21a7a27121a7a27121304371327084a743a732a787a3a072a3717031)) = box27686_17_gram1462_run0 := by decide +kernel

private theorem box27686_17_gram1462_run : box27686_17_gram1461_left.bind (run row27686Orientation.signs 14 0x21a7a27121a7a27121304371327084a743a732a787a3a072a3717031) = box27686_17_gram1462_run0 :=
  box27686_17_gram1462_run0_eq

private def box27686_17_gram1462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1462_run0 0 0 1 10 (126464569001375) false).map Grid.toRows)
private def box27686_17_gram1462_left : Option (Grid 12) := box27686_17_gram1462_leftRows.map Grid.ofRows
private theorem box27686_17_gram1462_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1462_run0 0 0 1 10 (126464569001375) false = box27686_17_gram1462_left := by decide +kernel

private def box27686_17_gram1462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1462_run0 0 0 1 10 (126464569001375) true).map Grid.toRows)
private def box27686_17_gram1462_right : Option (Grid 12) := box27686_17_gram1462_rightRows.map Grid.ofRows
private theorem box27686_17_gram1462_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1462_run0 0 0 1 10 (126464569001375) true = box27686_17_gram1462_right := by decide +kernel

private def box27686_17_gram1463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1462_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967586719571762198402130321021a761a59753a2719541a62184a097402130321021a780739143615252a154715371a271527140312130321021a787a3a07375a1a471a371a271))).map Grid.toRows)
private def box27686_17_gram1463_run0 : Option (Grid 12) := box27686_17_gram1463_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1463_run0_eq : (box27686_17_gram1462_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967586719571762198402130321021a761a59753a2719541a62184a097402130321021a780739143615252a154715371a271527140312130321021a787a3a07375a1a471a371a271)) = box27686_17_gram1463_run0 := by decide +kernel

private def box27686_17_gram1463_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1463_run0.bind (run row27686Orientation.signs 7 0x86b996b898b69675867195717621))).map Grid.toRows)
private def box27686_17_gram1463_run32 : Option (Grid 12) := box27686_17_gram1463_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1463_run32_eq : (box27686_17_gram1463_run0.bind (run row27686Orientation.signs 7 0x86b996b898b69675867195717621)) = box27686_17_gram1463_run32 := by decide +kernel

private theorem box27686_17_gram1463_run : box27686_17_gram1462_left.bind (run row27686Orientation.signs 39 0x86b996b898b6967586719571762198402130321021a761a59753a2719541a62184a097402130321021a780739143615252a154715371a271527140312130321021a787a3a07375a1a471a371a271) = box27686_17_gram1463_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x86b996b898b6967586719571762198402130321021a761a59753a2719541a62184a097402130321021a780739143615252a154715371a271527140312130321021a787a3a07375a1a471a371a271 box27686_17_gram1463_run0_eq (box27686_17_gram1463_run32_eq)

def box27686_17_gram1463 : Tree 12 := .close 39 0x86b996b898b6967586719571762198402130321021a761a59753a2719541a62184a097402130321021a780739143615252a154715371a271527140312130321021a787a3a07375a1a471a371a271
private theorem box27686_17_gram1463_checked : box27686_17_gram1463.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1462_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1463_run (by decide +kernel)

private def box27686_17_gram1464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1462_right.bind (run row27686Orientation.signs 9 0x21a7a273a3722130321032a721a7a371a271))).map Grid.toRows)
private def box27686_17_gram1464_run0 : Option (Grid 12) := box27686_17_gram1464_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1464_run0_eq : (box27686_17_gram1462_right.bind (run row27686Orientation.signs 9 0x21a7a273a3722130321032a721a7a371a271)) = box27686_17_gram1464_run0 := by decide +kernel

private theorem box27686_17_gram1464_run : box27686_17_gram1462_right.bind (run row27686Orientation.signs 9 0x21a7a273a3722130321032a721a7a371a271) = box27686_17_gram1464_run0 :=
  box27686_17_gram1464_run0_eq

def box27686_17_gram1464 : Tree 12 := .close 9 0x21a7a273a3722130321032a721a7a371a271
private theorem box27686_17_gram1464_checked : box27686_17_gram1464.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1462_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1464_run (by decide +kernel)

def box27686_17_gram1462 : Tree 12 := .split 14 0x21a7a27121a7a27121304371327084a743a732a787a3a072a3717031 1 10 (126464569001375) box27686_17_gram1463 box27686_17_gram1464
private theorem box27686_17_gram1462_checked : box27686_17_gram1462.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1461_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1462_run box27686_17_gram1462_left_eq box27686_17_gram1462_right_eq box27686_17_gram1463_checked box27686_17_gram1464_checked

private def box27686_17_gram1465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1461_right.bind (run row27686Orientation.signs 31 0x21868675617587a385a382a386738573a2738273a37263527621a3216321532121306320321021a76152a27152712130321032a721a787a375a1a371a271))).map Grid.toRows)
private def box27686_17_gram1465_run0 : Option (Grid 12) := box27686_17_gram1465_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1465_run0_eq : (box27686_17_gram1461_right.bind (run row27686Orientation.signs 31 0x21868675617587a385a382a386738573a2738273a37263527621a3216321532121306320321021a76152a27152712130321032a721a787a375a1a371a271)) = box27686_17_gram1465_run0 := by decide +kernel

private theorem box27686_17_gram1465_run : box27686_17_gram1461_right.bind (run row27686Orientation.signs 31 0x21868675617587a385a382a386738573a2738273a37263527621a3216321532121306320321021a76152a27152712130321032a721a787a375a1a371a271) = box27686_17_gram1465_run0 :=
  box27686_17_gram1465_run0_eq

def box27686_17_gram1465 : Tree 12 := .close 31 0x21868675617587a385a382a386738573a2738273a37263527621a3216321532121306320321021a76152a27152712130321032a721a787a375a1a371a271
private theorem box27686_17_gram1465_checked : box27686_17_gram1465.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1461_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1465_run (by decide +kernel)

def box27686_17_gram1461 : Tree 12 := .split 6 0x2130327032a7a273a3717031 1 7 (-34295154944767) box27686_17_gram1462 box27686_17_gram1465
private theorem box27686_17_gram1461_checked : box27686_17_gram1461.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1453_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1461_run box27686_17_gram1461_left_eq box27686_17_gram1461_right_eq box27686_17_gram1462_checked box27686_17_gram1465_checked

def box27686_17_gram1453 : Tree 12 := .split 2 0x54a1a471 3 7 (99804057662636) box27686_17_gram1454 box27686_17_gram1461
private theorem box27686_17_gram1453_checked : box27686_17_gram1453.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1452_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1453_run box27686_17_gram1453_left_eq box27686_17_gram1453_right_eq box27686_17_gram1454_checked box27686_17_gram1461_checked

private def box27686_17_gram1466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1452_right.bind (run row27686Orientation.signs 11 0x21303270705150315043534132a775a154a1a471a371))).map Grid.toRows)
private def box27686_17_gram1466_run0 : Option (Grid 12) := box27686_17_gram1466_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1466_run0_eq : (box27686_17_gram1452_right.bind (run row27686Orientation.signs 11 0x21303270705150315043534132a775a154a1a471a371)) = box27686_17_gram1466_run0 := by decide +kernel

private theorem box27686_17_gram1466_run : box27686_17_gram1452_right.bind (run row27686Orientation.signs 11 0x21303270705150315043534132a775a154a1a471a371) = box27686_17_gram1466_run0 :=
  box27686_17_gram1466_run0_eq

private def box27686_17_gram1466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1466_run0 0 0 3 7 (99804057662636) false).map Grid.toRows)
private def box27686_17_gram1466_left : Option (Grid 12) := box27686_17_gram1466_leftRows.map Grid.ofRows
private theorem box27686_17_gram1466_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1466_run0 0 0 3 7 (99804057662636) false = box27686_17_gram1466_left := by decide +kernel

private def box27686_17_gram1466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1466_run0 0 0 3 7 (99804057662636) true).map Grid.toRows)
private def box27686_17_gram1466_right : Option (Grid 12) := box27686_17_gram1466_rightRows.map Grid.ofRows
private theorem box27686_17_gram1466_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1466_run0 0 0 3 7 (99804057662636) true = box27686_17_gram1466_right := by decide +kernel

private def box27686_17_gram1467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1466_left.bind (run row27686Orientation.signs 12 0x312021a7a273a37232712130321032a721a7a273a3713271))).map Grid.toRows)
private def box27686_17_gram1467_run0 : Option (Grid 12) := box27686_17_gram1467_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1467_run0_eq : (box27686_17_gram1466_left.bind (run row27686Orientation.signs 12 0x312021a7a273a37232712130321032a721a7a273a3713271)) = box27686_17_gram1467_run0 := by decide +kernel

private theorem box27686_17_gram1467_run : box27686_17_gram1466_left.bind (run row27686Orientation.signs 12 0x312021a7a273a37232712130321032a721a7a273a3713271) = box27686_17_gram1467_run0 :=
  box27686_17_gram1467_run0_eq

def box27686_17_gram1467 : Tree 12 := .close 12 0x312021a7a273a37232712130321032a721a7a273a3713271
private theorem box27686_17_gram1467_checked : box27686_17_gram1467.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1466_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1467_run (by decide +kernel)

private def box27686_17_gram1468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1466_right.bind (run row27686Orientation.signs 9 0x321021a7a273a3723271213032a7a273a371))).map Grid.toRows)
private def box27686_17_gram1468_run0 : Option (Grid 12) := box27686_17_gram1468_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1468_run0_eq : (box27686_17_gram1466_right.bind (run row27686Orientation.signs 9 0x321021a7a273a3723271213032a7a273a371)) = box27686_17_gram1468_run0 := by decide +kernel

private theorem box27686_17_gram1468_run : box27686_17_gram1466_right.bind (run row27686Orientation.signs 9 0x321021a7a273a3723271213032a7a273a371) = box27686_17_gram1468_run0 :=
  box27686_17_gram1468_run0_eq

def box27686_17_gram1468 : Tree 12 := .close 9 0x321021a7a273a3723271213032a7a273a371
private theorem box27686_17_gram1468_checked : box27686_17_gram1468.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1466_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1468_run (by decide +kernel)

def box27686_17_gram1466 : Tree 12 := .split 11 0x21303270705150315043534132a775a154a1a471a371 3 7 (99804057662636) box27686_17_gram1467 box27686_17_gram1468
private theorem box27686_17_gram1466_checked : box27686_17_gram1466.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1452_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1466_run box27686_17_gram1466_left_eq box27686_17_gram1466_right_eq box27686_17_gram1467_checked box27686_17_gram1468_checked

def box27686_17_gram1452 : Tree 12 := .split 1 0x4371 1 10 (137985745758451) box27686_17_gram1453 box27686_17_gram1466
theorem box27686_17_gram1452_checked : box27686_17_gram1452.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1418_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1452_run box27686_17_gram1452_left_eq box27686_17_gram1452_right_eq box27686_17_gram1453_checked box27686_17_gram1466_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
