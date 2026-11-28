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
private def box27686_19_gram1450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1432_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_19_gram1450_run0 : Option (Grid 12) := box27686_19_gram1450_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1450_run0_eq : (box27686_19_gram1432_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_19_gram1450_run0 := by decide +kernel

private theorem box27686_19_gram1450_run : box27686_19_gram1432_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_19_gram1450_run0 :=
  box27686_19_gram1450_run0_eq

private def box27686_19_gram1450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1450_run0 0 0 3 7 (76643224788993) false).map Grid.toRows)
private def box27686_19_gram1450_left : Option (Grid 12) := box27686_19_gram1450_leftRows.map Grid.ofRows
private theorem box27686_19_gram1450_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1450_run0 0 0 3 7 (76643224788993) false = box27686_19_gram1450_left := by decide +kernel

private def box27686_19_gram1450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1450_run0 0 0 3 7 (76643224788993) true).map Grid.toRows)
private def box27686_19_gram1450_right : Option (Grid 12) := box27686_19_gram1450_rightRows.map Grid.ofRows
private theorem box27686_19_gram1450_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1450_run0 0 0 3 7 (76643224788993) true = box27686_19_gram1450_right := by decide +kernel

private theorem box27686_19_gram1451_run : box27686_19_gram1450_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram1450_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram1450_left

private def box27686_19_gram1451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1450_left 0 0 1 7 (-81242858479229) false).map Grid.toRows)
private def box27686_19_gram1451_left : Option (Grid 12) := box27686_19_gram1451_leftRows.map Grid.ofRows
private theorem box27686_19_gram1451_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1450_left 0 0 1 7 (-81242858479229) false = box27686_19_gram1451_left := by decide +kernel

private def box27686_19_gram1451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1450_left 0 0 1 7 (-81242858479229) true).map Grid.toRows)
private def box27686_19_gram1451_right : Option (Grid 12) := box27686_19_gram1451_rightRows.map Grid.ofRows
private theorem box27686_19_gram1451_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1450_left 0 0 1 7 (-81242858479229) true = box27686_19_gram1451_right := by decide +kernel

private def box27686_19_gram1452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1451_left.bind (run row27686Orientation.signs 25 0x80736372957132709740213084a787a37653637253717051a3415431403132705073914375a1a47163714371327175317031))).map Grid.toRows)
private def box27686_19_gram1452_run0 : Option (Grid 12) := box27686_19_gram1452_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1452_run0_eq : (box27686_19_gram1451_left.bind (run row27686Orientation.signs 25 0x80736372957132709740213084a787a37653637253717051a3415431403132705073914375a1a47163714371327175317031)) = box27686_19_gram1452_run0 := by decide +kernel

private theorem box27686_19_gram1452_run : box27686_19_gram1451_left.bind (run row27686Orientation.signs 25 0x80736372957132709740213084a787a37653637253717051a3415431403132705073914375a1a47163714371327175317031) = box27686_19_gram1452_run0 :=
  box27686_19_gram1452_run0_eq

private def box27686_19_gram1452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1452_run0 0 0 1 10 (150100704149380) false).map Grid.toRows)
private def box27686_19_gram1452_left : Option (Grid 12) := box27686_19_gram1452_leftRows.map Grid.ofRows
private theorem box27686_19_gram1452_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1452_run0 0 0 1 10 (150100704149380) false = box27686_19_gram1452_left := by decide +kernel

private def box27686_19_gram1452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1452_run0 0 0 1 10 (150100704149380) true).map Grid.toRows)
private def box27686_19_gram1452_right : Option (Grid 12) := box27686_19_gram1452_rightRows.map Grid.ofRows
private theorem box27686_19_gram1452_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1452_run0 0 0 1 10 (150100704149380) true = box27686_19_gram1452_right := by decide +kernel

private def box27686_19_gram1453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1452_left.bind (run row27686Orientation.signs 32 0x98b6967595a3a983a38282618621762182a032a0a94098409740954086b996b882a761a59675807396718741a3414031a6218621762198a084a082a061a587a390a384938193a9839873a2732173807391438271a3514351a0515031a62121a03270a9409740954061a587a390a38793a983a273a073a65376536352547153717051a341a940984084a787a384935273a07375a1a471a051a3419840))).map Grid.toRows)
private def box27686_19_gram1453_run0 : Option (Grid 12) := box27686_19_gram1453_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1453_run0_eq : (box27686_19_gram1452_left.bind (run row27686Orientation.signs 32 0x98b6967595a3a983a38282618621762182a032a0a94098409740954086b996b882a761a59675807396718741a3414031a6218621762198a084a082a061a587a390a384938193a9839873a2732173807391438271a3514351a0515031a62121a03270a9409740954061a587a390a38793a983a273a073a65376536352547153717051a341a940984084a787a384935273a07375a1a471a051a3419840)) = box27686_19_gram1453_run0 := by decide +kernel

private def box27686_19_gram1453_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1453_run0.bind (run row27686Orientation.signs 32 0x98b6967595a3a983a38282618621762182a032a0a94098409740954086b996b882a761a59675807396718741a3414031a6218621762198a084a082a061a587a390a384938193a9839873a2732173807391438271a3514351a0515031))).map Grid.toRows)
private def box27686_19_gram1453_run32 : Option (Grid 12) := box27686_19_gram1453_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1453_run32_eq : (box27686_19_gram1453_run0.bind (run row27686Orientation.signs 32 0x98b6967595a3a983a38282618621762182a032a0a94098409740954086b996b882a761a59675807396718741a3414031a6218621762198a084a082a061a587a390a384938193a9839873a2732173807391438271a3514351a0515031)) = box27686_19_gram1453_run32 := by decide +kernel

private def box27686_19_gram1453_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1453_run32.bind (run row27686Orientation.signs 14 0x98b6967595a3a983a38282618621762182a032a0a940984097409540))).map Grid.toRows)
private def box27686_19_gram1453_run64 : Option (Grid 12) := box27686_19_gram1453_run64Rows.map Grid.ofRows
private theorem box27686_19_gram1453_run64_eq : (box27686_19_gram1453_run32.bind (run row27686Orientation.signs 14 0x98b6967595a3a983a38282618621762182a032a0a940984097409540)) = box27686_19_gram1453_run64 := by decide +kernel

private theorem box27686_19_gram1453_run : box27686_19_gram1452_left.bind (run row27686Orientation.signs 78 0x98b6967595a3a983a38282618621762182a032a0a94098409740954086b996b882a761a59675807396718741a3414031a6218621762198a084a082a061a587a390a384938193a9839873a2732173807391438271a3514351a0515031a62121a03270a9409740954061a587a390a38793a983a273a073a65376536352547153717051a341a940984084a787a384935273a07375a1a471a051a3419840) = box27686_19_gram1453_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x98b6967595a3a983a38282618621762182a032a0a94098409740954086b996b882a761a59675807396718741a3414031a6218621762198a084a082a061a587a390a384938193a9839873a2732173807391438271a3514351a0515031a62121a03270a9409740954061a587a390a38793a983a273a073a65376536352547153717051a341a940984084a787a384935273a07375a1a471a051a3419840 box27686_19_gram1453_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x98b6967595a3a983a38282618621762182a032a0a94098409740954086b996b882a761a59675807396718741a3414031a6218621762198a084a082a061a587a390a384938193a9839873a2732173807391438271a3514351a0515031 box27686_19_gram1453_run32_eq (box27686_19_gram1453_run64_eq))

def box27686_19_gram1453 : Tree 12 := .close 78 0x98b6967595a3a983a38282618621762182a032a0a94098409740954086b996b882a761a59675807396718741a3414031a6218621762198a084a082a061a587a390a384938193a9839873a2732173807391438271a3514351a0515031a62121a03270a9409740954061a587a390a38793a983a273a073a65376536352547153717051a341a940984084a787a384935273a07375a1a471a051a3419840
private theorem box27686_19_gram1453_checked : box27686_19_gram1453.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1452_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1453_run (by decide +kernel)

private def box27686_19_gram1454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1452_right.bind (run row27686Orientation.signs 32 0xa083a07380a2a3827082826182a086b996b861a5967587a381939873a2732173807395439143a6218621762182a032a0974086b943a761a5a37587a396a390a380a38193a9839873a2732173a073a65376539143635254715371a451a3415431403132a0a940984084a743a7a675a37587a380a38493a2735273a07375a182a1a471a451a051a3419840))).map Grid.toRows)
private def box27686_19_gram1454_run0 : Option (Grid 12) := box27686_19_gram1454_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1454_run0_eq : (box27686_19_gram1452_right.bind (run row27686Orientation.signs 32 0xa083a07380a2a3827082826182a086b996b861a5967587a381939873a2732173807395439143a6218621762182a032a0974086b943a761a5a37587a396a390a380a38193a9839873a2732173a073a65376539143635254715371a451a3415431403132a0a940984084a743a7a675a37587a380a38493a2735273a07375a182a1a471a451a051a3419840)) = box27686_19_gram1454_run0 := by decide +kernel

private def box27686_19_gram1454_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1454_run0.bind (run row27686Orientation.signs 32 0xa083a07380a2a3827082826182a086b996b861a5967587a381939873a2732173807395439143a6218621762182a032a0974086b943a761a5a37587a396a390a380a38193a9839873a273))).map Grid.toRows)
private def box27686_19_gram1454_run32 : Option (Grid 12) := box27686_19_gram1454_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1454_run32_eq : (box27686_19_gram1454_run0.bind (run row27686Orientation.signs 32 0xa083a07380a2a3827082826182a086b996b861a5967587a381939873a2732173807395439143a6218621762182a032a0974086b943a761a5a37587a396a390a380a38193a9839873a273)) = box27686_19_gram1454_run32 := by decide +kernel

private def box27686_19_gram1454_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1454_run32.bind (run row27686Orientation.signs 5 0xa083a07380a2a3827082))).map Grid.toRows)
private def box27686_19_gram1454_run64 : Option (Grid 12) := box27686_19_gram1454_run64Rows.map Grid.ofRows
private theorem box27686_19_gram1454_run64_eq : (box27686_19_gram1454_run32.bind (run row27686Orientation.signs 5 0xa083a07380a2a3827082)) = box27686_19_gram1454_run64 := by decide +kernel

private theorem box27686_19_gram1454_run : box27686_19_gram1452_right.bind (run row27686Orientation.signs 69 0xa083a07380a2a3827082826182a086b996b861a5967587a381939873a2732173807395439143a6218621762182a032a0974086b943a761a5a37587a396a390a380a38193a9839873a2732173a073a65376539143635254715371a451a3415431403132a0a940984084a743a7a675a37587a380a38493a2735273a07375a182a1a471a451a051a3419840) = box27686_19_gram1454_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0xa083a07380a2a3827082826182a086b996b861a5967587a381939873a2732173807395439143a6218621762182a032a0974086b943a761a5a37587a396a390a380a38193a9839873a2732173a073a65376539143635254715371a451a3415431403132a0a940984084a743a7a675a37587a380a38493a2735273a07375a182a1a471a451a051a3419840 box27686_19_gram1454_run0_eq (run_from_eq row27686Orientation.signs 32 5 0xa083a07380a2a3827082826182a086b996b861a5967587a381939873a2732173807395439143a6218621762182a032a0974086b943a761a5a37587a396a390a380a38193a9839873a273 box27686_19_gram1454_run32_eq (box27686_19_gram1454_run64_eq))

def box27686_19_gram1454 : Tree 12 := .close 69 0xa083a07380a2a3827082826182a086b996b861a5967587a381939873a2732173807395439143a6218621762182a032a0974086b943a761a5a37587a396a390a380a38193a9839873a2732173a073a65376539143635254715371a451a3415431403132a0a940984084a743a7a675a37587a380a38493a2735273a07375a182a1a471a451a051a3419840
private theorem box27686_19_gram1454_checked : box27686_19_gram1454.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1452_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1454_run (by decide +kernel)

def box27686_19_gram1452 : Tree 12 := .split 25 0x80736372957132709740213084a787a37653637253717051a3415431403132705073914375a1a47163714371327175317031 1 10 (150100704149380) box27686_19_gram1453 box27686_19_gram1454
private theorem box27686_19_gram1452_checked : box27686_19_gram1452.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1451_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1452_run box27686_19_gram1452_left_eq box27686_19_gram1452_right_eq box27686_19_gram1453_checked box27686_19_gram1454_checked

private def box27686_19_gram1455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1451_right.bind (run row27686Orientation.signs 4 0x5031507353717031))).map Grid.toRows)
private def box27686_19_gram1455_run0 : Option (Grid 12) := box27686_19_gram1455_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1455_run0_eq : (box27686_19_gram1451_right.bind (run row27686Orientation.signs 4 0x5031507353717031)) = box27686_19_gram1455_run0 := by decide +kernel

private theorem box27686_19_gram1455_run : box27686_19_gram1451_right.bind (run row27686Orientation.signs 4 0x5031507353717031) = box27686_19_gram1455_run0 :=
  box27686_19_gram1455_run0_eq

private def box27686_19_gram1455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1455_run0 0 0 1 10 (150100704149380) false).map Grid.toRows)
private def box27686_19_gram1455_left : Option (Grid 12) := box27686_19_gram1455_leftRows.map Grid.ofRows
private theorem box27686_19_gram1455_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1455_run0 0 0 1 10 (150100704149380) false = box27686_19_gram1455_left := by decide +kernel

private def box27686_19_gram1455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1455_run0 0 0 1 10 (150100704149380) true).map Grid.toRows)
private def box27686_19_gram1455_right : Option (Grid 12) := box27686_19_gram1455_rightRows.map Grid.ofRows
private theorem box27686_19_gram1455_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1455_run0 0 0 1 10 (150100704149380) true = box27686_19_gram1455_right := by decide +kernel

private def box27686_19_gram1456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1455_left.bind (run row27686Orientation.signs 21 0x765363727653637276536372a051503140313270984084a743a787a3807354715371705175a1a471a371))).map Grid.toRows)
private def box27686_19_gram1456_run0 : Option (Grid 12) := box27686_19_gram1456_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1456_run0_eq : (box27686_19_gram1455_left.bind (run row27686Orientation.signs 21 0x765363727653637276536372a051503140313270984084a743a787a3807354715371705175a1a471a371)) = box27686_19_gram1456_run0 := by decide +kernel

private theorem box27686_19_gram1456_run : box27686_19_gram1455_left.bind (run row27686Orientation.signs 21 0x765363727653637276536372a051503140313270984084a743a787a3807354715371705175a1a471a371) = box27686_19_gram1456_run0 :=
  box27686_19_gram1456_run0_eq

private def box27686_19_gram1456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1456_run0 0 0 3 7 (70695996724500) false).map Grid.toRows)
private def box27686_19_gram1456_left : Option (Grid 12) := box27686_19_gram1456_leftRows.map Grid.ofRows
private theorem box27686_19_gram1456_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1456_run0 0 0 3 7 (70695996724500) false = box27686_19_gram1456_left := by decide +kernel

private def box27686_19_gram1456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1456_run0 0 0 3 7 (70695996724500) true).map Grid.toRows)
private def box27686_19_gram1456_right : Option (Grid 12) := box27686_19_gram1456_rightRows.map Grid.ofRows
private theorem box27686_19_gram1456_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1456_run0 0 0 3 7 (70695996724500) true = box27686_19_gram1456_right := by decide +kernel

private def box27686_19_gram1457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1456_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762182a761a5879381939873a621974061a5a27382732173a65391436352403132a03270984084a743a787a380a352736372a371537170313270))).map Grid.toRows)
private def box27686_19_gram1457_run0 : Option (Grid 12) := box27686_19_gram1457_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1457_run0_eq : (box27686_19_gram1456_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762182a761a5879381939873a621974061a5a27382732173a65391436352403132a03270984084a743a787a380a352736372a371537170313270)) = box27686_19_gram1457_run0 := by decide +kernel

private def box27686_19_gram1457_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1457_run0.bind (run row27686Orientation.signs 2 0x86b996b8))).map Grid.toRows)
private def box27686_19_gram1457_run32 : Option (Grid 12) := box27686_19_gram1457_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1457_run32_eq : (box27686_19_gram1457_run0.bind (run row27686Orientation.signs 2 0x86b996b8)) = box27686_19_gram1457_run32 := by decide +kernel

private theorem box27686_19_gram1457_run : box27686_19_gram1456_left.bind (run row27686Orientation.signs 34 0x86b996b898b696718621762182a761a5879381939873a621974061a5a27382732173a65391436352403132a03270984084a743a787a380a352736372a371537170313270) = box27686_19_gram1457_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x86b996b898b696718621762182a761a5879381939873a621974061a5a27382732173a65391436352403132a03270984084a743a787a380a352736372a371537170313270 box27686_19_gram1457_run0_eq (box27686_19_gram1457_run32_eq)

def box27686_19_gram1457 : Tree 12 := .close 34 0x86b996b898b696718621762182a761a5879381939873a621974061a5a27382732173a65391436352403132a03270984084a743a787a380a352736372a371537170313270
private theorem box27686_19_gram1457_checked : box27686_19_gram1457.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1456_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1457_run (by decide +kernel)

private def box27686_19_gram1458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1456_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675967186217621984082a761a58193984395718741a62184a082a0974061a5849381939873a27321738073a65395439143904363529571403132709840974084a743a787a384935273a073807391436372a3715371327170313270))).map Grid.toRows)
private def box27686_19_gram1458_run0 : Option (Grid 12) := box27686_19_gram1458_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1458_run0_eq : (box27686_19_gram1456_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675967186217621984082a761a58193984395718741a62184a082a0974061a5849381939873a27321738073a65395439143904363529571403132709840974084a743a787a384935273a073807391436372a3715371327170313270)) = box27686_19_gram1458_run0 := by decide +kernel

private def box27686_19_gram1458_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1458_run0.bind (run row27686Orientation.signs 17 0x86b996b898b69675967186217621984082a761a58193984395718741a62184a082a0))).map Grid.toRows)
private def box27686_19_gram1458_run32 : Option (Grid 12) := box27686_19_gram1458_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1458_run32_eq : (box27686_19_gram1458_run0.bind (run row27686Orientation.signs 17 0x86b996b898b69675967186217621984082a761a58193984395718741a62184a082a0)) = box27686_19_gram1458_run32 := by decide +kernel

private theorem box27686_19_gram1458_run : box27686_19_gram1456_right.bind (run row27686Orientation.signs 49 0x86b996b898b69675967186217621984082a761a58193984395718741a62184a082a0974061a5849381939873a27321738073a65395439143904363529571403132709840974084a743a787a384935273a073807391436372a3715371327170313270) = box27686_19_gram1458_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x86b996b898b69675967186217621984082a761a58193984395718741a62184a082a0974061a5849381939873a27321738073a65395439143904363529571403132709840974084a743a787a384935273a073807391436372a3715371327170313270 box27686_19_gram1458_run0_eq (box27686_19_gram1458_run32_eq)

def box27686_19_gram1458 : Tree 12 := .close 49 0x86b996b898b69675967186217621984082a761a58193984395718741a62184a082a0974061a5849381939873a27321738073a65395439143904363529571403132709840974084a743a787a384935273a073807391436372a3715371327170313270
private theorem box27686_19_gram1458_checked : box27686_19_gram1458.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1456_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1458_run (by decide +kernel)

def box27686_19_gram1456 : Tree 12 := .split 21 0x765363727653637276536372a051503140313270984084a743a787a3807354715371705175a1a471a371 3 7 (70695996724500) box27686_19_gram1457 box27686_19_gram1458
private theorem box27686_19_gram1456_checked : box27686_19_gram1456.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1455_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1456_run box27686_19_gram1456_left_eq box27686_19_gram1456_right_eq box27686_19_gram1457_checked box27686_19_gram1458_checked

private def box27686_19_gram1459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1455_right.bind (run row27686Orientation.signs 17 0x637276536372527376536372327032a787a353717051a341403143a775a1a471a371))).map Grid.toRows)
private def box27686_19_gram1459_run0 : Option (Grid 12) := box27686_19_gram1459_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1459_run0_eq : (box27686_19_gram1455_right.bind (run row27686Orientation.signs 17 0x637276536372527376536372327032a787a353717051a341403143a775a1a471a371)) = box27686_19_gram1459_run0 := by decide +kernel

private theorem box27686_19_gram1459_run : box27686_19_gram1455_right.bind (run row27686Orientation.signs 17 0x637276536372527376536372327032a787a353717051a341403143a775a1a471a371) = box27686_19_gram1459_run0 :=
  box27686_19_gram1459_run0_eq

private def box27686_19_gram1459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1459_run0 0 0 3 7 (70695996724500) false).map Grid.toRows)
private def box27686_19_gram1459_left : Option (Grid 12) := box27686_19_gram1459_leftRows.map Grid.ofRows
private theorem box27686_19_gram1459_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1459_run0 0 0 3 7 (70695996724500) false = box27686_19_gram1459_left := by decide +kernel

private def box27686_19_gram1459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1459_run0 0 0 3 7 (70695996724500) true).map Grid.toRows)
private def box27686_19_gram1459_right : Option (Grid 12) := box27686_19_gram1459_rightRows.map Grid.ofRows
private theorem box27686_19_gram1459_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1459_run0 0 0 3 7 (70695996724500) true = box27686_19_gram1459_right := by decide +kernel

private def box27686_19_gram1460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1459_left.bind (run row27686Orientation.signs 32 0x409884a798b68732967182618621762186b961a596758193987387a196719571a6217621974061a58193a2738273217380737653914390434031a6213270984084a743a732a761a587a3a27321738073a6536352a37170313270))).map Grid.toRows)
private def box27686_19_gram1460_run0 : Option (Grid 12) := box27686_19_gram1460_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1460_run0_eq : (box27686_19_gram1459_left.bind (run row27686Orientation.signs 32 0x409884a798b68732967182618621762186b961a596758193987387a196719571a6217621974061a58193a2738273217380737653914390434031a6213270984084a743a732a761a587a3a27321738073a6536352a37170313270)) = box27686_19_gram1460_run0 := by decide +kernel

private def box27686_19_gram1460_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1460_run0.bind (run row27686Orientation.signs 13 0x409884a798b68732967182618621762186b961a5967581939873))).map Grid.toRows)
private def box27686_19_gram1460_run32 : Option (Grid 12) := box27686_19_gram1460_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1460_run32_eq : (box27686_19_gram1460_run0.bind (run row27686Orientation.signs 13 0x409884a798b68732967182618621762186b961a5967581939873)) = box27686_19_gram1460_run32 := by decide +kernel

private theorem box27686_19_gram1460_run : box27686_19_gram1459_left.bind (run row27686Orientation.signs 45 0x409884a798b68732967182618621762186b961a596758193987387a196719571a6217621974061a58193a2738273217380737653914390434031a6213270984084a743a732a761a587a3a27321738073a6536352a37170313270) = box27686_19_gram1460_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x409884a798b68732967182618621762186b961a596758193987387a196719571a6217621974061a58193a2738273217380737653914390434031a6213270984084a743a732a761a587a3a27321738073a6536352a37170313270 box27686_19_gram1460_run0_eq (box27686_19_gram1460_run32_eq)

def box27686_19_gram1460 : Tree 12 := .close 45 0x409884a798b68732967182618621762186b961a596758193987387a196719571a6217621974061a58193a2738273217380737653914390434031a6213270984084a743a732a761a587a3a27321738073a6536352a37170313270
private theorem box27686_19_gram1460_checked : box27686_19_gram1460.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1459_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1460_run (by decide +kernel)

private def box27686_19_gram1461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1459_right.bind (run row27686Orientation.signs 32 0x98b69671862176219740213086b998b661a59675819398738273914390439571a6218621762132a09740213043a732a761a587a38193a273827391439043a451a351a05154314031a62132709840213084a743a732a761a587a3a2738073a6536352a371537170313270))).map Grid.toRows)
private def box27686_19_gram1461_run0 : Option (Grid 12) := box27686_19_gram1461_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1461_run0_eq : (box27686_19_gram1459_right.bind (run row27686Orientation.signs 32 0x98b69671862176219740213086b998b661a59675819398738273914390439571a6218621762132a09740213043a732a761a587a38193a273827391439043a451a351a05154314031a62132709840213084a743a732a761a587a3a2738073a6536352a371537170313270)) = box27686_19_gram1461_run0 := by decide +kernel

private def box27686_19_gram1461_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1461_run0.bind (run row27686Orientation.signs 21 0x98b69671862176219740213086b998b661a59675819398738273914390439571a6218621762132a09740))).map Grid.toRows)
private def box27686_19_gram1461_run32 : Option (Grid 12) := box27686_19_gram1461_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1461_run32_eq : (box27686_19_gram1461_run0.bind (run row27686Orientation.signs 21 0x98b69671862176219740213086b998b661a59675819398738273914390439571a6218621762132a09740)) = box27686_19_gram1461_run32 := by decide +kernel

private theorem box27686_19_gram1461_run : box27686_19_gram1459_right.bind (run row27686Orientation.signs 53 0x98b69671862176219740213086b998b661a59675819398738273914390439571a6218621762132a09740213043a732a761a587a38193a273827391439043a451a351a05154314031a62132709840213084a743a732a761a587a3a2738073a6536352a371537170313270) = box27686_19_gram1461_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x98b69671862176219740213086b998b661a59675819398738273914390439571a6218621762132a09740213043a732a761a587a38193a273827391439043a451a351a05154314031a62132709840213084a743a732a761a587a3a2738073a6536352a371537170313270 box27686_19_gram1461_run0_eq (box27686_19_gram1461_run32_eq)

def box27686_19_gram1461 : Tree 12 := .close 53 0x98b69671862176219740213086b998b661a59675819398738273914390439571a6218621762132a09740213043a732a761a587a38193a273827391439043a451a351a05154314031a62132709840213084a743a732a761a587a3a2738073a6536352a371537170313270
private theorem box27686_19_gram1461_checked : box27686_19_gram1461.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1459_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1461_run (by decide +kernel)

def box27686_19_gram1459 : Tree 12 := .split 17 0x637276536372527376536372327032a787a353717051a341403143a775a1a471a371 3 7 (70695996724500) box27686_19_gram1460 box27686_19_gram1461
private theorem box27686_19_gram1459_checked : box27686_19_gram1459.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1455_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1459_run box27686_19_gram1459_left_eq box27686_19_gram1459_right_eq box27686_19_gram1460_checked box27686_19_gram1461_checked

def box27686_19_gram1455 : Tree 12 := .split 4 0x5031507353717031 1 10 (150100704149380) box27686_19_gram1456 box27686_19_gram1459
private theorem box27686_19_gram1455_checked : box27686_19_gram1455.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1451_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1455_run box27686_19_gram1455_left_eq box27686_19_gram1455_right_eq box27686_19_gram1456_checked box27686_19_gram1459_checked

def box27686_19_gram1451 : Tree 12 := .split 0 0x0 1 7 (-81242858479229) box27686_19_gram1452 box27686_19_gram1455
private theorem box27686_19_gram1451_checked : box27686_19_gram1451.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1450_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1451_run box27686_19_gram1451_left_eq box27686_19_gram1451_right_eq box27686_19_gram1452_checked box27686_19_gram1455_checked

private def box27686_19_gram1462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1450_right.bind (run row27686Orientation.signs 4 0x9230507332717531))).map Grid.toRows)
private def box27686_19_gram1462_run0 : Option (Grid 12) := box27686_19_gram1462_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1462_run0_eq : (box27686_19_gram1450_right.bind (run row27686Orientation.signs 4 0x9230507332717531)) = box27686_19_gram1462_run0 := by decide +kernel

private theorem box27686_19_gram1462_run : box27686_19_gram1450_right.bind (run row27686Orientation.signs 4 0x9230507332717531) = box27686_19_gram1462_run0 :=
  box27686_19_gram1462_run0_eq

private def box27686_19_gram1462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1462_run0 0 0 1 7 (-81242858479229) false).map Grid.toRows)
private def box27686_19_gram1462_left : Option (Grid 12) := box27686_19_gram1462_leftRows.map Grid.ofRows
private theorem box27686_19_gram1462_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1462_run0 0 0 1 7 (-81242858479229) false = box27686_19_gram1462_left := by decide +kernel

private def box27686_19_gram1462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1462_run0 0 0 1 7 (-81242858479229) true).map Grid.toRows)
private def box27686_19_gram1462_right : Option (Grid 12) := box27686_19_gram1462_rightRows.map Grid.ofRows
private theorem box27686_19_gram1462_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1462_run0 0 0 1 7 (-81242858479229) true = box27686_19_gram1462_right := by decide +kernel

private def box27686_19_gram1463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1462_left.bind (run row27686Orientation.signs 3 0xa17575a17531))).map Grid.toRows)
private def box27686_19_gram1463_run0 : Option (Grid 12) := box27686_19_gram1463_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1463_run0_eq : (box27686_19_gram1462_left.bind (run row27686Orientation.signs 3 0xa17575a17531)) = box27686_19_gram1463_run0 := by decide +kernel

private theorem box27686_19_gram1463_run : box27686_19_gram1462_left.bind (run row27686Orientation.signs 3 0xa17575a17531) = box27686_19_gram1463_run0 :=
  box27686_19_gram1463_run0_eq

def box27686_19_gram1463 : Tree 12 := .close 3 0xa17575a17531
private theorem box27686_19_gram1463_checked : box27686_19_gram1463.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1462_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1463_run (by decide +kernel)

private def box27686_19_gram1464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1462_right.bind (run row27686Orientation.signs 16 0x637276535431503140313270637253717051327043a7807375a1a471a3717031))).map Grid.toRows)
private def box27686_19_gram1464_run0 : Option (Grid 12) := box27686_19_gram1464_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1464_run0_eq : (box27686_19_gram1462_right.bind (run row27686Orientation.signs 16 0x637276535431503140313270637253717051327043a7807375a1a471a3717031)) = box27686_19_gram1464_run0 := by decide +kernel

private theorem box27686_19_gram1464_run : box27686_19_gram1462_right.bind (run row27686Orientation.signs 16 0x637276535431503140313270637253717051327043a7807375a1a471a3717031) = box27686_19_gram1464_run0 :=
  box27686_19_gram1464_run0_eq

private def box27686_19_gram1464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1464_run0 0 0 1 10 (150100704149380) false).map Grid.toRows)
private def box27686_19_gram1464_left : Option (Grid 12) := box27686_19_gram1464_leftRows.map Grid.ofRows
private theorem box27686_19_gram1464_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1464_run0 0 0 1 10 (150100704149380) false = box27686_19_gram1464_left := by decide +kernel

private def box27686_19_gram1464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1464_run0 0 0 1 10 (150100704149380) true).map Grid.toRows)
private def box27686_19_gram1464_right : Option (Grid 12) := box27686_19_gram1464_rightRows.map Grid.ofRows
private theorem box27686_19_gram1464_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1464_run0 0 0 1 10 (150100704149380) true = box27686_19_gram1464_right := by decide +kernel

private def box27686_19_gram1465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1464_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967186217621984086b996b884a798b661a5819391438732a6719671826186217621984086b99675617590a3762184a0974061a58493819395434031a62198a082a0a94043a761a58073a65376539143904363529571a4515431403121a0974043a787a3a2735273217391436372a451a3514351a0515031327054715371705175a1a471))).map Grid.toRows)
private def box27686_19_gram1465_run0 : Option (Grid 12) := box27686_19_gram1465_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1465_run0_eq : (box27686_19_gram1464_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967186217621984086b996b884a798b661a5819391438732a6719671826186217621984086b99675617590a3762184a0974061a58493819395434031a62198a082a0a94043a761a58073a65376539143904363529571a4515431403121a0974043a787a3a2735273217391436372a451a3514351a0515031327054715371705175a1a471)) = box27686_19_gram1465_run0 := by decide +kernel

private def box27686_19_gram1465_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1465_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967186217621984086b996b884a798b661a5819391438732a6719671826186217621984086b99675617590a3762184a0974061a58493819395434031a62198a082a0a940))).map Grid.toRows)
private def box27686_19_gram1465_run32 : Option (Grid 12) := box27686_19_gram1465_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1465_run32_eq : (box27686_19_gram1465_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967186217621984086b996b884a798b661a5819391438732a6719671826186217621984086b99675617590a3762184a0974061a58493819395434031a62198a082a0a940)) = box27686_19_gram1465_run32 := by decide +kernel

private def box27686_19_gram1465_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1465_run32.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6637596718621))).map Grid.toRows)
private def box27686_19_gram1465_run64 : Option (Grid 12) := box27686_19_gram1465_run64Rows.map Grid.ofRows
private theorem box27686_19_gram1465_run64_eq : (box27686_19_gram1465_run32.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6637596718621)) = box27686_19_gram1465_run64 := by decide +kernel

private theorem box27686_19_gram1465_run : box27686_19_gram1464_left.bind (run row27686Orientation.signs 71 0x63b996b8b39898b66375967186217621984086b996b884a798b661a5819391438732a6719671826186217621984086b99675617590a3762184a0974061a58493819395434031a62198a082a0a94043a761a58073a65376539143904363529571a4515431403121a0974043a787a3a2735273217391436372a451a3514351a0515031327054715371705175a1a471) = box27686_19_gram1465_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x63b996b8b39898b66375967186217621984086b996b884a798b661a5819391438732a6719671826186217621984086b99675617590a3762184a0974061a58493819395434031a62198a082a0a94043a761a58073a65376539143904363529571a4515431403121a0974043a787a3a2735273217391436372a451a3514351a0515031327054715371705175a1a471 box27686_19_gram1465_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x63b996b8b39898b66375967186217621984086b996b884a798b661a5819391438732a6719671826186217621984086b99675617590a3762184a0974061a58493819395434031a62198a082a0a940 box27686_19_gram1465_run32_eq (box27686_19_gram1465_run64_eq))

def box27686_19_gram1465 : Tree 12 := .close 71 0x63b996b8b39898b66375967186217621984086b996b884a798b661a5819391438732a6719671826186217621984086b99675617590a3762184a0974061a58493819395434031a62198a082a0a94043a761a58073a65376539143904363529571a4515431403121a0974043a787a3a2735273217391436372a451a3514351a0515031327054715371705175a1a471
private theorem box27686_19_gram1465_checked : box27686_19_gram1465.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1464_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1465_run (by decide +kernel)

private def box27686_19_gram1466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1464_right.bind (run row27686Orientation.signs 32 0x964264816471927142719761926196317621213086b963a996b898b661a59675637592a38193a671a6218621762142a032a0a940984097409540213086b984a732a795769675617587a390a38193a2738273954391439571a35143515031403176213270a94098409740213043a742a761a590a376539143635254715371a451705154314031a62132a0a940213084a743a732a761a5a67587a3a2735273a07375a1a471a451a351a051))).map Grid.toRows)
private def box27686_19_gram1466_run0 : Option (Grid 12) := box27686_19_gram1466_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1466_run0_eq : (box27686_19_gram1464_right.bind (run row27686Orientation.signs 32 0x964264816471927142719761926196317621213086b963a996b898b661a59675637592a38193a671a6218621762142a032a0a940984097409540213086b984a732a795769675617587a390a38193a2738273954391439571a35143515031403176213270a94098409740213043a742a761a590a376539143635254715371a451705154314031a62132a0a940213084a743a732a761a5a67587a3a2735273a07375a1a471a451a351a051)) = box27686_19_gram1466_run0 := by decide +kernel

private def box27686_19_gram1466_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1466_run0.bind (run row27686Orientation.signs 32 0x964264816471927142719761926196317621213086b963a996b898b661a59675637592a38193a671a6218621762142a032a0a940984097409540213086b984a732a795769675617587a390a38193a2738273954391439571a35143515031403176213270a94098409740))).map Grid.toRows)
private def box27686_19_gram1466_run32 : Option (Grid 12) := box27686_19_gram1466_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1466_run32_eq : (box27686_19_gram1466_run0.bind (run row27686Orientation.signs 32 0x964264816471927142719761926196317621213086b963a996b898b661a59675637592a38193a671a6218621762142a032a0a940984097409540213086b984a732a795769675617587a390a38193a2738273954391439571a35143515031403176213270a94098409740)) = box27686_19_gram1466_run32 := by decide +kernel

private def box27686_19_gram1466_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1466_run32.bind (run row27686Orientation.signs 21 0x964264816471927142719761926196317621213086b963a996b898b661a59675637592a38193a671a621))).map Grid.toRows)
private def box27686_19_gram1466_run64 : Option (Grid 12) := box27686_19_gram1466_run64Rows.map Grid.ofRows
private theorem box27686_19_gram1466_run64_eq : (box27686_19_gram1466_run32.bind (run row27686Orientation.signs 21 0x964264816471927142719761926196317621213086b963a996b898b661a59675637592a38193a671a621)) = box27686_19_gram1466_run64 := by decide +kernel

private theorem box27686_19_gram1466_run : box27686_19_gram1464_right.bind (run row27686Orientation.signs 85 0x964264816471927142719761926196317621213086b963a996b898b661a59675637592a38193a671a6218621762142a032a0a940984097409540213086b984a732a795769675617587a390a38193a2738273954391439571a35143515031403176213270a94098409740213043a742a761a590a376539143635254715371a451705154314031a62132a0a940213084a743a732a761a5a67587a3a2735273a07375a1a471a451a351a051) = box27686_19_gram1466_run64 :=
  run_from_eq row27686Orientation.signs 32 53 0x964264816471927142719761926196317621213086b963a996b898b661a59675637592a38193a671a6218621762142a032a0a940984097409540213086b984a732a795769675617587a390a38193a2738273954391439571a35143515031403176213270a94098409740213043a742a761a590a376539143635254715371a451705154314031a62132a0a940213084a743a732a761a5a67587a3a2735273a07375a1a471a451a351a051 box27686_19_gram1466_run0_eq (run_from_eq row27686Orientation.signs 32 21 0x964264816471927142719761926196317621213086b963a996b898b661a59675637592a38193a671a6218621762142a032a0a940984097409540213086b984a732a795769675617587a390a38193a2738273954391439571a35143515031403176213270a94098409740 box27686_19_gram1466_run32_eq (box27686_19_gram1466_run64_eq))

def box27686_19_gram1466 : Tree 12 := .close 85 0x964264816471927142719761926196317621213086b963a996b898b661a59675637592a38193a671a6218621762142a032a0a940984097409540213086b984a732a795769675617587a390a38193a2738273954391439571a35143515031403176213270a94098409740213043a742a761a590a376539143635254715371a451705154314031a62132a0a940213084a743a732a761a5a67587a3a2735273a07375a1a471a451a351a051
private theorem box27686_19_gram1466_checked : box27686_19_gram1466.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1464_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1466_run (by decide +kernel)

def box27686_19_gram1464 : Tree 12 := .split 16 0x637276535431503140313270637253717051327043a7807375a1a471a3717031 1 10 (150100704149380) box27686_19_gram1465 box27686_19_gram1466
private theorem box27686_19_gram1464_checked : box27686_19_gram1464.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1462_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1464_run box27686_19_gram1464_left_eq box27686_19_gram1464_right_eq box27686_19_gram1465_checked box27686_19_gram1466_checked

def box27686_19_gram1462 : Tree 12 := .split 4 0x9230507332717531 1 7 (-81242858479229) box27686_19_gram1463 box27686_19_gram1464
private theorem box27686_19_gram1462_checked : box27686_19_gram1462.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1450_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1462_run box27686_19_gram1462_left_eq box27686_19_gram1462_right_eq box27686_19_gram1463_checked box27686_19_gram1464_checked

def box27686_19_gram1450 : Tree 12 := .split 1 0x75a1 3 7 (76643224788993) box27686_19_gram1451 box27686_19_gram1462
theorem box27686_19_gram1450_checked : box27686_19_gram1450.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1432_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1450_run box27686_19_gram1450_left_eq box27686_19_gram1450_right_eq box27686_19_gram1451_checked box27686_19_gram1462_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
