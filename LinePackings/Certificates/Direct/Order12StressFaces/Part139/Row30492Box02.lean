module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30492Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30492Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30492 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30492_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30492Pattern row30492Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box30492_2_start : Option (Grid 12) := box30492_2_startRows.map Grid.ofRows
private theorem box30492_2_start_eq : (some (angleStart row30492Pattern row30492Cuts (204896190859312, 205265626766245))) = box30492_2_start := by decide +kernel

private def box30492_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_2_start.bind (run row30492Orientation.signs 12 0xb5a8b184a854a15454a8a854b0727130b297548181603160))).map Grid.toRows)
private def box30492_2_gram0_run0 : Option (Grid 12) := box30492_2_gram0_run0Rows.map Grid.ofRows
private theorem box30492_2_gram0_run0_eq : (box30492_2_start.bind (run row30492Orientation.signs 12 0xb5a8b184a854a15454a8a854b0727130b297548181603160)) = box30492_2_gram0_run0 := by decide +kernel

private theorem box30492_2_gram0_run : box30492_2_start.bind (run row30492Orientation.signs 12 0xb5a8b184a854a15454a8a854b0727130b297548181603160) = box30492_2_gram0_run0 :=
  box30492_2_gram0_run0_eq

private def box30492_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30492Orientation.signs box30492_2_gram0_run0 0 0 6 8 (-124132867808171) false).map Grid.toRows)
private def box30492_2_gram0_left : Option (Grid 12) := box30492_2_gram0_leftRows.map Grid.ofRows
private theorem box30492_2_gram0_left_eq : splitChild? row30492Orientation.signs box30492_2_gram0_run0 0 0 6 8 (-124132867808171) false = box30492_2_gram0_left := by decide +kernel

private def box30492_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30492Orientation.signs box30492_2_gram0_run0 0 0 6 8 (-124132867808171) true).map Grid.toRows)
private def box30492_2_gram0_right : Option (Grid 12) := box30492_2_gram0_rightRows.map Grid.ofRows
private theorem box30492_2_gram0_right_eq : splitChild? row30492Orientation.signs box30492_2_gram0_run0 0 0 6 8 (-124132867808171) true = box30492_2_gram0_right := by decide +kernel

private def box30492_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_2_gram0_left.bind (run row30492Orientation.signs 2 0xa2b6b682))).map Grid.toRows)
private def box30492_2_gram1_run0 : Option (Grid 12) := box30492_2_gram1_run0Rows.map Grid.ofRows
private theorem box30492_2_gram1_run0_eq : (box30492_2_gram0_left.bind (run row30492Orientation.signs 2 0xa2b6b682)) = box30492_2_gram1_run0 := by decide +kernel

private theorem box30492_2_gram1_run : box30492_2_gram0_left.bind (run row30492Orientation.signs 2 0xa2b6b682) = box30492_2_gram1_run0 :=
  box30492_2_gram1_run0_eq

private def box30492_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30492Orientation.signs box30492_2_gram1_run0 0 0 6 8 (-164699247287208) false).map Grid.toRows)
private def box30492_2_gram1_left : Option (Grid 12) := box30492_2_gram1_leftRows.map Grid.ofRows
private theorem box30492_2_gram1_left_eq : splitChild? row30492Orientation.signs box30492_2_gram1_run0 0 0 6 8 (-164699247287208) false = box30492_2_gram1_left := by decide +kernel

private def box30492_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30492Orientation.signs box30492_2_gram1_run0 0 0 6 8 (-164699247287208) true).map Grid.toRows)
private def box30492_2_gram1_right : Option (Grid 12) := box30492_2_gram1_rightRows.map Grid.ofRows
private theorem box30492_2_gram1_right_eq : splitChild? row30492Orientation.signs box30492_2_gram1_run0 0 0 6 8 (-164699247287208) true = box30492_2_gram1_right := by decide +kernel

private def box30492_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_2_gram1_left.bind (run row30492Orientation.signs 30 0xb293b97397b2b392b972b3729732329832b7b29792b6b386b685b28586b2b982b372b562b5a8329832b7b29792b6b386b685b285a8658265b562b680))).map Grid.toRows)
private def box30492_2_gram2_run0 : Option (Grid 12) := box30492_2_gram2_run0Rows.map Grid.ofRows
private theorem box30492_2_gram2_run0_eq : (box30492_2_gram1_left.bind (run row30492Orientation.signs 30 0xb293b97397b2b392b972b3729732329832b7b29792b6b386b685b28586b2b982b372b562b5a8329832b7b29792b6b386b685b285a8658265b562b680)) = box30492_2_gram2_run0 := by decide +kernel

private theorem box30492_2_gram2_run : box30492_2_gram1_left.bind (run row30492Orientation.signs 30 0xb293b97397b2b392b972b3729732329832b7b29792b6b386b685b28586b2b982b372b562b5a8329832b7b29792b6b386b685b285a8658265b562b680) = box30492_2_gram2_run0 :=
  box30492_2_gram2_run0_eq

def box30492_2_gram2 : Tree 12 := .close 30 0xb293b97397b2b392b972b3729732329832b7b29792b6b386b685b28586b2b982b372b562b5a8329832b7b29792b6b386b685b285a8658265b562b680
private theorem box30492_2_gram2_checked : box30492_2_gram2.checkToFrom row30492Orientation.signs (fun _ => false) box30492_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box30492_2_gram2_run (by decide +kernel)

private def box30492_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_2_gram1_right.bind (run row30492Orientation.signs 32 0x9761973176212130312071b921b93298b29792a631a66185a37591a4a15461a38193a563a163a7537153b982756254a16391a961a361a931973176313160a23071b9b2976185a37591a4a1548193a563a163a063a753715361537562605254a1a361a04197317631316071b950b8b5a8a9b7a896a37591a4a563a1635063a75371536153b982a082a072a86275626052a3617631316050b8b5a8a9b7b297a2b6a375a1545063a753765371536153b9825482b0824082b562a361428031604210a3b8b3985398b297a386b16361532153b982b6829582a86270324031316021306398539832989586a28642858265a1848160))).map Grid.toRows)
private def box30492_2_gram3_run0 : Option (Grid 12) := box30492_2_gram3_run0Rows.map Grid.ofRows
private theorem box30492_2_gram3_run0_eq : (box30492_2_gram1_right.bind (run row30492Orientation.signs 32 0x9761973176212130312071b921b93298b29792a631a66185a37591a4a15461a38193a563a163a7537153b982756254a16391a961a361a931973176313160a23071b9b2976185a37591a4a1548193a563a163a063a753715361537562605254a1a361a04197317631316071b950b8b5a8a9b7a896a37591a4a563a1635063a75371536153b982a082a072a86275626052a3617631316050b8b5a8a9b7b297a2b6a375a1545063a753765371536153b9825482b0824082b562a361428031604210a3b8b3985398b297a386b16361532153b982b6829582a86270324031316021306398539832989586a28642858265a1848160)) = box30492_2_gram3_run0 := by decide +kernel

private def box30492_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_2_gram3_run0.bind (run row30492Orientation.signs 32 0x9761973176212130312071b921b93298b29792a631a66185a37591a4a15461a38193a563a163a7537153b982756254a16391a961a361a931973176313160a23071b9b2976185a37591a4a1548193a563a163a063a753715361537562605254a1a361a04197317631316071b950b8b5a8a9b7a896a37591a4a563a1635063a75371536153b982a082a072a86275626052a3617631316050b8b5a8a9b7b297a2b6a375a1545063a753765371536153b9825482))).map Grid.toRows)
private def box30492_2_gram3_run32 : Option (Grid 12) := box30492_2_gram3_run32Rows.map Grid.ofRows
private theorem box30492_2_gram3_run32_eq : (box30492_2_gram3_run0.bind (run row30492Orientation.signs 32 0x9761973176212130312071b921b93298b29792a631a66185a37591a4a15461a38193a563a163a7537153b982756254a16391a961a361a931973176313160a23071b9b2976185a37591a4a1548193a563a163a063a753715361537562605254a1a361a04197317631316071b950b8b5a8a9b7a896a37591a4a563a1635063a75371536153b982a082a072a86275626052a3617631316050b8b5a8a9b7b297a2b6a375a1545063a753765371536153b9825482)) = box30492_2_gram3_run32 := by decide +kernel

private def box30492_2_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_2_gram3_run32.bind (run row30492Orientation.signs 32 0x9761973176212130312071b921b93298b29792a631a66185a37591a4a15461a38193a563a163a7537153b982756254a16391a961a361a931973176313160a23071b9b2976185a37591a4a1548193a563a163a063a753715361537562605254a1a361a04197317631316071b950b8b5a8a9b7))).map Grid.toRows)
private def box30492_2_gram3_run64 : Option (Grid 12) := box30492_2_gram3_run64Rows.map Grid.ofRows
private theorem box30492_2_gram3_run64_eq : (box30492_2_gram3_run32.bind (run row30492Orientation.signs 32 0x9761973176212130312071b921b93298b29792a631a66185a37591a4a15461a38193a563a163a7537153b982756254a16391a961a361a931973176313160a23071b9b2976185a37591a4a1548193a563a163a063a753715361537562605254a1a361a04197317631316071b950b8b5a8a9b7)) = box30492_2_gram3_run64 := by decide +kernel

private def box30492_2_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_2_gram3_run64.bind (run row30492Orientation.signs 25 0x9761973176212130312071b921b93298b29792a631a66185a37591a4a15461a38193a563a163a7537153b982756254a16391))).map Grid.toRows)
private def box30492_2_gram3_run96 : Option (Grid 12) := box30492_2_gram3_run96Rows.map Grid.ofRows
private theorem box30492_2_gram3_run96_eq : (box30492_2_gram3_run64.bind (run row30492Orientation.signs 25 0x9761973176212130312071b921b93298b29792a631a66185a37591a4a15461a38193a563a163a7537153b982756254a16391)) = box30492_2_gram3_run96 := by decide +kernel

private theorem box30492_2_gram3_run : box30492_2_gram1_right.bind (run row30492Orientation.signs 121 0x9761973176212130312071b921b93298b29792a631a66185a37591a4a15461a38193a563a163a7537153b982756254a16391a961a361a931973176313160a23071b9b2976185a37591a4a1548193a563a163a063a753715361537562605254a1a361a04197317631316071b950b8b5a8a9b7a896a37591a4a563a1635063a75371536153b982a082a072a86275626052a3617631316050b8b5a8a9b7b297a2b6a375a1545063a753765371536153b9825482b0824082b562a361428031604210a3b8b3985398b297a386b16361532153b982b6829582a86270324031316021306398539832989586a28642858265a1848160) = box30492_2_gram3_run96 :=
  run_from_eq row30492Orientation.signs 32 89 0x9761973176212130312071b921b93298b29792a631a66185a37591a4a15461a38193a563a163a7537153b982756254a16391a961a361a931973176313160a23071b9b2976185a37591a4a1548193a563a163a063a753715361537562605254a1a361a04197317631316071b950b8b5a8a9b7a896a37591a4a563a1635063a75371536153b982a082a072a86275626052a3617631316050b8b5a8a9b7b297a2b6a375a1545063a753765371536153b9825482b0824082b562a361428031604210a3b8b3985398b297a386b16361532153b982b6829582a86270324031316021306398539832989586a28642858265a1848160 box30492_2_gram3_run0_eq (run_from_eq row30492Orientation.signs 32 57 0x9761973176212130312071b921b93298b29792a631a66185a37591a4a15461a38193a563a163a7537153b982756254a16391a961a361a931973176313160a23071b9b2976185a37591a4a1548193a563a163a063a753715361537562605254a1a361a04197317631316071b950b8b5a8a9b7a896a37591a4a563a1635063a75371536153b982a082a072a86275626052a3617631316050b8b5a8a9b7b297a2b6a375a1545063a753765371536153b9825482 box30492_2_gram3_run32_eq (run_from_eq row30492Orientation.signs 32 25 0x9761973176212130312071b921b93298b29792a631a66185a37591a4a15461a38193a563a163a7537153b982756254a16391a961a361a931973176313160a23071b9b2976185a37591a4a1548193a563a163a063a753715361537562605254a1a361a04197317631316071b950b8b5a8a9b7 box30492_2_gram3_run64_eq (box30492_2_gram3_run96_eq)))

def box30492_2_gram3 : Tree 12 := .close 121 0x9761973176212130312071b921b93298b29792a631a66185a37591a4a15461a38193a563a163a7537153b982756254a16391a961a361a931973176313160a23071b9b2976185a37591a4a1548193a563a163a063a753715361537562605254a1a361a04197317631316071b950b8b5a8a9b7a896a37591a4a563a1635063a75371536153b982a082a072a86275626052a3617631316050b8b5a8a9b7b297a2b6a375a1545063a753765371536153b9825482b0824082b562a361428031604210a3b8b3985398b297a386b16361532153b982b6829582a86270324031316021306398539832989586a28642858265a1848160
private theorem box30492_2_gram3_checked : box30492_2_gram3.checkToFrom row30492Orientation.signs (fun _ => false) box30492_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box30492_2_gram3_run (by decide +kernel)

def box30492_2_gram1 : Tree 12 := .split 2 0xa2b6b682 6 8 (-164699247287208) box30492_2_gram2 box30492_2_gram3
private theorem box30492_2_gram1_checked : box30492_2_gram1.checkToFrom row30492Orientation.signs (fun _ => false) box30492_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box30492_2_gram1_run box30492_2_gram1_left_eq box30492_2_gram1_right_eq box30492_2_gram2_checked box30492_2_gram3_checked

private def box30492_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_2_gram0_right.bind (run row30492Orientation.signs 12 0x428682658691428042102186408664858163869164808160))).map Grid.toRows)
private def box30492_2_gram4_run0 : Option (Grid 12) := box30492_2_gram4_run0Rows.map Grid.ofRows
private theorem box30492_2_gram4_run0_eq : (box30492_2_gram0_right.bind (run row30492Orientation.signs 12 0x428682658691428042102186408664858163869164808160)) = box30492_2_gram4_run0 := by decide +kernel

private theorem box30492_2_gram4_run : box30492_2_gram0_right.bind (run row30492Orientation.signs 12 0x428682658691428042102186408664858163869164808160) = box30492_2_gram4_run0 :=
  box30492_2_gram4_run0_eq

private def box30492_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30492Orientation.signs box30492_2_gram4_run0 0 0 6 8 (-86312990532981) false).map Grid.toRows)
private def box30492_2_gram4_left : Option (Grid 12) := box30492_2_gram4_leftRows.map Grid.ofRows
private theorem box30492_2_gram4_left_eq : splitChild? row30492Orientation.signs box30492_2_gram4_run0 0 0 6 8 (-86312990532981) false = box30492_2_gram4_left := by decide +kernel

private def box30492_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30492Orientation.signs box30492_2_gram4_run0 0 0 6 8 (-86312990532981) true).map Grid.toRows)
private def box30492_2_gram4_right : Option (Grid 12) := box30492_2_gram4_rightRows.map Grid.ofRows
private theorem box30492_2_gram4_right_eq : splitChild? row30492Orientation.signs box30492_2_gram4_run0 0 0 6 8 (-86312990532981) true = box30492_2_gram4_right := by decide +kernel

private def box30492_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_2_gram4_left.bind (run row30492Orientation.signs 32 0x84baa863b482a361845142803160a375a1548163a75361536082a39184513160a3b8b398b2975496a3869185a184a964a954a854a154816380636153b982648254826082428031606398539895864286826560824082))).map Grid.toRows)
private def box30492_2_gram5_run0 : Option (Grid 12) := box30492_2_gram5_run0Rows.map Grid.ofRows
private theorem box30492_2_gram5_run0_eq : (box30492_2_gram4_left.bind (run row30492Orientation.signs 32 0x84baa863b482a361845142803160a375a1548163a75361536082a39184513160a3b8b398b2975496a3869185a184a964a954a854a154816380636153b982648254826082428031606398539895864286826560824082)) = box30492_2_gram5_run0 := by decide +kernel

private def box30492_2_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_2_gram5_run0.bind (run row30492Orientation.signs 11 0x84baa863b482a361845142803160a375a1548163a753))).map Grid.toRows)
private def box30492_2_gram5_run32 : Option (Grid 12) := box30492_2_gram5_run32Rows.map Grid.ofRows
private theorem box30492_2_gram5_run32_eq : (box30492_2_gram5_run0.bind (run row30492Orientation.signs 11 0x84baa863b482a361845142803160a375a1548163a753)) = box30492_2_gram5_run32 := by decide +kernel

private theorem box30492_2_gram5_run : box30492_2_gram4_left.bind (run row30492Orientation.signs 43 0x84baa863b482a361845142803160a375a1548163a75361536082a39184513160a3b8b398b2975496a3869185a184a964a954a854a154816380636153b982648254826082428031606398539895864286826560824082) = box30492_2_gram5_run32 :=
  run_from_eq row30492Orientation.signs 32 11 0x84baa863b482a361845142803160a375a1548163a75361536082a39184513160a3b8b398b2975496a3869185a184a964a954a854a154816380636153b982648254826082428031606398539895864286826560824082 box30492_2_gram5_run0_eq (box30492_2_gram5_run32_eq)

def box30492_2_gram5 : Tree 12 := .close 43 0x84baa863b482a361845142803160a375a1548163a75361536082a39184513160a3b8b398b2975496a3869185a184a964a954a854a154816380636153b982648254826082428031606398539895864286826560824082
private theorem box30492_2_gram5_checked : box30492_2_gram5.checkToFrom row30492Orientation.signs (fun _ => false) box30492_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box30492_2_gram5_run (by decide +kernel)

private def box30492_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_2_gram4_right.bind (run row30492Orientation.signs 7 0x8420428664858265865480636482))).map Grid.toRows)
private def box30492_2_gram6_run0 : Option (Grid 12) := box30492_2_gram6_run0Rows.map Grid.ofRows
private theorem box30492_2_gram6_run0_eq : (box30492_2_gram4_right.bind (run row30492Orientation.signs 7 0x8420428664858265865480636482)) = box30492_2_gram6_run0 := by decide +kernel

private theorem box30492_2_gram6_run : box30492_2_gram4_right.bind (run row30492Orientation.signs 7 0x8420428664858265865480636482) = box30492_2_gram6_run0 :=
  box30492_2_gram6_run0_eq

def box30492_2_gram6 : Tree 12 := .close 7 0x8420428664858265865480636482
private theorem box30492_2_gram6_checked : box30492_2_gram6.checkToFrom row30492Orientation.signs (fun _ => false) box30492_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box30492_2_gram6_run (by decide +kernel)

def box30492_2_gram4 : Tree 12 := .split 12 0x428682658691428042102186408664858163869164808160 6 8 (-86312990532981) box30492_2_gram5 box30492_2_gram6
private theorem box30492_2_gram4_checked : box30492_2_gram4.checkToFrom row30492Orientation.signs (fun _ => false) box30492_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box30492_2_gram4_run box30492_2_gram4_left_eq box30492_2_gram4_right_eq box30492_2_gram5_checked box30492_2_gram6_checked

def box30492_2_gram0 : Tree 12 := .split 12 0xb5a8b184a854a15454a8a854b0727130b297548181603160 6 8 (-124132867808171) box30492_2_gram1 box30492_2_gram4
private theorem box30492_2_gram0_checked : box30492_2_gram0.checkToFrom row30492Orientation.signs (fun _ => false) box30492_2_start = true :=
  Tree.checkToFrom_split_eq box30492_2_gram0_run box30492_2_gram0_left_eq box30492_2_gram0_right_eq box30492_2_gram1_checked box30492_2_gram4_checked

def box30492_2 : CoherenceTree 12 := .box box30492_2_gram0

theorem box30492_2_checked : box30492_2.withAngles row30492Pattern row30492Orientation.signs row30492Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30492Pattern) (s := row30492Orientation.signs) (cuts := row30492Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box30492_2_gram0)
    box30492_2_start_eq box30492_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
