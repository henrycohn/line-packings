module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box14.Bounds

/-! # Gram checks for row 27689 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27689_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram56_right.bind (run row27689Orientation.signs 2 0xa0877031))).map Grid.toRows)
private def box27689_14_gram76_run0 : Option (Grid 12) := box27689_14_gram76_run0Rows.map Grid.ofRows
private theorem box27689_14_gram76_run0_eq : (box27689_14_gram56_right.bind (run row27689Orientation.signs 2 0xa0877031)) = box27689_14_gram76_run0 := by decide +kernel

private theorem box27689_14_gram76_run : box27689_14_gram56_right.bind (run row27689Orientation.signs 2 0xa0877031) = box27689_14_gram76_run0 :=
  box27689_14_gram76_run0_eq

private def box27689_14_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram76_run0 0 0 3 7 (65832250626642) false).map Grid.toRows)
private def box27689_14_gram76_left : Option (Grid 12) := box27689_14_gram76_leftRows.map Grid.ofRows
private theorem box27689_14_gram76_left_eq : splitChild? row27689Orientation.signs box27689_14_gram76_run0 0 0 3 7 (65832250626642) false = box27689_14_gram76_left := by decide +kernel

private def box27689_14_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram76_run0 0 0 3 7 (65832250626642) true).map Grid.toRows)
private def box27689_14_gram76_right : Option (Grid 12) := box27689_14_gram76_rightRows.map Grid.ofRows
private theorem box27689_14_gram76_right_eq : splitChild? row27689Orientation.signs box27689_14_gram76_run0 0 0 3 7 (65832250626642) true = box27689_14_gram76_right := by decide +kernel

private def box27689_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram76_left.bind (run row27689Orientation.signs 25 0x75a3a27332a061a5a273a6536352537132a0a273527332a075a3a2736372537132a075a3a273a173a073b387a38770313270))).map Grid.toRows)
private def box27689_14_gram77_run0 : Option (Grid 12) := box27689_14_gram77_run0Rows.map Grid.ofRows
private theorem box27689_14_gram77_run0_eq : (box27689_14_gram76_left.bind (run row27689Orientation.signs 25 0x75a3a27332a061a5a273a6536352537132a0a273527332a075a3a2736372537132a075a3a273a173a073b387a38770313270)) = box27689_14_gram77_run0 := by decide +kernel

private theorem box27689_14_gram77_run : box27689_14_gram76_left.bind (run row27689Orientation.signs 25 0x75a3a27332a061a5a273a6536352537132a0a273527332a075a3a2736372537132a075a3a273a173a073b387a38770313270) = box27689_14_gram77_run0 :=
  box27689_14_gram77_run0_eq

private def box27689_14_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram77_run0 0 0 1 7 (-39591092521221) false).map Grid.toRows)
private def box27689_14_gram77_left : Option (Grid 12) := box27689_14_gram77_leftRows.map Grid.ofRows
private theorem box27689_14_gram77_left_eq : splitChild? row27689Orientation.signs box27689_14_gram77_run0 0 0 1 7 (-39591092521221) false = box27689_14_gram77_left := by decide +kernel

private def box27689_14_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram77_run0 0 0 1 7 (-39591092521221) true).map Grid.toRows)
private def box27689_14_gram77_right : Option (Grid 12) := box27689_14_gram77_rightRows.map Grid.ofRows
private theorem box27689_14_gram77_right_eq : splitChild? row27689Orientation.signs box27689_14_gram77_run0 0 0 1 7 (-39591092521221) true = box27689_14_gram77_right := by decide +kernel

private def box27689_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram77_left.bind (run row27689Orientation.signs 19 0x32a06175a2732173a0737051762132a0617575a3a27321735073537132a075a3a07353717031))).map Grid.toRows)
private def box27689_14_gram78_run0 : Option (Grid 12) := box27689_14_gram78_run0Rows.map Grid.ofRows
private theorem box27689_14_gram78_run0_eq : (box27689_14_gram77_left.bind (run row27689Orientation.signs 19 0x32a06175a2732173a0737051762132a0617575a3a27321735073537132a075a3a07353717031)) = box27689_14_gram78_run0 := by decide +kernel

private theorem box27689_14_gram78_run : box27689_14_gram77_left.bind (run row27689Orientation.signs 19 0x32a06175a2732173a0737051762132a0617575a3a27321735073537132a075a3a07353717031) = box27689_14_gram78_run0 :=
  box27689_14_gram78_run0_eq

private def box27689_14_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram78_run0 0 0 3 7 (60313128660647) false).map Grid.toRows)
private def box27689_14_gram78_left : Option (Grid 12) := box27689_14_gram78_leftRows.map Grid.ofRows
private theorem box27689_14_gram78_left_eq : splitChild? row27689Orientation.signs box27689_14_gram78_run0 0 0 3 7 (60313128660647) false = box27689_14_gram78_left := by decide +kernel

private def box27689_14_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram78_run0 0 0 3 7 (60313128660647) true).map Grid.toRows)
private def box27689_14_gram78_right : Option (Grid 12) := box27689_14_gram78_rightRows.map Grid.ofRows
private theorem box27689_14_gram78_right_eq : splitChild? row27689Orientation.signs box27689_14_gram78_run0 0 0 3 7 (60313128660647) true = box27689_14_gram78_right := by decide +kernel

private def box27689_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram78_left.bind (run row27689Orientation.signs 15 0x5372537152b675a3b573b27332a0b387a38775a3a2735273a07353717031))).map Grid.toRows)
private def box27689_14_gram79_run0 : Option (Grid 12) := box27689_14_gram79_run0Rows.map Grid.ofRows
private theorem box27689_14_gram79_run0_eq : (box27689_14_gram78_left.bind (run row27689Orientation.signs 15 0x5372537152b675a3b573b27332a0b387a38775a3a2735273a07353717031)) = box27689_14_gram79_run0 := by decide +kernel

private theorem box27689_14_gram79_run : box27689_14_gram78_left.bind (run row27689Orientation.signs 15 0x5372537152b675a3b573b27332a0b387a38775a3a2735273a07353717031) = box27689_14_gram79_run0 :=
  box27689_14_gram79_run0_eq

def box27689_14_gram79 : Tree 12 := .close 15 0x5372537152b675a3b573b27332a0b387a38775a3a2735273a07353717031
private theorem box27689_14_gram79_checked : box27689_14_gram79.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram78_left = true :=
  Tree.checkToFrom_close_eq box27689_14_gram79_run (by decide +kernel)

private def box27689_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram78_right.bind (run row27689Orientation.signs 32 0xb576b785768575a3b573857385a253a2b5627652753286b18571b3715371b2618621762132a0b2a852b6b176617575a352a3ba73b573b273a2738273b1732173a0735371762132a0b387a387617575a3a27381732173a073537170317621))).map Grid.toRows)
private def box27689_14_gram80_run0 : Option (Grid 12) := box27689_14_gram80_run0Rows.map Grid.ofRows
private theorem box27689_14_gram80_run0_eq : (box27689_14_gram78_right.bind (run row27689Orientation.signs 32 0xb576b785768575a3b573857385a253a2b5627652753286b18571b3715371b2618621762132a0b2a852b6b176617575a352a3ba73b573b273a2738273b1732173a0735371762132a0b387a387617575a3a27381732173a073537170317621)) = box27689_14_gram80_run0 := by decide +kernel

private def box27689_14_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram80_run0.bind (run row27689Orientation.signs 15 0xb576b785768575a3b573857385a253a2b5627652753286b18571b3715371))).map Grid.toRows)
private def box27689_14_gram80_run32 : Option (Grid 12) := box27689_14_gram80_run32Rows.map Grid.ofRows
private theorem box27689_14_gram80_run32_eq : (box27689_14_gram80_run0.bind (run row27689Orientation.signs 15 0xb576b785768575a3b573857385a253a2b5627652753286b18571b3715371)) = box27689_14_gram80_run32 := by decide +kernel

private theorem box27689_14_gram80_run : box27689_14_gram78_right.bind (run row27689Orientation.signs 47 0xb576b785768575a3b573857385a253a2b5627652753286b18571b3715371b2618621762132a0b2a852b6b176617575a352a3ba73b573b273a2738273b1732173a0735371762132a0b387a387617575a3a27381732173a073537170317621) = box27689_14_gram80_run32 :=
  run_from_eq row27689Orientation.signs 32 15 0xb576b785768575a3b573857385a253a2b5627652753286b18571b3715371b2618621762132a0b2a852b6b176617575a352a3ba73b573b273a2738273b1732173a0735371762132a0b387a387617575a3a27381732173a073537170317621 box27689_14_gram80_run0_eq (box27689_14_gram80_run32_eq)

def box27689_14_gram80 : Tree 12 := .close 47 0xb576b785768575a3b573857385a253a2b5627652753286b18571b3715371b2618621762132a0b2a852b6b176617575a352a3ba73b573b273a2738273b1732173a0735371762132a0b387a387617575a3a27381732173a073537170317621
private theorem box27689_14_gram80_checked : box27689_14_gram80.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram78_right = true :=
  Tree.checkToFrom_close_eq box27689_14_gram80_run (by decide +kernel)

def box27689_14_gram78 : Tree 12 := .split 19 0x32a06175a2732173a0737051762132a0617575a3a27321735073537132a075a3a07353717031 3 7 (60313128660647) box27689_14_gram79 box27689_14_gram80
private theorem box27689_14_gram78_checked : box27689_14_gram78.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram77_left = true :=
  Tree.checkToFrom_split_eq box27689_14_gram78_run box27689_14_gram78_left_eq box27689_14_gram78_right_eq box27689_14_gram79_checked box27689_14_gram80_checked

private def box27689_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram77_right.bind (run row27689Orientation.signs 32 0x75325321321021b881a752b68275b175a1752175b26575a3b5738573b2735273b173217385a253a2b562a3527532537132a052b6b26575a3b5738573b273a27382735273b781b571b371537132a0b17475a3b1738173a07353717031))).map Grid.toRows)
private def box27689_14_gram81_run0 : Option (Grid 12) := box27689_14_gram81_run0Rows.map Grid.ofRows
private theorem box27689_14_gram81_run0_eq : (box27689_14_gram77_right.bind (run row27689Orientation.signs 32 0x75325321321021b881a752b68275b175a1752175b26575a3b5738573b2735273b173217385a253a2b562a3527532537132a052b6b26575a3b5738573b273a27382735273b781b571b371537132a0b17475a3b1738173a07353717031)) = box27689_14_gram81_run0 := by decide +kernel

private def box27689_14_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram81_run0.bind (run row27689Orientation.signs 14 0x75325321321021b881a752b68275b175a1752175b26575a3b5738573))).map Grid.toRows)
private def box27689_14_gram81_run32 : Option (Grid 12) := box27689_14_gram81_run32Rows.map Grid.ofRows
private theorem box27689_14_gram81_run32_eq : (box27689_14_gram81_run0.bind (run row27689Orientation.signs 14 0x75325321321021b881a752b68275b175a1752175b26575a3b5738573)) = box27689_14_gram81_run32 := by decide +kernel

private theorem box27689_14_gram81_run : box27689_14_gram77_right.bind (run row27689Orientation.signs 46 0x75325321321021b881a752b68275b175a1752175b26575a3b5738573b2735273b173217385a253a2b562a3527532537132a052b6b26575a3b5738573b273a27382735273b781b571b371537132a0b17475a3b1738173a07353717031) = box27689_14_gram81_run32 :=
  run_from_eq row27689Orientation.signs 32 14 0x75325321321021b881a752b68275b175a1752175b26575a3b5738573b2735273b173217385a253a2b562a3527532537132a052b6b26575a3b5738573b273a27382735273b781b571b371537132a0b17475a3b1738173a07353717031 box27689_14_gram81_run0_eq (box27689_14_gram81_run32_eq)

def box27689_14_gram81 : Tree 12 := .close 46 0x75325321321021b881a752b68275b175a1752175b26575a3b5738573b2735273b173217385a253a2b562a3527532537132a052b6b26575a3b5738573b273a27382735273b781b571b371537132a0b17475a3b1738173a07353717031
private theorem box27689_14_gram81_checked : box27689_14_gram81.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram77_right = true :=
  Tree.checkToFrom_close_eq box27689_14_gram81_run (by decide +kernel)

def box27689_14_gram77 : Tree 12 := .split 25 0x75a3a27332a061a5a273a6536352537132a0a273527332a075a3a2736372537132a075a3a273a173a073b387a38770313270 1 7 (-39591092521221) box27689_14_gram78 box27689_14_gram81
private theorem box27689_14_gram77_checked : box27689_14_gram77.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram76_left = true :=
  Tree.checkToFrom_split_eq box27689_14_gram77_run box27689_14_gram77_left_eq box27689_14_gram77_right_eq box27689_14_gram78_checked box27689_14_gram81_checked

private def box27689_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram76_right.bind (run row27689Orientation.signs 13 0x527332a075a3a2736372537132a075a3a273a073a38770313270))).map Grid.toRows)
private def box27689_14_gram82_run0 : Option (Grid 12) := box27689_14_gram82_run0Rows.map Grid.ofRows
private theorem box27689_14_gram82_run0_eq : (box27689_14_gram76_right.bind (run row27689Orientation.signs 13 0x527332a075a3a2736372537132a075a3a273a073a38770313270)) = box27689_14_gram82_run0 := by decide +kernel

private theorem box27689_14_gram82_run : box27689_14_gram76_right.bind (run row27689Orientation.signs 13 0x527332a075a3a2736372537132a075a3a273a073a38770313270) = box27689_14_gram82_run0 :=
  box27689_14_gram82_run0_eq

private def box27689_14_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram82_run0 0 0 1 7 (-39591092521221) false).map Grid.toRows)
private def box27689_14_gram82_left : Option (Grid 12) := box27689_14_gram82_leftRows.map Grid.ofRows
private theorem box27689_14_gram82_left_eq : splitChild? row27689Orientation.signs box27689_14_gram82_run0 0 0 1 7 (-39591092521221) false = box27689_14_gram82_left := by decide +kernel

private def box27689_14_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram82_run0 0 0 1 7 (-39591092521221) true).map Grid.toRows)
private def box27689_14_gram82_right : Option (Grid 12) := box27689_14_gram82_rightRows.map Grid.ofRows
private theorem box27689_14_gram82_right_eq : splitChild? row27689Orientation.signs box27689_14_gram82_run0 0 0 1 7 (-39591092521221) true = box27689_14_gram82_right := by decide +kernel

private def box27689_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram82_left.bind (run row27689Orientation.signs 21 0x762132a06175a2732173762132a061757621617575a3a2732173537132a075a36173a073635253717031))).map Grid.toRows)
private def box27689_14_gram83_run0 : Option (Grid 12) := box27689_14_gram83_run0Rows.map Grid.ofRows
private theorem box27689_14_gram83_run0_eq : (box27689_14_gram82_left.bind (run row27689Orientation.signs 21 0x762132a06175a2732173762132a061757621617575a3a2732173537132a075a36173a073635253717031)) = box27689_14_gram83_run0 := by decide +kernel

private theorem box27689_14_gram83_run : box27689_14_gram82_left.bind (run row27689Orientation.signs 21 0x762132a06175a2732173762132a061757621617575a3a2732173537132a075a36173a073635253717031) = box27689_14_gram83_run0 :=
  box27689_14_gram83_run0_eq

private def box27689_14_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram83_run0 0 0 3 7 (71351372592637) false).map Grid.toRows)
private def box27689_14_gram83_left : Option (Grid 12) := box27689_14_gram83_leftRows.map Grid.ofRows
private theorem box27689_14_gram83_left_eq : splitChild? row27689Orientation.signs box27689_14_gram83_run0 0 0 3 7 (71351372592637) false = box27689_14_gram83_left := by decide +kernel

private def box27689_14_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram83_run0 0 0 3 7 (71351372592637) true).map Grid.toRows)
private def box27689_14_gram83_right : Option (Grid 12) := box27689_14_gram83_rightRows.map Grid.ofRows
private theorem box27689_14_gram83_right_eq : splitChild? row27689Orientation.signs box27689_14_gram83_run0 0 0 3 7 (71351372592637) true = box27689_14_gram83_right := by decide +kernel

private def box27689_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram83_left.bind (run row27689Orientation.signs 32 0x70b6b07676b5b76575a3b0836083b5738073b3726072b562763286b176b1b78163715371b261705150318621762132a063b8b2a852b6b176617575a352a3ba73b573b273a2738273b1732173a073507386b176b153718621762132a0b387a387b176617575a3a2738273b17381732173a07353717031))).map Grid.toRows)
private def box27689_14_gram84_run0 : Option (Grid 12) := box27689_14_gram84_run0Rows.map Grid.ofRows
private theorem box27689_14_gram84_run0_eq : (box27689_14_gram83_left.bind (run row27689Orientation.signs 32 0x70b6b07676b5b76575a3b0836083b5738073b3726072b562763286b176b1b78163715371b261705150318621762132a063b8b2a852b6b176617575a352a3ba73b573b273a2738273b1732173a073507386b176b153718621762132a0b387a387b176617575a3a2738273b17381732173a07353717031)) = box27689_14_gram84_run0 := by decide +kernel

private def box27689_14_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram84_run0.bind (run row27689Orientation.signs 27 0x70b6b07676b5b76575a3b0836083b5738073b3726072b562763286b176b1b78163715371b261705150318621762132a063b8b2a852b6))).map Grid.toRows)
private def box27689_14_gram84_run32 : Option (Grid 12) := box27689_14_gram84_run32Rows.map Grid.ofRows
private theorem box27689_14_gram84_run32_eq : (box27689_14_gram84_run0.bind (run row27689Orientation.signs 27 0x70b6b07676b5b76575a3b0836083b5738073b3726072b562763286b176b1b78163715371b261705150318621762132a063b8b2a852b6)) = box27689_14_gram84_run32 := by decide +kernel

private theorem box27689_14_gram84_run : box27689_14_gram83_left.bind (run row27689Orientation.signs 59 0x70b6b07676b5b76575a3b0836083b5738073b3726072b562763286b176b1b78163715371b261705150318621762132a063b8b2a852b6b176617575a352a3ba73b573b273a2738273b1732173a073507386b176b153718621762132a0b387a387b176617575a3a2738273b17381732173a07353717031) = box27689_14_gram84_run32 :=
  run_from_eq row27689Orientation.signs 32 27 0x70b6b07676b5b76575a3b0836083b5738073b3726072b562763286b176b1b78163715371b261705150318621762132a063b8b2a852b6b176617575a352a3ba73b573b273a2738273b1732173a073507386b176b153718621762132a0b387a387b176617575a3a2738273b17381732173a07353717031 box27689_14_gram84_run0_eq (box27689_14_gram84_run32_eq)

def box27689_14_gram84 : Tree 12 := .close 59 0x70b6b07676b5b76575a3b0836083b5738073b3726072b562763286b176b1b78163715371b261705150318621762132a063b8b2a852b6b176617575a352a3ba73b573b273a2738273b1732173a073507386b176b153718621762132a0b387a387b176617575a3a2738273b17381732173a07353717031
private theorem box27689_14_gram84_checked : box27689_14_gram84.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram83_left = true :=
  Tree.checkToFrom_close_eq box27689_14_gram84_run (by decide +kernel)

private def box27689_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram83_right.bind (run row27689Orientation.signs 23 0x65727562765276b1b78152b6b576b176617575a352a3b5737621b2a8a387617575a3ba738273b173817321735371))).map Grid.toRows)
private def box27689_14_gram85_run0 : Option (Grid 12) := box27689_14_gram85_run0Rows.map Grid.ofRows
private theorem box27689_14_gram85_run0_eq : (box27689_14_gram83_right.bind (run row27689Orientation.signs 23 0x65727562765276b1b78152b6b576b176617575a352a3b5737621b2a8a387617575a3ba738273b173817321735371)) = box27689_14_gram85_run0 := by decide +kernel

private theorem box27689_14_gram85_run : box27689_14_gram83_right.bind (run row27689Orientation.signs 23 0x65727562765276b1b78152b6b576b176617575a352a3b5737621b2a8a387617575a3ba738273b173817321735371) = box27689_14_gram85_run0 :=
  box27689_14_gram85_run0_eq

def box27689_14_gram85 : Tree 12 := .close 23 0x65727562765276b1b78152b6b576b176617575a352a3b5737621b2a8a387617575a3ba738273b173817321735371
private theorem box27689_14_gram85_checked : box27689_14_gram85.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram83_right = true :=
  Tree.checkToFrom_close_eq box27689_14_gram85_run (by decide +kernel)

def box27689_14_gram83 : Tree 12 := .split 21 0x762132a06175a2732173762132a061757621617575a3a2732173537132a075a36173a073635253717031 3 7 (71351372592637) box27689_14_gram84 box27689_14_gram85
private theorem box27689_14_gram83_checked : box27689_14_gram83.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram82_left = true :=
  Tree.checkToFrom_split_eq box27689_14_gram83_run box27689_14_gram83_left_eq box27689_14_gram83_right_eq box27689_14_gram84_checked box27689_14_gram85_checked

private def box27689_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram82_right.bind (run row27689Orientation.signs 15 0x52b6b573b2735273b781b571b37132a0b17475a3b1738173a07353717031))).map Grid.toRows)
private def box27689_14_gram86_run0 : Option (Grid 12) := box27689_14_gram86_run0Rows.map Grid.ofRows
private theorem box27689_14_gram86_run0_eq : (box27689_14_gram82_right.bind (run row27689Orientation.signs 15 0x52b6b573b2735273b781b571b37132a0b17475a3b1738173a07353717031)) = box27689_14_gram86_run0 := by decide +kernel

private theorem box27689_14_gram86_run : box27689_14_gram82_right.bind (run row27689Orientation.signs 15 0x52b6b573b2735273b781b571b37132a0b17475a3b1738173a07353717031) = box27689_14_gram86_run0 :=
  box27689_14_gram86_run0_eq

def box27689_14_gram86 : Tree 12 := .close 15 0x52b6b573b2735273b781b571b37132a0b17475a3b1738173a07353717031
private theorem box27689_14_gram86_checked : box27689_14_gram86.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram82_right = true :=
  Tree.checkToFrom_close_eq box27689_14_gram86_run (by decide +kernel)

def box27689_14_gram82 : Tree 12 := .split 13 0x527332a075a3a2736372537132a075a3a273a073a38770313270 1 7 (-39591092521221) box27689_14_gram83 box27689_14_gram86
private theorem box27689_14_gram82_checked : box27689_14_gram82.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram76_right = true :=
  Tree.checkToFrom_split_eq box27689_14_gram82_run box27689_14_gram82_left_eq box27689_14_gram82_right_eq box27689_14_gram83_checked box27689_14_gram86_checked

def box27689_14_gram76 : Tree 12 := .split 2 0xa0877031 3 7 (65832250626642) box27689_14_gram77 box27689_14_gram82
theorem box27689_14_gram76_checked : box27689_14_gram76.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram56_right = true :=
  Tree.checkToFrom_split_eq box27689_14_gram76_run box27689_14_gram76_left_eq box27689_14_gram76_right_eq box27689_14_gram77_checked box27689_14_gram82_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
