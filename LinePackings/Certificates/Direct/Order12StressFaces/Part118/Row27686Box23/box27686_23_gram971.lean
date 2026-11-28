module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram965_right.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
private def box27686_23_gram971_run0 : Option (Grid 12) := box27686_23_gram971_run0Rows.map Grid.ofRows
private theorem box27686_23_gram971_run0_eq : (box27686_23_gram965_right.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_23_gram971_run0 := by decide +kernel

private theorem box27686_23_gram971_run : box27686_23_gram965_right.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_23_gram971_run0 :=
  box27686_23_gram971_run0_eq

private def box27686_23_gram971_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram971_run0 0 0 3 7 (30678468893283) false).map Grid.toRows)
private def box27686_23_gram971_left : Option (Grid 12) := box27686_23_gram971_leftRows.map Grid.ofRows
private theorem box27686_23_gram971_left_eq : splitChild? row27686Orientation.signs box27686_23_gram971_run0 0 0 3 7 (30678468893283) false = box27686_23_gram971_left := by decide +kernel

private def box27686_23_gram971_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram971_run0 0 0 3 7 (30678468893283) true).map Grid.toRows)
private def box27686_23_gram971_right : Option (Grid 12) := box27686_23_gram971_rightRows.map Grid.ofRows
private theorem box27686_23_gram971_right_eq : splitChild? row27686Orientation.signs box27686_23_gram971_run0 0 0 3 7 (30678468893283) true = box27686_23_gram971_right := by decide +kernel

private def box27686_23_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram971_left.bind (run row27686Orientation.signs 1 0x3270))).map Grid.toRows)
private def box27686_23_gram972_run0 : Option (Grid 12) := box27686_23_gram972_run0Rows.map Grid.ofRows
private theorem box27686_23_gram972_run0_eq : (box27686_23_gram971_left.bind (run row27686Orientation.signs 1 0x3270)) = box27686_23_gram972_run0 := by decide +kernel

private theorem box27686_23_gram972_run : box27686_23_gram971_left.bind (run row27686Orientation.signs 1 0x3270) = box27686_23_gram972_run0 :=
  box27686_23_gram972_run0_eq

private def box27686_23_gram972_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram972_run0 0 0 1 7 (-60200440474821) false).map Grid.toRows)
private def box27686_23_gram972_left : Option (Grid 12) := box27686_23_gram972_leftRows.map Grid.ofRows
private theorem box27686_23_gram972_left_eq : splitChild? row27686Orientation.signs box27686_23_gram972_run0 0 0 1 7 (-60200440474821) false = box27686_23_gram972_left := by decide +kernel

private def box27686_23_gram972_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram972_run0 0 0 1 7 (-60200440474821) true).map Grid.toRows)
private def box27686_23_gram972_right : Option (Grid 12) := box27686_23_gram972_rightRows.map Grid.ofRows
private theorem box27686_23_gram972_right_eq : splitChild? row27686Orientation.signs box27686_23_gram972_run0 0 0 1 7 (-60200440474821) true = box27686_23_gram972_right := by decide +kernel

private def box27686_23_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram972_left.bind (run row27686Orientation.signs 32 0xb398b1988471903198409173817321738073615287a180918471874190313210b184917497838273527391738173217387a1847187413210b19397838173217387a1847187413210b398b794917497838173217387a187419840321081732173807387a184718741817387a1874132108173217387a187413210817321738471874132108493984087a38493847381732173807387a198715371a3419731403187a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_23_gram973_run0 : Option (Grid 12) := box27686_23_gram973_run0Rows.map Grid.ofRows
private theorem box27686_23_gram973_run0_eq : (box27686_23_gram972_left.bind (run row27686Orientation.signs 32 0xb398b1988471903198409173817321738073615287a180918471874190313210b184917497838273527391738173217387a1847187413210b19397838173217387a1847187413210b398b794917497838173217387a187419840321081732173807387a184718741817387a1874132108173217387a187413210817321738471874132108493984087a38493847381732173807387a198715371a3419731403187a3914375a1a471a37143717031)) = box27686_23_gram973_run0 := by decide +kernel

private def box27686_23_gram973_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram973_run0.bind (run row27686Orientation.signs 32 0xb398b1988471903198409173817321738073615287a180918471874190313210b184917497838273527391738173217387a1847187413210b19397838173217387a1847187413210b398b794917497838173217387a187419840321081732173807387a184718741817387a18741))).map Grid.toRows)
private def box27686_23_gram973_run32 : Option (Grid 12) := box27686_23_gram973_run32Rows.map Grid.ofRows
private theorem box27686_23_gram973_run32_eq : (box27686_23_gram973_run0.bind (run row27686Orientation.signs 32 0xb398b1988471903198409173817321738073615287a180918471874190313210b184917497838273527391738173217387a1847187413210b19397838173217387a1847187413210b398b794917497838173217387a187419840321081732173807387a184718741817387a18741)) = box27686_23_gram973_run32 := by decide +kernel

private def box27686_23_gram973_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram973_run32.bind (run row27686Orientation.signs 23 0xb398b1988471903198409173817321738073615287a180918471874190313210b184917497838273527391738173))).map Grid.toRows)
private def box27686_23_gram973_run64 : Option (Grid 12) := box27686_23_gram973_run64Rows.map Grid.ofRows
private theorem box27686_23_gram973_run64_eq : (box27686_23_gram973_run32.bind (run row27686Orientation.signs 23 0xb398b1988471903198409173817321738073615287a180918471874190313210b184917497838273527391738173)) = box27686_23_gram973_run64 := by decide +kernel

private theorem box27686_23_gram973_run : box27686_23_gram972_left.bind (run row27686Orientation.signs 87 0xb398b1988471903198409173817321738073615287a180918471874190313210b184917497838273527391738173217387a1847187413210b19397838173217387a1847187413210b398b794917497838173217387a187419840321081732173807387a184718741817387a1874132108173217387a187413210817321738471874132108493984087a38493847381732173807387a198715371a3419731403187a3914375a1a471a37143717031) = box27686_23_gram973_run64 :=
  run_from_eq row27686Orientation.signs 32 55 0xb398b1988471903198409173817321738073615287a180918471874190313210b184917497838273527391738173217387a1847187413210b19397838173217387a1847187413210b398b794917497838173217387a187419840321081732173807387a184718741817387a1874132108173217387a187413210817321738471874132108493984087a38493847381732173807387a198715371a3419731403187a3914375a1a471a37143717031 box27686_23_gram973_run0_eq (run_from_eq row27686Orientation.signs 32 23 0xb398b1988471903198409173817321738073615287a180918471874190313210b184917497838273527391738173217387a1847187413210b19397838173217387a1847187413210b398b794917497838173217387a187419840321081732173807387a184718741817387a18741 box27686_23_gram973_run32_eq (box27686_23_gram973_run64_eq))

private def box27686_23_gram973_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram973_run64 0 0 1 10 (105745263104631) false).map Grid.toRows)
private def box27686_23_gram973_left : Option (Grid 12) := box27686_23_gram973_leftRows.map Grid.ofRows
private theorem box27686_23_gram973_left_eq : splitChild? row27686Orientation.signs box27686_23_gram973_run64 0 0 1 10 (105745263104631) false = box27686_23_gram973_left := by decide +kernel

private def box27686_23_gram973_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram973_run64 0 0 1 10 (105745263104631) true).map Grid.toRows)
private def box27686_23_gram973_right : Option (Grid 12) := box27686_23_gram973_rightRows.map Grid.ofRows
private theorem box27686_23_gram973_right_eq : splitChild? row27686Orientation.signs box27686_23_gram973_run64 0 0 1 10 (105745263104631) true = box27686_23_gram973_right := by decide +kernel

private def box27686_23_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram973_left.bind (run row27686Orientation.signs 32 0x21b661a5a695a685b284b18495738573b2738273a6536352b781b481a9719571847153718741973196b8b1989174a983978352738173637287a175a1a37142318621))).map Grid.toRows)
private def box27686_23_gram974_run0 : Option (Grid 12) := box27686_23_gram974_run0Rows.map Grid.ofRows
private theorem box27686_23_gram974_run0_eq : (box27686_23_gram973_left.bind (run row27686Orientation.signs 32 0x21b661a5a695a685b284b18495738573b2738273a6536352b781b481a9719571847153718741973196b8b1989174a983978352738173637287a175a1a37142318621)) = box27686_23_gram974_run0 := by decide +kernel

private def box27686_23_gram974_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram974_run0.bind (run row27686Orientation.signs 1 0x21b6))).map Grid.toRows)
private def box27686_23_gram974_run32 : Option (Grid 12) := box27686_23_gram974_run32Rows.map Grid.ofRows
private theorem box27686_23_gram974_run32_eq : (box27686_23_gram974_run0.bind (run row27686Orientation.signs 1 0x21b6)) = box27686_23_gram974_run32 := by decide +kernel

private theorem box27686_23_gram974_run : box27686_23_gram973_left.bind (run row27686Orientation.signs 33 0x21b661a5a695a685b284b18495738573b2738273a6536352b781b481a9719571847153718741973196b8b1989174a983978352738173637287a175a1a37142318621) = box27686_23_gram974_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x21b661a5a695a685b284b18495738573b2738273a6536352b781b481a9719571847153718741973196b8b1989174a983978352738173637287a175a1a37142318621 box27686_23_gram974_run0_eq (box27686_23_gram974_run32_eq)

def box27686_23_gram974 : Tree 12 := .close 33 0x21b661a5a695a685b284b18495738573b2738273a6536352b781b481a9719571847153718741973196b8b1989174a983978352738173637287a175a1a37142318621
private theorem box27686_23_gram974_checked : box27686_23_gram974.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram973_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram974_run (by decide +kernel)

private def box27686_23_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram973_right.bind (run row27686Orientation.signs 32 0xb562b5a8b2a852b6b2658573b273a27382735273b753ba32b53287a1b781857153718741a3413210b398b198b785b26591749783b5738573b273a27352738173217387a175a1b781a4718741a34198403210))).map Grid.toRows)
private def box27686_23_gram975_run0 : Option (Grid 12) := box27686_23_gram975_run0Rows.map Grid.ofRows
private theorem box27686_23_gram975_run0_eq : (box27686_23_gram973_right.bind (run row27686Orientation.signs 32 0xb562b5a8b2a852b6b2658573b273a27382735273b753ba32b53287a1b781857153718741a3413210b398b198b785b26591749783b5738573b273a27352738173217387a175a1b781a4718741a34198403210)) = box27686_23_gram975_run0 := by decide +kernel

private def box27686_23_gram975_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram975_run0.bind (run row27686Orientation.signs 9 0xb562b5a8b2a852b6b2658573b273a2738273))).map Grid.toRows)
private def box27686_23_gram975_run32 : Option (Grid 12) := box27686_23_gram975_run32Rows.map Grid.ofRows
private theorem box27686_23_gram975_run32_eq : (box27686_23_gram975_run0.bind (run row27686Orientation.signs 9 0xb562b5a8b2a852b6b2658573b273a2738273)) = box27686_23_gram975_run32 := by decide +kernel

private theorem box27686_23_gram975_run : box27686_23_gram973_right.bind (run row27686Orientation.signs 41 0xb562b5a8b2a852b6b2658573b273a27382735273b753ba32b53287a1b781857153718741a3413210b398b198b785b26591749783b5738573b273a27352738173217387a175a1b781a4718741a34198403210) = box27686_23_gram975_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xb562b5a8b2a852b6b2658573b273a27382735273b753ba32b53287a1b781857153718741a3413210b398b198b785b26591749783b5738573b273a27352738173217387a175a1b781a4718741a34198403210 box27686_23_gram975_run0_eq (box27686_23_gram975_run32_eq)

def box27686_23_gram975 : Tree 12 := .close 41 0xb562b5a8b2a852b6b2658573b273a27382735273b753ba32b53287a1b781857153718741a3413210b398b198b785b26591749783b5738573b273a27352738173217387a175a1b781a4718741a34198403210
private theorem box27686_23_gram975_checked : box27686_23_gram975.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram973_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram975_run (by decide +kernel)

def box27686_23_gram973 : Tree 12 := .split 87 0xb398b1988471903198409173817321738073615287a180918471874190313210b184917497838273527391738173217387a1847187413210b19397838173217387a1847187413210b398b794917497838173217387a187419840321081732173807387a184718741817387a1874132108173217387a187413210817321738471874132108493984087a38493847381732173807387a198715371a3419731403187a3914375a1a471a37143717031 1 10 (105745263104631) box27686_23_gram974 box27686_23_gram975
private theorem box27686_23_gram973_checked : box27686_23_gram973.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram972_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram973_run box27686_23_gram973_left_eq box27686_23_gram973_right_eq box27686_23_gram974_checked box27686_23_gram975_checked

private def box27686_23_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram972_right.bind (run row27686Orientation.signs 32 0x61a5a2738273817321738073a653635287a18471321052738173217387a1213032108173217387a1213032108173217387a1213032108173217387a1817387a18493817387a19840213032108493847381732173807387a1817387a1914021309810321081732173807353719731403121306320321087a321739143607287a175a1a371437170312130))).map Grid.toRows)
private def box27686_23_gram976_run0 : Option (Grid 12) := box27686_23_gram976_run0Rows.map Grid.ofRows
private theorem box27686_23_gram976_run0_eq : (box27686_23_gram972_right.bind (run row27686Orientation.signs 32 0x61a5a2738273817321738073a653635287a18471321052738173217387a1213032108173217387a1213032108173217387a1213032108173217387a1817387a18493817387a19840213032108493847381732173807387a1817387a1914021309810321081732173807353719731403121306320321087a321739143607287a175a1a371437170312130)) = box27686_23_gram976_run0 := by decide +kernel

private def box27686_23_gram976_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram976_run0.bind (run row27686Orientation.signs 32 0x61a5a2738273817321738073a653635287a18471321052738173217387a1213032108173217387a1213032108173217387a1213032108173217387a1817387a18493817387a198402130))).map Grid.toRows)
private def box27686_23_gram976_run32 : Option (Grid 12) := box27686_23_gram976_run32Rows.map Grid.ofRows
private theorem box27686_23_gram976_run32_eq : (box27686_23_gram976_run0.bind (run row27686Orientation.signs 32 0x61a5a2738273817321738073a653635287a18471321052738173217387a1213032108173217387a1213032108173217387a1213032108173217387a1817387a18493817387a198402130)) = box27686_23_gram976_run32 := by decide +kernel

private def box27686_23_gram976_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram976_run32.bind (run row27686Orientation.signs 5 0x61a5a273827381732173))).map Grid.toRows)
private def box27686_23_gram976_run64 : Option (Grid 12) := box27686_23_gram976_run64Rows.map Grid.ofRows
private theorem box27686_23_gram976_run64_eq : (box27686_23_gram976_run32.bind (run row27686Orientation.signs 5 0x61a5a273827381732173)) = box27686_23_gram976_run64 := by decide +kernel

private theorem box27686_23_gram976_run : box27686_23_gram972_right.bind (run row27686Orientation.signs 69 0x61a5a2738273817321738073a653635287a18471321052738173217387a1213032108173217387a1213032108173217387a1213032108173217387a1817387a18493817387a19840213032108493847381732173807387a1817387a1914021309810321081732173807353719731403121306320321087a321739143607287a175a1a371437170312130) = box27686_23_gram976_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x61a5a2738273817321738073a653635287a18471321052738173217387a1213032108173217387a1213032108173217387a1213032108173217387a1817387a18493817387a19840213032108493847381732173807387a1817387a1914021309810321081732173807353719731403121306320321087a321739143607287a175a1a371437170312130 box27686_23_gram976_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x61a5a2738273817321738073a653635287a18471321052738173217387a1213032108173217387a1213032108173217387a1213032108173217387a1817387a18493817387a198402130 box27686_23_gram976_run32_eq (box27686_23_gram976_run64_eq))

private def box27686_23_gram976_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram976_run64 0 0 1 10 (105745263104631) false).map Grid.toRows)
private def box27686_23_gram976_left : Option (Grid 12) := box27686_23_gram976_leftRows.map Grid.ofRows
private theorem box27686_23_gram976_left_eq : splitChild? row27686Orientation.signs box27686_23_gram976_run64 0 0 1 10 (105745263104631) false = box27686_23_gram976_left := by decide +kernel

private def box27686_23_gram976_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram976_run64 0 0 1 10 (105745263104631) true).map Grid.toRows)
private def box27686_23_gram976_right : Option (Grid 12) := box27686_23_gram976_rightRows.map Grid.ofRows
private theorem box27686_23_gram976_right_eq : splitChild? row27686Orientation.signs box27686_23_gram976_run64 0 0 1 10 (105745263104631) true = box27686_23_gram976_right := by decide +kernel

private def box27686_23_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram976_left.bind (run row27686Orientation.signs 23 0x409898b696718471973186217621984096b861a591749783827381738073765387a175a184a1a471a62186219840))).map Grid.toRows)
private def box27686_23_gram977_run0 : Option (Grid 12) := box27686_23_gram977_run0Rows.map Grid.ofRows
private theorem box27686_23_gram977_run0_eq : (box27686_23_gram976_left.bind (run row27686Orientation.signs 23 0x409898b696718471973186217621984096b861a591749783827381738073765387a175a184a1a471a62186219840)) = box27686_23_gram977_run0 := by decide +kernel

private theorem box27686_23_gram977_run : box27686_23_gram976_left.bind (run row27686Orientation.signs 23 0x409898b696718471973186217621984096b861a591749783827381738073765387a175a184a1a471a62186219840) = box27686_23_gram977_run0 :=
  box27686_23_gram977_run0_eq

def box27686_23_gram977 : Tree 12 := .close 23 0x409898b696718471973186217621984096b861a591749783827381738073765387a175a184a1a471a62186219840
private theorem box27686_23_gram977_checked : box27686_23_gram977.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram976_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram977_run (by decide +kernel)

private def box27686_23_gram978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram976_right.bind (run row27686Orientation.signs 32 0x8053856285718261862186b996b898b661a582735273817387a196715371a62186217621984096b861a59783a273827381738073765387a175a18471a371a6218621984021303210))).map Grid.toRows)
private def box27686_23_gram978_run0 : Option (Grid 12) := box27686_23_gram978_run0Rows.map Grid.ofRows
private theorem box27686_23_gram978_run0_eq : (box27686_23_gram976_right.bind (run row27686Orientation.signs 32 0x8053856285718261862186b996b898b661a582735273817387a196715371a62186217621984096b861a59783a273827381738073765387a175a18471a371a6218621984021303210)) = box27686_23_gram978_run0 := by decide +kernel

private def box27686_23_gram978_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram978_run0.bind (run row27686Orientation.signs 4 0x8053856285718261))).map Grid.toRows)
private def box27686_23_gram978_run32 : Option (Grid 12) := box27686_23_gram978_run32Rows.map Grid.ofRows
private theorem box27686_23_gram978_run32_eq : (box27686_23_gram978_run0.bind (run row27686Orientation.signs 4 0x8053856285718261)) = box27686_23_gram978_run32 := by decide +kernel

private theorem box27686_23_gram978_run : box27686_23_gram976_right.bind (run row27686Orientation.signs 36 0x8053856285718261862186b996b898b661a582735273817387a196715371a62186217621984096b861a59783a273827381738073765387a175a18471a371a6218621984021303210) = box27686_23_gram978_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x8053856285718261862186b996b898b661a582735273817387a196715371a62186217621984096b861a59783a273827381738073765387a175a18471a371a6218621984021303210 box27686_23_gram978_run0_eq (box27686_23_gram978_run32_eq)

def box27686_23_gram978 : Tree 12 := .close 36 0x8053856285718261862186b996b898b661a582735273817387a196715371a62186217621984096b861a59783a273827381738073765387a175a18471a371a6218621984021303210
private theorem box27686_23_gram978_checked : box27686_23_gram978.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram976_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram978_run (by decide +kernel)

def box27686_23_gram976 : Tree 12 := .split 69 0x61a5a2738273817321738073a653635287a18471321052738173217387a1213032108173217387a1213032108173217387a1213032108173217387a1817387a18493817387a19840213032108493847381732173807387a1817387a1914021309810321081732173807353719731403121306320321087a321739143607287a175a1a371437170312130 1 10 (105745263104631) box27686_23_gram977 box27686_23_gram978
private theorem box27686_23_gram976_checked : box27686_23_gram976.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram972_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram976_run box27686_23_gram976_left_eq box27686_23_gram976_right_eq box27686_23_gram977_checked box27686_23_gram978_checked

def box27686_23_gram972 : Tree 12 := .split 1 0x3270 1 7 (-60200440474821) box27686_23_gram973 box27686_23_gram976
private theorem box27686_23_gram972_checked : box27686_23_gram972.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram971_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram972_run box27686_23_gram972_left_eq box27686_23_gram972_right_eq box27686_23_gram973_checked box27686_23_gram976_checked

private def box27686_23_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram971_right.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
private def box27686_23_gram979_run0 : Option (Grid 12) := box27686_23_gram979_run0Rows.map Grid.ofRows
private theorem box27686_23_gram979_run0_eq : (box27686_23_gram971_right.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_23_gram979_run0 := by decide +kernel

private theorem box27686_23_gram979_run : box27686_23_gram971_right.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_23_gram979_run0 :=
  box27686_23_gram979_run0_eq

private def box27686_23_gram979_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram979_run0 0 0 1 7 (-60200440474821) false).map Grid.toRows)
private def box27686_23_gram979_left : Option (Grid 12) := box27686_23_gram979_leftRows.map Grid.ofRows
private theorem box27686_23_gram979_left_eq : splitChild? row27686Orientation.signs box27686_23_gram979_run0 0 0 1 7 (-60200440474821) false = box27686_23_gram979_left := by decide +kernel

private def box27686_23_gram979_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram979_run0 0 0 1 7 (-60200440474821) true).map Grid.toRows)
private def box27686_23_gram979_right : Option (Grid 12) := box27686_23_gram979_rightRows.map Grid.ofRows
private theorem box27686_23_gram979_right_eq : splitChild? row27686Orientation.signs box27686_23_gram979_run0 0 0 1 7 (-60200440474821) true = box27686_23_gram979_right := by decide +kernel

private def box27686_23_gram980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram979_left.bind (run row27686Orientation.signs 32 0xb398b198b18481938471903198409174978391738173807387a18091847190319174b19397839173817387a18741b398b79491749783817387a18741817387a1874198408173807387a184718741817387a184718741817387a18471874184a081738073874184a084938173807387a1984087a384938473817321735371a34140313270981087a3a0738073914387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_23_gram980_run0 : Option (Grid 12) := box27686_23_gram980_run0Rows.map Grid.ofRows
private theorem box27686_23_gram980_run0_eq : (box27686_23_gram979_left.bind (run row27686Orientation.signs 32 0xb398b198b18481938471903198409174978391738173807387a18091847190319174b19397839173817387a18741b398b79491749783817387a18741817387a1874198408173807387a184718741817387a184718741817387a18471874184a081738073874184a084938173807387a1984087a384938473817321735371a34140313270981087a3a0738073914387a175a1a471a37143717031)) = box27686_23_gram980_run0 := by decide +kernel

private def box27686_23_gram980_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram980_run0.bind (run row27686Orientation.signs 32 0xb398b198b18481938471903198409174978391738173807387a18091847190319174b19397839173817387a18741b398b79491749783817387a18741817387a1874198408173807387a184718741817387a184718741817387a1))).map Grid.toRows)
private def box27686_23_gram980_run32 : Option (Grid 12) := box27686_23_gram980_run32Rows.map Grid.ofRows
private theorem box27686_23_gram980_run32_eq : (box27686_23_gram980_run0.bind (run row27686Orientation.signs 32 0xb398b198b18481938471903198409174978391738173807387a18091847190319174b19397839173817387a18741b398b79491749783817387a18741817387a1874198408173807387a184718741817387a184718741817387a1)) = box27686_23_gram980_run32 := by decide +kernel

private def box27686_23_gram980_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram980_run32.bind (run row27686Orientation.signs 13 0xb398b198b18481938471903198409174978391738173807387a1))).map Grid.toRows)
private def box27686_23_gram980_run64 : Option (Grid 12) := box27686_23_gram980_run64Rows.map Grid.ofRows
private theorem box27686_23_gram980_run64_eq : (box27686_23_gram980_run32.bind (run row27686Orientation.signs 13 0xb398b198b18481938471903198409174978391738173807387a1)) = box27686_23_gram980_run64 := by decide +kernel

private theorem box27686_23_gram980_run : box27686_23_gram979_left.bind (run row27686Orientation.signs 77 0xb398b198b18481938471903198409174978391738173807387a18091847190319174b19397839173817387a18741b398b79491749783817387a18741817387a1874198408173807387a184718741817387a184718741817387a18471874184a081738073874184a084938173807387a1984087a384938473817321735371a34140313270981087a3a0738073914387a175a1a471a37143717031) = box27686_23_gram980_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0xb398b198b18481938471903198409174978391738173807387a18091847190319174b19397839173817387a18741b398b79491749783817387a18741817387a1874198408173807387a184718741817387a184718741817387a18471874184a081738073874184a084938173807387a1984087a384938473817321735371a34140313270981087a3a0738073914387a175a1a471a37143717031 box27686_23_gram980_run0_eq (run_from_eq row27686Orientation.signs 32 13 0xb398b198b18481938471903198409174978391738173807387a18091847190319174b19397839173817387a18741b398b79491749783817387a18741817387a1874198408173807387a184718741817387a184718741817387a1 box27686_23_gram980_run32_eq (box27686_23_gram980_run64_eq))

private def box27686_23_gram980_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram980_run64 0 0 1 10 (105745263104631) false).map Grid.toRows)
private def box27686_23_gram980_left : Option (Grid 12) := box27686_23_gram980_leftRows.map Grid.ofRows
private theorem box27686_23_gram980_left_eq : splitChild? row27686Orientation.signs box27686_23_gram980_run64 0 0 1 10 (105745263104631) false = box27686_23_gram980_left := by decide +kernel

private def box27686_23_gram980_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram980_run64 0 0 1 10 (105745263104631) true).map Grid.toRows)
private def box27686_23_gram980_right : Option (Grid 12) := box27686_23_gram980_rightRows.map Grid.ofRows
private theorem box27686_23_gram980_right_eq : splitChild? row27686Orientation.signs box27686_23_gram980_run64 0 0 1 10 (105745263104631) true = box27686_23_gram980_right := by decide +kernel

private def box27686_23_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram980_left.bind (run row27686Orientation.signs 32 0x21b661a5a695a685b284957385738273b182615287a1b2a1ba81a981b481a971957185718471537187419731423184908190918032709810b198b2657094b18491749783b573a273827352738173807387a175a184a1b781a471))).map Grid.toRows)
private def box27686_23_gram981_run0 : Option (Grid 12) := box27686_23_gram981_run0Rows.map Grid.ofRows
private theorem box27686_23_gram981_run0_eq : (box27686_23_gram980_left.bind (run row27686Orientation.signs 32 0x21b661a5a695a685b284957385738273b182615287a1b2a1ba81a981b481a971957185718471537187419731423184908190918032709810b198b2657094b18491749783b573a273827352738173807387a175a184a1b781a471)) = box27686_23_gram981_run0 := by decide +kernel

private def box27686_23_gram981_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram981_run0.bind (run row27686Orientation.signs 13 0x21b661a5a695a685b284957385738273b182615287a1b2a1ba81))).map Grid.toRows)
private def box27686_23_gram981_run32 : Option (Grid 12) := box27686_23_gram981_run32Rows.map Grid.ofRows
private theorem box27686_23_gram981_run32_eq : (box27686_23_gram981_run0.bind (run row27686Orientation.signs 13 0x21b661a5a695a685b284957385738273b182615287a1b2a1ba81)) = box27686_23_gram981_run32 := by decide +kernel

private theorem box27686_23_gram981_run : box27686_23_gram980_left.bind (run row27686Orientation.signs 45 0x21b661a5a695a685b284957385738273b182615287a1b2a1ba81a981b481a971957185718471537187419731423184908190918032709810b198b2657094b18491749783b573a273827352738173807387a175a184a1b781a471) = box27686_23_gram981_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x21b661a5a695a685b284957385738273b182615287a1b2a1ba81a981b481a971957185718471537187419731423184908190918032709810b198b2657094b18491749783b573a273827352738173807387a175a184a1b781a471 box27686_23_gram981_run0_eq (box27686_23_gram981_run32_eq)

def box27686_23_gram981 : Tree 12 := .close 45 0x21b661a5a695a685b284957385738273b182615287a1b2a1ba81a981b481a971957185718471537187419731423184908190918032709810b198b2657094b18491749783b573a273827352738173807387a175a184a1b781a471
private theorem box27686_23_gram981_checked : box27686_23_gram981.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram980_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram981_run (by decide +kernel)

private def box27686_23_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram980_right.bind (run row27686Orientation.signs 24 0x52b6b573b2735273b753b562b78153718741b398b19852b6b26591749783b573b2735273817387a175a1b78187419840))).map Grid.toRows)
private def box27686_23_gram982_run0 : Option (Grid 12) := box27686_23_gram982_run0Rows.map Grid.ofRows
private theorem box27686_23_gram982_run0_eq : (box27686_23_gram980_right.bind (run row27686Orientation.signs 24 0x52b6b573b2735273b753b562b78153718741b398b19852b6b26591749783b573b2735273817387a175a1b78187419840)) = box27686_23_gram982_run0 := by decide +kernel

private theorem box27686_23_gram982_run : box27686_23_gram980_right.bind (run row27686Orientation.signs 24 0x52b6b573b2735273b753b562b78153718741b398b19852b6b26591749783b573b2735273817387a175a1b78187419840) = box27686_23_gram982_run0 :=
  box27686_23_gram982_run0_eq

def box27686_23_gram982 : Tree 12 := .close 24 0x52b6b573b2735273b753b562b78153718741b398b19852b6b26591749783b573b2735273817387a175a1b78187419840
private theorem box27686_23_gram982_checked : box27686_23_gram982.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram980_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram982_run (by decide +kernel)

def box27686_23_gram980 : Tree 12 := .split 77 0xb398b198b18481938471903198409174978391738173807387a18091847190319174b19397839173817387a18741b398b79491749783817387a18741817387a1874198408173807387a184718741817387a184718741817387a18471874184a081738073874184a084938173807387a1984087a384938473817321735371a34140313270981087a3a0738073914387a175a1a471a37143717031 1 10 (105745263104631) box27686_23_gram981 box27686_23_gram982
private theorem box27686_23_gram980_checked : box27686_23_gram980.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram979_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram980_run box27686_23_gram980_left_eq box27686_23_gram980_right_eq box27686_23_gram981_checked box27686_23_gram982_checked

private def box27686_23_gram983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram979_right.bind (run row27686Orientation.signs 32 0x52738173217387a132108173217387a18493817387a198403210847381732173807387a1321084938173217387a1914098103210817321738073637287a1537197314031327087a38173914387a175a1a371637143717031))).map Grid.toRows)
private def box27686_23_gram983_run0 : Option (Grid 12) := box27686_23_gram983_run0Rows.map Grid.ofRows
private theorem box27686_23_gram983_run0_eq : (box27686_23_gram979_right.bind (run row27686Orientation.signs 32 0x52738173217387a132108173217387a18493817387a198403210847381732173807387a1321084938173217387a1914098103210817321738073637287a1537197314031327087a38173914387a175a1a371637143717031)) = box27686_23_gram983_run0 := by decide +kernel

private def box27686_23_gram983_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram983_run0.bind (run row27686Orientation.signs 12 0x52738173217387a132108173217387a18493817387a19840))).map Grid.toRows)
private def box27686_23_gram983_run32 : Option (Grid 12) := box27686_23_gram983_run32Rows.map Grid.ofRows
private theorem box27686_23_gram983_run32_eq : (box27686_23_gram983_run0.bind (run row27686Orientation.signs 12 0x52738173217387a132108173217387a18493817387a19840)) = box27686_23_gram983_run32 := by decide +kernel

private theorem box27686_23_gram983_run : box27686_23_gram979_right.bind (run row27686Orientation.signs 44 0x52738173217387a132108173217387a18493817387a198403210847381732173807387a1321084938173217387a1914098103210817321738073637287a1537197314031327087a38173914387a175a1a371637143717031) = box27686_23_gram983_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x52738173217387a132108173217387a18493817387a198403210847381732173807387a1321084938173217387a1914098103210817321738073637287a1537197314031327087a38173914387a175a1a371637143717031 box27686_23_gram983_run0_eq (box27686_23_gram983_run32_eq)

private def box27686_23_gram983_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram983_run32 0 0 1 10 (105745263104631) false).map Grid.toRows)
private def box27686_23_gram983_left : Option (Grid 12) := box27686_23_gram983_leftRows.map Grid.ofRows
private theorem box27686_23_gram983_left_eq : splitChild? row27686Orientation.signs box27686_23_gram983_run32 0 0 1 10 (105745263104631) false = box27686_23_gram983_left := by decide +kernel

private def box27686_23_gram983_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram983_run32 0 0 1 10 (105745263104631) true).map Grid.toRows)
private def box27686_23_gram983_right : Option (Grid 12) := box27686_23_gram983_rightRows.map Grid.ofRows
private theorem box27686_23_gram983_right_eq : splitChild? row27686Orientation.signs box27686_23_gram983_run32 0 0 1 10 (105745263104631) true = box27686_23_gram983_right := by decide +kernel

private def box27686_23_gram984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram983_left.bind (run row27686Orientation.signs 32 0x98b68693967197317621984063b996b8b39861a5917497838073a6537653635287a153718621984061a58273527381738073a653635287a175a184a1a471a371))).map Grid.toRows)
private def box27686_23_gram984_run0 : Option (Grid 12) := box27686_23_gram984_run0Rows.map Grid.ofRows
private theorem box27686_23_gram984_run0_eq : (box27686_23_gram983_left.bind (run row27686Orientation.signs 32 0x98b68693967197317621984063b996b8b39861a5917497838073a6537653635287a153718621984061a58273527381738073a653635287a175a184a1a471a371)) = box27686_23_gram984_run0 := by decide +kernel

private theorem box27686_23_gram984_run : box27686_23_gram983_left.bind (run row27686Orientation.signs 32 0x98b68693967197317621984063b996b8b39861a5917497838073a6537653635287a153718621984061a58273527381738073a653635287a175a184a1a471a371) = box27686_23_gram984_run0 :=
  box27686_23_gram984_run0_eq

def box27686_23_gram984 : Tree 12 := .close 32 0x98b68693967197317621984063b996b8b39861a5917497838073a6537653635287a153718621984061a58273527381738073a653635287a175a184a1a471a371
private theorem box27686_23_gram984_checked : box27686_23_gram984.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram983_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram984_run (by decide +kernel)

private def box27686_23_gram985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram983_right.bind (run row27686Orientation.signs 32 0x80646493968380736372607287a164a176816481847186b996b861a5817387a19671a62186217621984061a597836473a2738273817321738073a6537653635287a184715371321052738173217387a175a184a1a471a3713210))).map Grid.toRows)
private def box27686_23_gram985_run0 : Option (Grid 12) := box27686_23_gram985_run0Rows.map Grid.ofRows
private theorem box27686_23_gram985_run0_eq : (box27686_23_gram983_right.bind (run row27686Orientation.signs 32 0x80646493968380736372607287a164a176816481847186b996b861a5817387a19671a62186217621984061a597836473a2738273817321738073a6537653635287a184715371321052738173217387a175a184a1a471a3713210)) = box27686_23_gram985_run0 := by decide +kernel

private def box27686_23_gram985_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram985_run0.bind (run row27686Orientation.signs 13 0x80646493968380736372607287a164a176816481847186b996b8))).map Grid.toRows)
private def box27686_23_gram985_run32 : Option (Grid 12) := box27686_23_gram985_run32Rows.map Grid.ofRows
private theorem box27686_23_gram985_run32_eq : (box27686_23_gram985_run0.bind (run row27686Orientation.signs 13 0x80646493968380736372607287a164a176816481847186b996b8)) = box27686_23_gram985_run32 := by decide +kernel

private theorem box27686_23_gram985_run : box27686_23_gram983_right.bind (run row27686Orientation.signs 45 0x80646493968380736372607287a164a176816481847186b996b861a5817387a19671a62186217621984061a597836473a2738273817321738073a6537653635287a184715371321052738173217387a175a184a1a471a3713210) = box27686_23_gram985_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x80646493968380736372607287a164a176816481847186b996b861a5817387a19671a62186217621984061a597836473a2738273817321738073a6537653635287a184715371321052738173217387a175a184a1a471a3713210 box27686_23_gram985_run0_eq (box27686_23_gram985_run32_eq)

def box27686_23_gram985 : Tree 12 := .close 45 0x80646493968380736372607287a164a176816481847186b996b861a5817387a19671a62186217621984061a597836473a2738273817321738073a6537653635287a184715371321052738173217387a175a184a1a471a3713210
private theorem box27686_23_gram985_checked : box27686_23_gram985.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram983_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram985_run (by decide +kernel)

def box27686_23_gram983 : Tree 12 := .split 44 0x52738173217387a132108173217387a18493817387a198403210847381732173807387a1321084938173217387a1914098103210817321738073637287a1537197314031327087a38173914387a175a1a371637143717031 1 10 (105745263104631) box27686_23_gram984 box27686_23_gram985
private theorem box27686_23_gram983_checked : box27686_23_gram983.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram979_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram983_run box27686_23_gram983_left_eq box27686_23_gram983_right_eq box27686_23_gram984_checked box27686_23_gram985_checked

def box27686_23_gram979 : Tree 12 := .split 2 0x87a3a371 1 7 (-60200440474821) box27686_23_gram980 box27686_23_gram983
private theorem box27686_23_gram979_checked : box27686_23_gram979.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram971_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram979_run box27686_23_gram979_left_eq box27686_23_gram979_right_eq box27686_23_gram980_checked box27686_23_gram983_checked

def box27686_23_gram971 : Tree 12 := .split 3 0x43a7a471a371 3 7 (30678468893283) box27686_23_gram972 box27686_23_gram979
theorem box27686_23_gram971_checked : box27686_23_gram971.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram965_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram971_run box27686_23_gram971_left_eq box27686_23_gram971_right_eq box27686_23_gram972_checked box27686_23_gram979_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
