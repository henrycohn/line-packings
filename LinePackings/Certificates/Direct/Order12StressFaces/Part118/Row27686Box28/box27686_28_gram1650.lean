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
private def box27686_28_gram1650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1638_right.bind (run row27686Orientation.signs 7 0x403192304371327043a7a3717031))).map Grid.toRows)
private def box27686_28_gram1650_run0 : Option (Grid 12) := box27686_28_gram1650_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1650_run0_eq : (box27686_28_gram1638_right.bind (run row27686Orientation.signs 7 0x403192304371327043a7a3717031)) = box27686_28_gram1650_run0 := by decide +kernel

private theorem box27686_28_gram1650_run : box27686_28_gram1638_right.bind (run row27686Orientation.signs 7 0x403192304371327043a7a3717031) = box27686_28_gram1650_run0 :=
  box27686_28_gram1650_run0_eq

private def box27686_28_gram1650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1650_run0 0 0 1 10 (107688636678228) false).map Grid.toRows)
private def box27686_28_gram1650_left : Option (Grid 12) := box27686_28_gram1650_leftRows.map Grid.ofRows
private theorem box27686_28_gram1650_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1650_run0 0 0 1 10 (107688636678228) false = box27686_28_gram1650_left := by decide +kernel

private def box27686_28_gram1650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1650_run0 0 0 1 10 (107688636678228) true).map Grid.toRows)
private def box27686_28_gram1650_right : Option (Grid 12) := box27686_28_gram1650_rightRows.map Grid.ofRows
private theorem box27686_28_gram1650_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1650_run0 0 0 1 10 (107688636678228) true = box27686_28_gram1650_right := by decide +kernel

private def box27686_28_gram1651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1650_left.bind (run row27686Orientation.signs 32 0xb19871947094b1849174b79381939783b18391738173807387a175a190319840b39891748193978391738173807387a140818471903184909840917481939783807387a140818471903184909174819397839173807387a184a09174819397839173807387a1a08191748193978387a191748193978387a191748193978387a1917481939783917398409174978384a084909830807387a1847187a3a073a471a371))).map Grid.toRows)
private def box27686_28_gram1651_run0 : Option (Grid 12) := box27686_28_gram1651_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1651_run0_eq : (box27686_28_gram1650_left.bind (run row27686Orientation.signs 32 0xb19871947094b1849174b79381939783b18391738173807387a175a190319840b39891748193978391738173807387a140818471903184909840917481939783807387a140818471903184909174819397839173807387a184a09174819397839173807387a1a08191748193978387a191748193978387a191748193978387a1917481939783917398409174978384a084909830807387a1847187a3a073a471a371)) = box27686_28_gram1651_run0 := by decide +kernel

private def box27686_28_gram1651_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1651_run0.bind (run row27686Orientation.signs 32 0xb19871947094b1849174b79381939783b18391738173807387a175a190319840b39891748193978391738173807387a140818471903184909840917481939783807387a140818471903184909174819397839173807387a184a09174819397839173))).map Grid.toRows)
private def box27686_28_gram1651_run32 : Option (Grid 12) := box27686_28_gram1651_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1651_run32_eq : (box27686_28_gram1651_run0.bind (run row27686Orientation.signs 32 0xb19871947094b1849174b79381939783b18391738173807387a175a190319840b39891748193978391738173807387a140818471903184909840917481939783807387a140818471903184909174819397839173807387a184a09174819397839173)) = box27686_28_gram1651_run32 := by decide +kernel

private def box27686_28_gram1651_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1651_run32.bind (run row27686Orientation.signs 17 0xb19871947094b1849174b79381939783b18391738173807387a175a190319840b398))).map Grid.toRows)
private def box27686_28_gram1651_run64 : Option (Grid 12) := box27686_28_gram1651_run64Rows.map Grid.ofRows
private theorem box27686_28_gram1651_run64_eq : (box27686_28_gram1651_run32.bind (run row27686Orientation.signs 17 0xb19871947094b1849174b79381939783b18391738173807387a175a190319840b398)) = box27686_28_gram1651_run64 := by decide +kernel

private theorem box27686_28_gram1651_run : box27686_28_gram1650_left.bind (run row27686Orientation.signs 81 0xb19871947094b1849174b79381939783b18391738173807387a175a190319840b39891748193978391738173807387a140818471903184909840917481939783807387a140818471903184909174819397839173807387a184a09174819397839173807387a1a08191748193978387a191748193978387a191748193978387a1917481939783917398409174978384a084909830807387a1847187a3a073a471a371) = box27686_28_gram1651_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0xb19871947094b1849174b79381939783b18391738173807387a175a190319840b39891748193978391738173807387a140818471903184909840917481939783807387a140818471903184909174819397839173807387a184a09174819397839173807387a1a08191748193978387a191748193978387a191748193978387a1917481939783917398409174978384a084909830807387a1847187a3a073a471a371 box27686_28_gram1651_run0_eq (run_from_eq row27686Orientation.signs 32 17 0xb19871947094b1849174b79381939783b18391738173807387a175a190319840b39891748193978391738173807387a140818471903184909840917481939783807387a140818471903184909174819397839173807387a184a09174819397839173 box27686_28_gram1651_run32_eq (box27686_28_gram1651_run64_eq))

private def box27686_28_gram1651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1651_run64 0 0 1 7 (-60289677989442) false).map Grid.toRows)
private def box27686_28_gram1651_left : Option (Grid 12) := box27686_28_gram1651_leftRows.map Grid.ofRows
private theorem box27686_28_gram1651_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1651_run64 0 0 1 7 (-60289677989442) false = box27686_28_gram1651_left := by decide +kernel

private def box27686_28_gram1651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1651_run64 0 0 1 7 (-60289677989442) true).map Grid.toRows)
private def box27686_28_gram1651_right : Option (Grid 12) := box27686_28_gram1651_rightRows.map Grid.ofRows
private theorem box27686_28_gram1651_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1651_run64 0 0 1 7 (-60289677989442) true = box27686_28_gram1651_right := by decide +kernel

private def box27686_28_gram1652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1651_left.bind (run row27686Orientation.signs 5 0x8174817387a187318490))).map Grid.toRows)
private def box27686_28_gram1652_run0 : Option (Grid 12) := box27686_28_gram1652_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1652_run0_eq : (box27686_28_gram1651_left.bind (run row27686Orientation.signs 5 0x8174817387a187318490)) = box27686_28_gram1652_run0 := by decide +kernel

private theorem box27686_28_gram1652_run : box27686_28_gram1651_left.bind (run row27686Orientation.signs 5 0x8174817387a187318490) = box27686_28_gram1652_run0 :=
  box27686_28_gram1652_run0_eq

def box27686_28_gram1652 : Tree 12 := .close 5 0x8174817387a187318490
private theorem box27686_28_gram1652_checked : box27686_28_gram1652.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1651_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1652_run (by decide +kernel)

private def box27686_28_gram1653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1651_right.bind (run row27686Orientation.signs 26 0x52b65273b28153718271873121803270b597b1979174819397838273917381732173807387a175a1b78195719731873170313270))).map Grid.toRows)
private def box27686_28_gram1653_run0 : Option (Grid 12) := box27686_28_gram1653_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1653_run0_eq : (box27686_28_gram1651_right.bind (run row27686Orientation.signs 26 0x52b65273b28153718271873121803270b597b1979174819397838273917381732173807387a175a1b78195719731873170313270)) = box27686_28_gram1653_run0 := by decide +kernel

private theorem box27686_28_gram1653_run : box27686_28_gram1651_right.bind (run row27686Orientation.signs 26 0x52b65273b28153718271873121803270b597b1979174819397838273917381732173807387a175a1b78195719731873170313270) = box27686_28_gram1653_run0 :=
  box27686_28_gram1653_run0_eq

def box27686_28_gram1653 : Tree 12 := .close 26 0x52b65273b28153718271873121803270b597b1979174819397838273917381732173807387a175a1b78195719731873170313270
private theorem box27686_28_gram1653_checked : box27686_28_gram1653.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1651_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1653_run (by decide +kernel)

def box27686_28_gram1651 : Tree 12 := .split 81 0xb19871947094b1849174b79381939783b18391738173807387a175a190319840b39891748193978391738173807387a140818471903184909840917481939783807387a140818471903184909174819397839173807387a184a09174819397839173807387a1a08191748193978387a191748193978387a191748193978387a1917481939783917398409174978384a084909830807387a1847187a3a073a471a371 1 7 (-60289677989442) box27686_28_gram1652 box27686_28_gram1653
private theorem box27686_28_gram1651_checked : box27686_28_gram1651.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1650_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1651_run box27686_28_gram1651_left_eq box27686_28_gram1651_right_eq box27686_28_gram1652_checked box27686_28_gram1653_checked

private theorem box27686_28_gram1654_run : box27686_28_gram1650_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1650_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1650_right

private def box27686_28_gram1654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1650_right 0 0 1 7 (-62104447762052) false).map Grid.toRows)
private def box27686_28_gram1654_left : Option (Grid 12) := box27686_28_gram1654_leftRows.map Grid.ofRows
private theorem box27686_28_gram1654_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1650_right 0 0 1 7 (-62104447762052) false = box27686_28_gram1654_left := by decide +kernel

private def box27686_28_gram1654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1650_right 0 0 1 7 (-62104447762052) true).map Grid.toRows)
private def box27686_28_gram1654_right : Option (Grid 12) := box27686_28_gram1654_rightRows.map Grid.ofRows
private theorem box27686_28_gram1654_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1650_right 0 0 1 7 (-62104447762052) true = box27686_28_gram1654_right := by decide +kernel

private def box27686_28_gram1655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1654_left.bind (run row27686Orientation.signs 32 0x87a18731819391739174978387a19840819391739174978387a181939174978387a1819384a09174978387a18493819398a0a9408073403187a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_28_gram1655_run0 : Option (Grid 12) := box27686_28_gram1655_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1655_run0_eq : (box27686_28_gram1654_left.bind (run row27686Orientation.signs 32 0x87a18731819391739174978387a19840819391739174978387a181939174978387a1819384a09174978387a18493819398a0a9408073403187a3a0739143a471a37143717031)) = box27686_28_gram1655_run0 := by decide +kernel

private def box27686_28_gram1655_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1655_run0.bind (run row27686Orientation.signs 3 0x87a187318193))).map Grid.toRows)
private def box27686_28_gram1655_run32 : Option (Grid 12) := box27686_28_gram1655_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1655_run32_eq : (box27686_28_gram1655_run0.bind (run row27686Orientation.signs 3 0x87a187318193)) = box27686_28_gram1655_run32 := by decide +kernel

private theorem box27686_28_gram1655_run : box27686_28_gram1654_left.bind (run row27686Orientation.signs 35 0x87a18731819391739174978387a19840819391739174978387a181939174978387a1819384a09174978387a18493819398a0a9408073403187a3a0739143a471a37143717031) = box27686_28_gram1655_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x87a18731819391739174978387a19840819391739174978387a181939174978387a1819384a09174978387a18493819398a0a9408073403187a3a0739143a471a37143717031 box27686_28_gram1655_run0_eq (box27686_28_gram1655_run32_eq)

def box27686_28_gram1655 : Tree 12 := .close 35 0x87a18731819391739174978387a19840819391739174978387a181939174978387a1819384a09174978387a18493819398a0a9408073403187a3a0739143a471a37143717031
private theorem box27686_28_gram1655_checked : box27686_28_gram1655.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1654_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1655_run (by decide +kernel)

private def box27686_28_gram1656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1654_right.bind (run row27686Orientation.signs 11 0x984084a0807384a787a3a073507375a1a471a3717031))).map Grid.toRows)
private def box27686_28_gram1656_run0 : Option (Grid 12) := box27686_28_gram1656_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1656_run0_eq : (box27686_28_gram1654_right.bind (run row27686Orientation.signs 11 0x984084a0807384a787a3a073507375a1a471a3717031)) = box27686_28_gram1656_run0 := by decide +kernel

private theorem box27686_28_gram1656_run : box27686_28_gram1654_right.bind (run row27686Orientation.signs 11 0x984084a0807384a787a3a073507375a1a471a3717031) = box27686_28_gram1656_run0 :=
  box27686_28_gram1656_run0_eq

private def box27686_28_gram1656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1656_run0 0 0 3 7 (85645644171039) false).map Grid.toRows)
private def box27686_28_gram1656_left : Option (Grid 12) := box27686_28_gram1656_leftRows.map Grid.ofRows
private theorem box27686_28_gram1656_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1656_run0 0 0 3 7 (85645644171039) false = box27686_28_gram1656_left := by decide +kernel

private def box27686_28_gram1656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1656_run0 0 0 3 7 (85645644171039) true).map Grid.toRows)
private def box27686_28_gram1656_right : Option (Grid 12) := box27686_28_gram1656_rightRows.map Grid.ofRows
private theorem box27686_28_gram1656_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1656_run0 0 0 3 7 (85645644171039) true = box27686_28_gram1656_right := by decide +kernel

private def box27686_28_gram1657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1656_left.bind (run row27686Orientation.signs 12 0x637281932173765391436372327043a7a371537143717031))).map Grid.toRows)
private def box27686_28_gram1657_run0 : Option (Grid 12) := box27686_28_gram1657_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1657_run0_eq : (box27686_28_gram1656_left.bind (run row27686Orientation.signs 12 0x637281932173765391436372327043a7a371537143717031)) = box27686_28_gram1657_run0 := by decide +kernel

private theorem box27686_28_gram1657_run : box27686_28_gram1656_left.bind (run row27686Orientation.signs 12 0x637281932173765391436372327043a7a371537143717031) = box27686_28_gram1657_run0 :=
  box27686_28_gram1657_run0_eq

private def box27686_28_gram1657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1657_run0 0 0 1 10 (113325084851051) false).map Grid.toRows)
private def box27686_28_gram1657_left : Option (Grid 12) := box27686_28_gram1657_leftRows.map Grid.ofRows
private theorem box27686_28_gram1657_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1657_run0 0 0 1 10 (113325084851051) false = box27686_28_gram1657_left := by decide +kernel

private def box27686_28_gram1657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1657_run0 0 0 1 10 (113325084851051) true).map Grid.toRows)
private def box27686_28_gram1657_right : Option (Grid 12) := box27686_28_gram1657_rightRows.map Grid.ofRows
private theorem box27686_28_gram1657_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1657_run0 0 0 1 10 (113325084851051) true = box27686_28_gram1657_right := by decide +kernel

private def box27686_28_gram1658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1657_left.bind (run row27686Orientation.signs 32 0x98b6967586759783769287a185a19671957195419731762192a0a940984096b861a59174978385738173a0738073a6537653635287a184a1a0817051903150318621984061a584938193a273827352739173a653635253719031403182a032a043a79174a98397835273a073807387a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram1658_run0 : Option (Grid 12) := box27686_28_gram1658_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1658_run0_eq : (box27686_28_gram1657_left.bind (run row27686Orientation.signs 32 0x98b6967586759783769287a185a19671957195419731762192a0a940984096b861a59174978385738173a0738073a6537653635287a184a1a0817051903150318621984061a584938193a273827352739173a653635253719031403182a032a043a79174a98397835273a073807387a175a184a154a1a471a371)) = box27686_28_gram1658_run0 := by decide +kernel

private def box27686_28_gram1658_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1658_run0.bind (run row27686Orientation.signs 29 0x98b6967586759783769287a185a19671957195419731762192a0a940984096b861a59174978385738173a0738073a6537653635287a184a1a081))).map Grid.toRows)
private def box27686_28_gram1658_run32 : Option (Grid 12) := box27686_28_gram1658_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1658_run32_eq : (box27686_28_gram1658_run0.bind (run row27686Orientation.signs 29 0x98b6967586759783769287a185a19671957195419731762192a0a940984096b861a59174978385738173a0738073a6537653635287a184a1a081)) = box27686_28_gram1658_run32 := by decide +kernel

private theorem box27686_28_gram1658_run : box27686_28_gram1657_left.bind (run row27686Orientation.signs 61 0x98b6967586759783769287a185a19671957195419731762192a0a940984096b861a59174978385738173a0738073a6537653635287a184a1a0817051903150318621984061a584938193a273827352739173a653635253719031403182a032a043a79174a98397835273a073807387a175a184a154a1a471a371) = box27686_28_gram1658_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x98b6967586759783769287a185a19671957195419731762192a0a940984096b861a59174978385738173a0738073a6537653635287a184a1a0817051903150318621984061a584938193a273827352739173a653635253719031403182a032a043a79174a98397835273a073807387a175a184a154a1a471a371 box27686_28_gram1658_run0_eq (box27686_28_gram1658_run32_eq)

def box27686_28_gram1658 : Tree 12 := .close 61 0x98b6967586759783769287a185a19671957195419731762192a0a940984096b861a59174978385738173a0738073a6537653635287a184a1a0817051903150318621984061a584938193a273827352739173a653635253719031403182a032a043a79174a98397835273a073807387a175a184a154a1a471a371
private theorem box27686_28_gram1658_checked : box27686_28_gram1658.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1657_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1658_run (by decide +kernel)

private def box27686_28_gram1659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1657_right.bind (run row27686Orientation.signs 32 0x862186b996b898b69675617582739671957186217621984096b861a587a184a195419731a6218621984061a584938193a2738273a6537653914363525371403132a043a797835273a073807387a175a184a154a182a1a471a371))).map Grid.toRows)
private def box27686_28_gram1659_run0 : Option (Grid 12) := box27686_28_gram1659_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1659_run0_eq : (box27686_28_gram1657_right.bind (run row27686Orientation.signs 32 0x862186b996b898b69675617582739671957186217621984096b861a587a184a195419731a6218621984061a584938193a2738273a6537653914363525371403132a043a797835273a073807387a175a184a154a182a1a471a371)) = box27686_28_gram1659_run0 := by decide +kernel

private def box27686_28_gram1659_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1659_run0.bind (run row27686Orientation.signs 13 0x862186b996b898b69675617582739671957186217621984096b8))).map Grid.toRows)
private def box27686_28_gram1659_run32 : Option (Grid 12) := box27686_28_gram1659_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1659_run32_eq : (box27686_28_gram1659_run0.bind (run row27686Orientation.signs 13 0x862186b996b898b69675617582739671957186217621984096b8)) = box27686_28_gram1659_run32 := by decide +kernel

private theorem box27686_28_gram1659_run : box27686_28_gram1657_right.bind (run row27686Orientation.signs 45 0x862186b996b898b69675617582739671957186217621984096b861a587a184a195419731a6218621984061a584938193a2738273a6537653914363525371403132a043a797835273a073807387a175a184a154a182a1a471a371) = box27686_28_gram1659_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x862186b996b898b69675617582739671957186217621984096b861a587a184a195419731a6218621984061a584938193a2738273a6537653914363525371403132a043a797835273a073807387a175a184a154a182a1a471a371 box27686_28_gram1659_run0_eq (box27686_28_gram1659_run32_eq)

def box27686_28_gram1659 : Tree 12 := .close 45 0x862186b996b898b69675617582739671957186217621984096b861a587a184a195419731a6218621984061a584938193a2738273a6537653914363525371403132a043a797835273a073807387a175a184a154a182a1a471a371
private theorem box27686_28_gram1659_checked : box27686_28_gram1659.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1657_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1659_run (by decide +kernel)

def box27686_28_gram1657 : Tree 12 := .split 12 0x637281932173765391436372327043a7a371537143717031 1 10 (113325084851051) box27686_28_gram1658 box27686_28_gram1659
private theorem box27686_28_gram1657_checked : box27686_28_gram1657.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1656_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1657_run box27686_28_gram1657_left_eq box27686_28_gram1657_right_eq box27686_28_gram1658_checked box27686_28_gram1659_checked

private def box27686_28_gram1660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1656_right.bind (run row27686Orientation.signs 12 0x6372765363728493819321739143327043a7537143717031))).map Grid.toRows)
private def box27686_28_gram1660_run0 : Option (Grid 12) := box27686_28_gram1660_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1660_run0_eq : (box27686_28_gram1656_right.bind (run row27686Orientation.signs 12 0x6372765363728493819321739143327043a7537143717031)) = box27686_28_gram1660_run0 := by decide +kernel

private theorem box27686_28_gram1660_run : box27686_28_gram1656_right.bind (run row27686Orientation.signs 12 0x6372765363728493819321739143327043a7537143717031) = box27686_28_gram1660_run0 :=
  box27686_28_gram1660_run0_eq

private def box27686_28_gram1660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1660_run0 0 0 1 10 (113325084851051) false).map Grid.toRows)
private def box27686_28_gram1660_left : Option (Grid 12) := box27686_28_gram1660_leftRows.map Grid.ofRows
private theorem box27686_28_gram1660_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1660_run0 0 0 1 10 (113325084851051) false = box27686_28_gram1660_left := by decide +kernel

private def box27686_28_gram1660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1660_run0 0 0 1 10 (113325084851051) true).map Grid.toRows)
private def box27686_28_gram1660_right : Option (Grid 12) := box27686_28_gram1660_rightRows.map Grid.ofRows
private theorem box27686_28_gram1660_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1660_run0 0 0 1 10 (113325084851051) true = box27686_28_gram1660_right := by decide +kernel

private def box27686_28_gram1661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1660_left.bind (run row27686Orientation.signs 32 0x21b66175b265b562b162b2817621b198b597b297b197617581939173b781954197318731762192a082a0b18491749783b18382738173769287a184a1a08192a0a940984096b8b398819397839031862184a0984061a59174b7939783827381738073a653635287a184a021a0b3988193a2735273917363725371403132a09174a9839783a07380737653984387a175a184a154a1a471a371a051))).map Grid.toRows)
private def box27686_28_gram1661_run0 : Option (Grid 12) := box27686_28_gram1661_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1661_run0_eq : (box27686_28_gram1660_left.bind (run row27686Orientation.signs 32 0x21b66175b265b562b162b2817621b198b597b297b197617581939173b781954197318731762192a082a0b18491749783b18382738173769287a184a1a08192a0a940984096b8b398819397839031862184a0984061a59174b7939783827381738073a653635287a184a021a0b3988193a2735273917363725371403132a09174a9839783a07380737653984387a175a184a154a1a471a371a051)) = box27686_28_gram1661_run0 := by decide +kernel

private def box27686_28_gram1661_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1661_run0.bind (run row27686Orientation.signs 32 0x21b66175b265b562b162b2817621b198b597b297b197617581939173b781954197318731762192a082a0b18491749783b18382738173769287a184a1a08192a0a940984096b8b398819397839031862184a0984061a59174b793))).map Grid.toRows)
private def box27686_28_gram1661_run32 : Option (Grid 12) := box27686_28_gram1661_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1661_run32_eq : (box27686_28_gram1661_run0.bind (run row27686Orientation.signs 32 0x21b66175b265b562b162b2817621b198b597b297b197617581939173b781954197318731762192a082a0b18491749783b18382738173769287a184a1a08192a0a940984096b8b398819397839031862184a0984061a59174b793)) = box27686_28_gram1661_run32 := by decide +kernel

private def box27686_28_gram1661_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1661_run32.bind (run row27686Orientation.signs 13 0x21b66175b265b562b162b2817621b198b597b297b19761758193))).map Grid.toRows)
private def box27686_28_gram1661_run64 : Option (Grid 12) := box27686_28_gram1661_run64Rows.map Grid.ofRows
private theorem box27686_28_gram1661_run64_eq : (box27686_28_gram1661_run32.bind (run row27686Orientation.signs 13 0x21b66175b265b562b162b2817621b198b597b297b19761758193)) = box27686_28_gram1661_run64 := by decide +kernel

private theorem box27686_28_gram1661_run : box27686_28_gram1660_left.bind (run row27686Orientation.signs 77 0x21b66175b265b562b162b2817621b198b597b297b197617581939173b781954197318731762192a082a0b18491749783b18382738173769287a184a1a08192a0a940984096b8b398819397839031862184a0984061a59174b7939783827381738073a653635287a184a021a0b3988193a2735273917363725371403132a09174a9839783a07380737653984387a175a184a154a1a471a371a051) = box27686_28_gram1661_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x21b66175b265b562b162b2817621b198b597b297b197617581939173b781954197318731762192a082a0b18491749783b18382738173769287a184a1a08192a0a940984096b8b398819397839031862184a0984061a59174b7939783827381738073a653635287a184a021a0b3988193a2735273917363725371403132a09174a9839783a07380737653984387a175a184a154a1a471a371a051 box27686_28_gram1661_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x21b66175b265b562b162b2817621b198b597b297b197617581939173b781954197318731762192a082a0b18491749783b18382738173769287a184a1a08192a0a940984096b8b398819397839031862184a0984061a59174b793 box27686_28_gram1661_run32_eq (box27686_28_gram1661_run64_eq))

def box27686_28_gram1661 : Tree 12 := .close 77 0x21b66175b265b562b162b2817621b198b597b297b197617581939173b781954197318731762192a082a0b18491749783b18382738173769287a184a1a08192a0a940984096b8b398819397839031862184a0984061a59174b7939783827381738073a653635287a184a021a0b3988193a2735273917363725371403132a09174a9839783a07380737653984387a175a184a154a1a471a371a051
private theorem box27686_28_gram1661_checked : box27686_28_gram1661.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1660_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1661_run (by decide +kernel)

private def box27686_28_gram1662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1660_right.bind (run row27686Orientation.signs 32 0x98b696718621762196b861758621762121a0984061a582737653a62184a061a597838073a653635287a18193a2735273975395439143637253719541403132a021a043a7a273a073765375a154a182a1a471a371a051))).map Grid.toRows)
private def box27686_28_gram1662_run0 : Option (Grid 12) := box27686_28_gram1662_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1662_run0_eq : (box27686_28_gram1660_right.bind (run row27686Orientation.signs 32 0x98b696718621762196b861758621762121a0984061a582737653a62184a061a597838073a653635287a18193a2735273975395439143637253719541403132a021a043a7a273a073765375a154a182a1a471a371a051)) = box27686_28_gram1662_run0 := by decide +kernel

private def box27686_28_gram1662_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1662_run0.bind (run row27686Orientation.signs 11 0x98b696718621762196b861758621762121a0984061a5))).map Grid.toRows)
private def box27686_28_gram1662_run32 : Option (Grid 12) := box27686_28_gram1662_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1662_run32_eq : (box27686_28_gram1662_run0.bind (run row27686Orientation.signs 11 0x98b696718621762196b861758621762121a0984061a5)) = box27686_28_gram1662_run32 := by decide +kernel

private theorem box27686_28_gram1662_run : box27686_28_gram1660_right.bind (run row27686Orientation.signs 43 0x98b696718621762196b861758621762121a0984061a582737653a62184a061a597838073a653635287a18193a2735273975395439143637253719541403132a021a043a7a273a073765375a154a182a1a471a371a051) = box27686_28_gram1662_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x98b696718621762196b861758621762121a0984061a582737653a62184a061a597838073a653635287a18193a2735273975395439143637253719541403132a021a043a7a273a073765375a154a182a1a471a371a051 box27686_28_gram1662_run0_eq (box27686_28_gram1662_run32_eq)

def box27686_28_gram1662 : Tree 12 := .close 43 0x98b696718621762196b861758621762121a0984061a582737653a62184a061a597838073a653635287a18193a2735273975395439143637253719541403132a021a043a7a273a073765375a154a182a1a471a371a051
private theorem box27686_28_gram1662_checked : box27686_28_gram1662.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1660_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1662_run (by decide +kernel)

def box27686_28_gram1660 : Tree 12 := .split 12 0x6372765363728493819321739143327043a7537143717031 1 10 (113325084851051) box27686_28_gram1661 box27686_28_gram1662
private theorem box27686_28_gram1660_checked : box27686_28_gram1660.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1656_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1660_run box27686_28_gram1660_left_eq box27686_28_gram1660_right_eq box27686_28_gram1661_checked box27686_28_gram1662_checked

def box27686_28_gram1656 : Tree 12 := .split 11 0x984084a0807384a787a3a073507375a1a471a3717031 3 7 (85645644171039) box27686_28_gram1657 box27686_28_gram1660
private theorem box27686_28_gram1656_checked : box27686_28_gram1656.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1654_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1656_run box27686_28_gram1656_left_eq box27686_28_gram1656_right_eq box27686_28_gram1657_checked box27686_28_gram1660_checked

def box27686_28_gram1654 : Tree 12 := .split 0 0x0 1 7 (-62104447762052) box27686_28_gram1655 box27686_28_gram1656
private theorem box27686_28_gram1654_checked : box27686_28_gram1654.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1650_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1654_run box27686_28_gram1654_left_eq box27686_28_gram1654_right_eq box27686_28_gram1655_checked box27686_28_gram1656_checked

def box27686_28_gram1650 : Tree 12 := .split 7 0x403192304371327043a7a3717031 1 10 (107688636678228) box27686_28_gram1651 box27686_28_gram1654
theorem box27686_28_gram1650_checked : box27686_28_gram1650.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1638_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1650_run box27686_28_gram1650_left_eq box27686_28_gram1650_right_eq box27686_28_gram1651_checked box27686_28_gram1654_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
