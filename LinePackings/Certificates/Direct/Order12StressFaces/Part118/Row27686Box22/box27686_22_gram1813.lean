module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram1813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1812_left.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_22_gram1813_run0 : Option (Grid 12) := box27686_22_gram1813_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1813_run0_eq : (box27686_22_gram1812_left.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_22_gram1813_run0 := by decide +kernel

private theorem box27686_22_gram1813_run : box27686_22_gram1812_left.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_22_gram1813_run0 :=
  box27686_22_gram1813_run0_eq

private def box27686_22_gram1813_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1813_run0 0 0 1 7 (-59722300216938) false).map Grid.toRows)
private def box27686_22_gram1813_left : Option (Grid 12) := box27686_22_gram1813_leftRows.map Grid.ofRows
private theorem box27686_22_gram1813_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1813_run0 0 0 1 7 (-59722300216938) false = box27686_22_gram1813_left := by decide +kernel

private def box27686_22_gram1813_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1813_run0 0 0 1 7 (-59722300216938) true).map Grid.toRows)
private def box27686_22_gram1813_right : Option (Grid 12) := box27686_22_gram1813_rightRows.map Grid.ofRows
private theorem box27686_22_gram1813_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1813_run0 0 0 1 7 (-59722300216938) true = box27686_22_gram1813_right := by decide +kernel

private def box27686_22_gram1814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1813_left.bind (run row27686Orientation.signs 5 0x76a2a2733270a0737031))).map Grid.toRows)
private def box27686_22_gram1814_run0 : Option (Grid 12) := box27686_22_gram1814_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1814_run0_eq : (box27686_22_gram1813_left.bind (run row27686Orientation.signs 5 0x76a2a2733270a0737031)) = box27686_22_gram1814_run0 := by decide +kernel

private theorem box27686_22_gram1814_run : box27686_22_gram1813_left.bind (run row27686Orientation.signs 5 0x76a2a2733270a0737031) = box27686_22_gram1814_run0 :=
  box27686_22_gram1814_run0_eq

private def box27686_22_gram1814_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1814_run0 0 0 1 10 (150992513048507) false).map Grid.toRows)
private def box27686_22_gram1814_left : Option (Grid 12) := box27686_22_gram1814_leftRows.map Grid.ofRows
private theorem box27686_22_gram1814_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1814_run0 0 0 1 10 (150992513048507) false = box27686_22_gram1814_left := by decide +kernel

private def box27686_22_gram1814_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1814_run0 0 0 1 10 (150992513048507) true).map Grid.toRows)
private def box27686_22_gram1814_right : Option (Grid 12) := box27686_22_gram1814_rightRows.map Grid.ofRows
private theorem box27686_22_gram1814_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1814_run0 0 0 1 10 (150992513048507) true = box27686_22_gram1814_right := by decide +kernel

private def box27686_22_gram1815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1814_left.bind (run row27686Orientation.signs 3 0x75a182a1a471))).map Grid.toRows)
private def box27686_22_gram1815_run0 : Option (Grid 12) := box27686_22_gram1815_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1815_run0_eq : (box27686_22_gram1814_left.bind (run row27686Orientation.signs 3 0x75a182a1a471)) = box27686_22_gram1815_run0 := by decide +kernel

private theorem box27686_22_gram1815_run : box27686_22_gram1814_left.bind (run row27686Orientation.signs 3 0x75a182a1a471) = box27686_22_gram1815_run0 :=
  box27686_22_gram1815_run0_eq

private def box27686_22_gram1815_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1815_run0 0 0 3 7 (71751657061631) false).map Grid.toRows)
private def box27686_22_gram1815_left : Option (Grid 12) := box27686_22_gram1815_leftRows.map Grid.ofRows
private theorem box27686_22_gram1815_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1815_run0 0 0 3 7 (71751657061631) false = box27686_22_gram1815_left := by decide +kernel

private def box27686_22_gram1815_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1815_run0 0 0 3 7 (71751657061631) true).map Grid.toRows)
private def box27686_22_gram1815_right : Option (Grid 12) := box27686_22_gram1815_rightRows.map Grid.ofRows
private theorem box27686_22_gram1815_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1815_run0 0 0 3 7 (71751657061631) true = box27686_22_gram1815_right := by decide +kernel

private def box27686_22_gram1816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1815_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b998b661a5819396718261a62186217621984086b984a7617587a19671762161a58193a6219840974061a5a273827321738073a65376539143904363524031327084a743a787a352736372a3715371973170313270))).map Grid.toRows)
private def box27686_22_gram1816_run0 : Option (Grid 12) := box27686_22_gram1816_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1816_run0_eq : (box27686_22_gram1815_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b998b661a5819396718261a62186217621984086b984a7617587a19671762161a58193a6219840974061a5a273827321738073a65376539143904363524031327084a743a787a352736372a3715371973170313270)) = box27686_22_gram1816_run0 := by decide +kernel

private def box27686_22_gram1816_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1816_run0.bind (run row27686Orientation.signs 17 0x86b996b898b696718621762186b998b661a5819396718261a62186217621984086b9))).map Grid.toRows)
private def box27686_22_gram1816_run32 : Option (Grid 12) := box27686_22_gram1816_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1816_run32_eq : (box27686_22_gram1816_run0.bind (run row27686Orientation.signs 17 0x86b996b898b696718621762186b998b661a5819396718261a62186217621984086b9)) = box27686_22_gram1816_run32 := by decide +kernel

private theorem box27686_22_gram1816_run : box27686_22_gram1815_left.bind (run row27686Orientation.signs 49 0x86b996b898b696718621762186b998b661a5819396718261a62186217621984086b984a7617587a19671762161a58193a6219840974061a5a273827321738073a65376539143904363524031327084a743a787a352736372a3715371973170313270) = box27686_22_gram1816_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x86b996b898b696718621762186b998b661a5819396718261a62186217621984086b984a7617587a19671762161a58193a6219840974061a5a273827321738073a65376539143904363524031327084a743a787a352736372a3715371973170313270 box27686_22_gram1816_run0_eq (box27686_22_gram1816_run32_eq)

def box27686_22_gram1816 : Tree 12 := .close 49 0x86b996b898b696718621762186b998b661a5819396718261a62186217621984086b984a7617587a19671762161a58193a6219840974061a5a273827321738073a65376539143904363524031327084a743a787a352736372a3715371973170313270
private theorem box27686_22_gram1816_checked : box27686_22_gram1816.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1815_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1816_run (by decide +kernel)

private def box27686_22_gram1817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1815_right.bind (run row27686Orientation.signs 32 0x409884a798b687a3a382873296718261862186b996b898b661a596718261a62186217621984086b984a79675617587a1762161a5819376a29571a6219840974061a5a273827321738073a6539143904363524031327084a743a732a787a352736372a371537197317031))).map Grid.toRows)
private def box27686_22_gram1817_run0 : Option (Grid 12) := box27686_22_gram1817_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1817_run0_eq : (box27686_22_gram1815_right.bind (run row27686Orientation.signs 32 0x409884a798b687a3a382873296718261862186b996b898b661a596718261a62186217621984086b984a79675617587a1762161a5819376a29571a6219840974061a5a273827321738073a6539143904363524031327084a743a732a787a352736372a371537197317031)) = box27686_22_gram1817_run0 := by decide +kernel

private def box27686_22_gram1817_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1817_run0.bind (run row27686Orientation.signs 21 0x409884a798b687a3a382873296718261862186b996b898b661a596718261a62186217621984086b984a7))).map Grid.toRows)
private def box27686_22_gram1817_run32 : Option (Grid 12) := box27686_22_gram1817_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1817_run32_eq : (box27686_22_gram1817_run0.bind (run row27686Orientation.signs 21 0x409884a798b687a3a382873296718261862186b996b898b661a596718261a62186217621984086b984a7)) = box27686_22_gram1817_run32 := by decide +kernel

private theorem box27686_22_gram1817_run : box27686_22_gram1815_right.bind (run row27686Orientation.signs 53 0x409884a798b687a3a382873296718261862186b996b898b661a596718261a62186217621984086b984a79675617587a1762161a5819376a29571a6219840974061a5a273827321738073a6539143904363524031327084a743a732a787a352736372a371537197317031) = box27686_22_gram1817_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x409884a798b687a3a382873296718261862186b996b898b661a596718261a62186217621984086b984a79675617587a1762161a5819376a29571a6219840974061a5a273827321738073a6539143904363524031327084a743a732a787a352736372a371537197317031 box27686_22_gram1817_run0_eq (box27686_22_gram1817_run32_eq)

def box27686_22_gram1817 : Tree 12 := .close 53 0x409884a798b687a3a382873296718261862186b996b898b661a596718261a62186217621984086b984a79675617587a1762161a5819376a29571a6219840974061a5a273827321738073a6539143904363524031327084a743a732a787a352736372a371537197317031
private theorem box27686_22_gram1817_checked : box27686_22_gram1817.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1815_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1817_run (by decide +kernel)

def box27686_22_gram1815 : Tree 12 := .split 3 0x75a182a1a471 3 7 (71751657061631) box27686_22_gram1816 box27686_22_gram1817
private theorem box27686_22_gram1815_checked : box27686_22_gram1815.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1814_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1815_run box27686_22_gram1815_left_eq box27686_22_gram1815_right_eq box27686_22_gram1816_checked box27686_22_gram1817_checked

private def box27686_22_gram1818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1814_right.bind (run row27686Orientation.signs 11 0xa940527363725371403132a7a67587a175a1a471a371))).map Grid.toRows)
private def box27686_22_gram1818_run0 : Option (Grid 12) := box27686_22_gram1818_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1818_run0_eq : (box27686_22_gram1814_right.bind (run row27686Orientation.signs 11 0xa940527363725371403132a7a67587a175a1a471a371)) = box27686_22_gram1818_run0 := by decide +kernel

private theorem box27686_22_gram1818_run : box27686_22_gram1814_right.bind (run row27686Orientation.signs 11 0xa940527363725371403132a7a67587a175a1a471a371) = box27686_22_gram1818_run0 :=
  box27686_22_gram1818_run0_eq

private def box27686_22_gram1818_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1818_run0 0 0 3 7 (71751657061631) false).map Grid.toRows)
private def box27686_22_gram1818_left : Option (Grid 12) := box27686_22_gram1818_leftRows.map Grid.ofRows
private theorem box27686_22_gram1818_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1818_run0 0 0 3 7 (71751657061631) false = box27686_22_gram1818_left := by decide +kernel

private def box27686_22_gram1818_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1818_run0 0 0 3 7 (71751657061631) true).map Grid.toRows)
private def box27686_22_gram1818_right : Option (Grid 12) := box27686_22_gram1818_rightRows.map Grid.ofRows
private theorem box27686_22_gram1818_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1818_run0 0 0 3 7 (71751657061631) true = box27686_22_gram1818_right := by decide +kernel

private def box27686_22_gram1819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1818_left.bind (run row27686Orientation.signs 32 0x976196b898b661a59671a62186217621213086b921a761a596758193a273827396719571a621762132a098409740213021a761a5a2738073914390434031a6213270213084a743a732a721a761a597a387a3a273a653a0726352a37170313270))).map Grid.toRows)
private def box27686_22_gram1819_run0 : Option (Grid 12) := box27686_22_gram1819_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1819_run0_eq : (box27686_22_gram1818_left.bind (run row27686Orientation.signs 32 0x976196b898b661a59671a62186217621213086b921a761a596758193a273827396719571a621762132a098409740213021a761a5a2738073914390434031a6213270213084a743a732a721a761a597a387a3a273a653a0726352a37170313270)) = box27686_22_gram1819_run0 := by decide +kernel

private def box27686_22_gram1819_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1819_run0.bind (run row27686Orientation.signs 16 0x976196b898b661a59671a62186217621213086b921a761a596758193a2738273))).map Grid.toRows)
private def box27686_22_gram1819_run32 : Option (Grid 12) := box27686_22_gram1819_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1819_run32_eq : (box27686_22_gram1819_run0.bind (run row27686Orientation.signs 16 0x976196b898b661a59671a62186217621213086b921a761a596758193a2738273)) = box27686_22_gram1819_run32 := by decide +kernel

private theorem box27686_22_gram1819_run : box27686_22_gram1818_left.bind (run row27686Orientation.signs 48 0x976196b898b661a59671a62186217621213086b921a761a596758193a273827396719571a621762132a098409740213021a761a5a2738073914390434031a6213270213084a743a732a721a761a597a387a3a273a653a0726352a37170313270) = box27686_22_gram1819_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x976196b898b661a59671a62186217621213086b921a761a596758193a273827396719571a621762132a098409740213021a761a5a2738073914390434031a6213270213084a743a732a721a761a597a387a3a273a653a0726352a37170313270 box27686_22_gram1819_run0_eq (box27686_22_gram1819_run32_eq)

def box27686_22_gram1819 : Tree 12 := .close 48 0x976196b898b661a59671a62186217621213086b921a761a596758193a273827396719571a621762132a098409740213021a761a5a2738073914390434031a6213270213084a743a732a721a761a597a387a3a273a653a0726352a37170313270
private theorem box27686_22_gram1819_checked : box27686_22_gram1819.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1818_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1819_run (by decide +kernel)

private def box27686_22_gram1820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1818_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b998b661a59671a6218621762198409740213021a76175a273827391439043403176213270213084a743a732a761a587a38073a65376536352a371537197317031))).map Grid.toRows)
private def box27686_22_gram1820_run0 : Option (Grid 12) := box27686_22_gram1820_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1820_run0_eq : (box27686_22_gram1818_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b998b661a59671a6218621762198409740213021a76175a273827391439043403176213270213084a743a732a761a587a38073a65376536352a371537197317031)) = box27686_22_gram1820_run0 := by decide +kernel

private def box27686_22_gram1820_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1820_run0.bind (run row27686Orientation.signs 6 0x96b898b696718621762186b9))).map Grid.toRows)
private def box27686_22_gram1820_run32 : Option (Grid 12) := box27686_22_gram1820_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1820_run32_eq : (box27686_22_gram1820_run0.bind (run row27686Orientation.signs 6 0x96b898b696718621762186b9)) = box27686_22_gram1820_run32 := by decide +kernel

private theorem box27686_22_gram1820_run : box27686_22_gram1818_right.bind (run row27686Orientation.signs 38 0x96b898b696718621762186b998b661a59671a6218621762198409740213021a76175a273827391439043403176213270213084a743a732a761a587a38073a65376536352a371537197317031) = box27686_22_gram1820_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x96b898b696718621762186b998b661a59671a6218621762198409740213021a76175a273827391439043403176213270213084a743a732a761a587a38073a65376536352a371537197317031 box27686_22_gram1820_run0_eq (box27686_22_gram1820_run32_eq)

def box27686_22_gram1820 : Tree 12 := .close 38 0x96b898b696718621762186b998b661a59671a6218621762198409740213021a76175a273827391439043403176213270213084a743a732a761a587a38073a65376536352a371537197317031
private theorem box27686_22_gram1820_checked : box27686_22_gram1820.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1818_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1820_run (by decide +kernel)

def box27686_22_gram1818 : Tree 12 := .split 11 0xa940527363725371403132a7a67587a175a1a471a371 3 7 (71751657061631) box27686_22_gram1819 box27686_22_gram1820
private theorem box27686_22_gram1818_checked : box27686_22_gram1818.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1814_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1818_run box27686_22_gram1818_left_eq box27686_22_gram1818_right_eq box27686_22_gram1819_checked box27686_22_gram1820_checked

def box27686_22_gram1814 : Tree 12 := .split 5 0x76a2a2733270a0737031 1 10 (150992513048507) box27686_22_gram1815 box27686_22_gram1818
private theorem box27686_22_gram1814_checked : box27686_22_gram1814.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1813_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1814_run box27686_22_gram1814_left_eq box27686_22_gram1814_right_eq box27686_22_gram1815_checked box27686_22_gram1818_checked

private def box27686_22_gram1821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1813_right.bind (run row27686Orientation.signs 10 0x6372217376a232a0a2733270a073a072a3717031))).map Grid.toRows)
private def box27686_22_gram1821_run0 : Option (Grid 12) := box27686_22_gram1821_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1821_run0_eq : (box27686_22_gram1813_right.bind (run row27686Orientation.signs 10 0x6372217376a232a0a2733270a073a072a3717031)) = box27686_22_gram1821_run0 := by decide +kernel

private theorem box27686_22_gram1821_run : box27686_22_gram1813_right.bind (run row27686Orientation.signs 10 0x6372217376a232a0a2733270a073a072a3717031) = box27686_22_gram1821_run0 :=
  box27686_22_gram1821_run0_eq

private def box27686_22_gram1821_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1821_run0 0 0 1 10 (150992513048507) false).map Grid.toRows)
private def box27686_22_gram1821_left : Option (Grid 12) := box27686_22_gram1821_leftRows.map Grid.ofRows
private theorem box27686_22_gram1821_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1821_run0 0 0 1 10 (150992513048507) false = box27686_22_gram1821_left := by decide +kernel

private def box27686_22_gram1821_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1821_run0 0 0 1 10 (150992513048507) true).map Grid.toRows)
private def box27686_22_gram1821_right : Option (Grid 12) := box27686_22_gram1821_rightRows.map Grid.ofRows
private theorem box27686_22_gram1821_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1821_run0 0 0 1 10 (150992513048507) true = box27686_22_gram1821_right := by decide +kernel

private def box27686_22_gram1822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1821_left.bind (run row27686Orientation.signs 28 0x6175762161a5a62161a521737653a62132a021a761a5a2732173a653635232a0a0515031a27352735073537132a0a27387a175a1a471a371))).map Grid.toRows)
private def box27686_22_gram1822_run0 : Option (Grid 12) := box27686_22_gram1822_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1822_run0_eq : (box27686_22_gram1821_left.bind (run row27686Orientation.signs 28 0x6175762161a5a62161a521737653a62132a021a761a5a2732173a653635232a0a0515031a27352735073537132a0a27387a175a1a471a371)) = box27686_22_gram1822_run0 := by decide +kernel

private theorem box27686_22_gram1822_run : box27686_22_gram1821_left.bind (run row27686Orientation.signs 28 0x6175762161a5a62161a521737653a62132a021a761a5a2732173a653635232a0a0515031a27352735073537132a0a27387a175a1a471a371) = box27686_22_gram1822_run0 :=
  box27686_22_gram1822_run0_eq

private def box27686_22_gram1822_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1822_run0 0 0 3 7 (71751657061631) false).map Grid.toRows)
private def box27686_22_gram1822_left : Option (Grid 12) := box27686_22_gram1822_leftRows.map Grid.ofRows
private theorem box27686_22_gram1822_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1822_run0 0 0 3 7 (71751657061631) false = box27686_22_gram1822_left := by decide +kernel

private def box27686_22_gram1822_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1822_run0 0 0 3 7 (71751657061631) true).map Grid.toRows)
private def box27686_22_gram1822_right : Option (Grid 12) := box27686_22_gram1822_rightRows.map Grid.ofRows
private theorem box27686_22_gram1822_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1822_run0 0 0 3 7 (71751657061631) true = box27686_22_gram1822_right := by decide +kernel

private def box27686_22_gram1823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1822_left.bind (run row27686Orientation.signs 32 0x81b6b176b175b794b76497a375a3b4936493b193a98391637653a3827632637182616431984086b963b996b8b39884a798b661a580a28732a6719671647182618621762186b998b661a582732173a671967182618621762132a086b921a798b661a5a2738273217382a196719731a6218621762198a032a0a94021a76175a2738273217380739143904382a1a05150314031762132a043a732a721a7617587a3a2732173a072a3715371437170317621))).map Grid.toRows)
private def box27686_22_gram1823_run0 : Option (Grid 12) := box27686_22_gram1823_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1823_run0_eq : (box27686_22_gram1822_left.bind (run row27686Orientation.signs 32 0x81b6b176b175b794b76497a375a3b4936493b193a98391637653a3827632637182616431984086b963b996b8b39884a798b661a580a28732a6719671647182618621762186b998b661a582732173a671967182618621762132a086b921a798b661a5a2738273217382a196719731a6218621762198a032a0a94021a76175a2738273217380739143904382a1a05150314031762132a043a732a721a7617587a3a2732173a072a3715371437170317621)) = box27686_22_gram1823_run0 := by decide +kernel

private def box27686_22_gram1823_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1823_run0.bind (run row27686Orientation.signs 32 0x81b6b176b175b794b76497a375a3b4936493b193a98391637653a3827632637182616431984086b963b996b8b39884a798b661a580a28732a6719671647182618621762186b998b661a582732173a671967182618621762132a086b921a798b661a5a2738273217382a196719731a621))).map Grid.toRows)
private def box27686_22_gram1823_run32 : Option (Grid 12) := box27686_22_gram1823_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1823_run32_eq : (box27686_22_gram1823_run0.bind (run row27686Orientation.signs 32 0x81b6b176b175b794b76497a375a3b4936493b193a98391637653a3827632637182616431984086b963b996b8b39884a798b661a580a28732a6719671647182618621762186b998b661a582732173a671967182618621762132a086b921a798b661a5a2738273217382a196719731a621)) = box27686_22_gram1823_run32 := by decide +kernel

private def box27686_22_gram1823_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1823_run32.bind (run row27686Orientation.signs 24 0x81b6b176b175b794b76497a375a3b4936493b193a98391637653a3827632637182616431984086b963b996b8b39884a7))).map Grid.toRows)
private def box27686_22_gram1823_run64 : Option (Grid 12) := box27686_22_gram1823_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1823_run64_eq : (box27686_22_gram1823_run32.bind (run row27686Orientation.signs 24 0x81b6b176b175b794b76497a375a3b4936493b193a98391637653a3827632637182616431984086b963b996b8b39884a7)) = box27686_22_gram1823_run64 := by decide +kernel

private theorem box27686_22_gram1823_run : box27686_22_gram1822_left.bind (run row27686Orientation.signs 88 0x81b6b176b175b794b76497a375a3b4936493b193a98391637653a3827632637182616431984086b963b996b8b39884a798b661a580a28732a6719671647182618621762186b998b661a582732173a671967182618621762132a086b921a798b661a5a2738273217382a196719731a6218621762198a032a0a94021a76175a2738273217380739143904382a1a05150314031762132a043a732a721a7617587a3a2732173a072a3715371437170317621) = box27686_22_gram1823_run64 :=
  run_from_eq row27686Orientation.signs 32 56 0x81b6b176b175b794b76497a375a3b4936493b193a98391637653a3827632637182616431984086b963b996b8b39884a798b661a580a28732a6719671647182618621762186b998b661a582732173a671967182618621762132a086b921a798b661a5a2738273217382a196719731a6218621762198a032a0a94021a76175a2738273217380739143904382a1a05150314031762132a043a732a721a7617587a3a2732173a072a3715371437170317621 box27686_22_gram1823_run0_eq (run_from_eq row27686Orientation.signs 32 24 0x81b6b176b175b794b76497a375a3b4936493b193a98391637653a3827632637182616431984086b963b996b8b39884a798b661a580a28732a6719671647182618621762186b998b661a582732173a671967182618621762132a086b921a798b661a5a2738273217382a196719731a621 box27686_22_gram1823_run32_eq (box27686_22_gram1823_run64_eq))

def box27686_22_gram1823 : Tree 12 := .close 88 0x81b6b176b175b794b76497a375a3b4936493b193a98391637653a3827632637182616431984086b963b996b8b39884a798b661a580a28732a6719671647182618621762186b998b661a582732173a671967182618621762132a086b921a798b661a5a2738273217382a196719731a6218621762198a032a0a94021a76175a2738273217380739143904382a1a05150314031762132a043a732a721a7617587a3a2732173a072a3715371437170317621
private theorem box27686_22_gram1823_checked : box27686_22_gram1823.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1822_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1823_run (by decide +kernel)

private def box27686_22_gram1824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1822_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6867396716371762198a0213086b998b661a587a380a3a372a671967197318621762198a032a0a9409740213021a76175a273827380739143904382a1a05150314031762132a0213043a732a7617587a3a273a072a3715371437170317621))).map Grid.toRows)
private def box27686_22_gram1824_run0 : Option (Grid 12) := box27686_22_gram1824_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1824_run0_eq : (box27686_22_gram1822_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6867396716371762198a0213086b998b661a587a380a3a372a671967197318621762198a032a0a9409740213021a76175a273827380739143904382a1a05150314031762132a0213043a732a7617587a3a273a072a3715371437170317621)) = box27686_22_gram1824_run0 := by decide +kernel

private def box27686_22_gram1824_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1824_run0.bind (run row27686Orientation.signs 19 0x63b996b8b39898b6867396716371762198a0213086b998b661a587a380a3a372a67196719731))).map Grid.toRows)
private def box27686_22_gram1824_run32 : Option (Grid 12) := box27686_22_gram1824_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1824_run32_eq : (box27686_22_gram1824_run0.bind (run row27686Orientation.signs 19 0x63b996b8b39898b6867396716371762198a0213086b998b661a587a380a3a372a67196719731)) = box27686_22_gram1824_run32 := by decide +kernel

private theorem box27686_22_gram1824_run : box27686_22_gram1822_right.bind (run row27686Orientation.signs 51 0x63b996b8b39898b6867396716371762198a0213086b998b661a587a380a3a372a671967197318621762198a032a0a9409740213021a76175a273827380739143904382a1a05150314031762132a0213043a732a7617587a3a273a072a3715371437170317621) = box27686_22_gram1824_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x63b996b8b39898b6867396716371762198a0213086b998b661a587a380a3a372a671967197318621762198a032a0a9409740213021a76175a273827380739143904382a1a05150314031762132a0213043a732a7617587a3a273a072a3715371437170317621 box27686_22_gram1824_run0_eq (box27686_22_gram1824_run32_eq)

def box27686_22_gram1824 : Tree 12 := .close 51 0x63b996b8b39898b6867396716371762198a0213086b998b661a587a380a3a372a671967197318621762198a032a0a9409740213021a76175a273827380739143904382a1a05150314031762132a0213043a732a7617587a3a273a072a3715371437170317621
private theorem box27686_22_gram1824_checked : box27686_22_gram1824.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1822_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1824_run (by decide +kernel)

def box27686_22_gram1822 : Tree 12 := .split 28 0x6175762161a5a62161a521737653a62132a021a761a5a2732173a653635232a0a0515031a27352735073537132a0a27387a175a1a471a371 3 7 (71751657061631) box27686_22_gram1823 box27686_22_gram1824
private theorem box27686_22_gram1822_checked : box27686_22_gram1822.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1821_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1822_run box27686_22_gram1822_left_eq box27686_22_gram1822_right_eq box27686_22_gram1823_checked box27686_22_gram1824_checked

private def box27686_22_gram1825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1821_right.bind (run row27686Orientation.signs 25 0x10a3a372a072a32170212130321032a721a7a273a372a3212130321021a7a273a37232a02130321032a721a7a273a073a371))).map Grid.toRows)
private def box27686_22_gram1825_run0 : Option (Grid 12) := box27686_22_gram1825_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1825_run0_eq : (box27686_22_gram1821_right.bind (run row27686Orientation.signs 25 0x10a3a372a072a32170212130321032a721a7a273a372a3212130321021a7a273a37232a02130321032a721a7a273a073a371)) = box27686_22_gram1825_run0 := by decide +kernel

private theorem box27686_22_gram1825_run : box27686_22_gram1821_right.bind (run row27686Orientation.signs 25 0x10a3a372a072a32170212130321032a721a7a273a372a3212130321021a7a273a37232a02130321032a721a7a273a073a371) = box27686_22_gram1825_run0 :=
  box27686_22_gram1825_run0_eq

def box27686_22_gram1825 : Tree 12 := .close 25 0x10a3a372a072a32170212130321032a721a7a273a372a3212130321021a7a273a37232a02130321032a721a7a273a073a371
private theorem box27686_22_gram1825_checked : box27686_22_gram1825.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1821_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1825_run (by decide +kernel)

def box27686_22_gram1821 : Tree 12 := .split 10 0x6372217376a232a0a2733270a073a072a3717031 1 10 (150992513048507) box27686_22_gram1822 box27686_22_gram1825
private theorem box27686_22_gram1821_checked : box27686_22_gram1821.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1813_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1821_run box27686_22_gram1821_left_eq box27686_22_gram1821_right_eq box27686_22_gram1822_checked box27686_22_gram1825_checked

def box27686_22_gram1813 : Tree 12 := .split 2 0x43a7a371 1 7 (-59722300216938) box27686_22_gram1814 box27686_22_gram1821
theorem box27686_22_gram1813_checked : box27686_22_gram1813.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1812_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1813_run box27686_22_gram1813_left_eq box27686_22_gram1813_right_eq box27686_22_gram1814_checked box27686_22_gram1821_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
