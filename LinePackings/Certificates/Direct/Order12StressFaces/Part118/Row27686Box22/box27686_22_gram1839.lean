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
private def box27686_22_gram1839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1838_left.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_22_gram1839_run0 : Option (Grid 12) := box27686_22_gram1839_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1839_run0_eq : (box27686_22_gram1838_left.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_22_gram1839_run0 := by decide +kernel

private theorem box27686_22_gram1839_run : box27686_22_gram1838_left.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_22_gram1839_run0 :=
  box27686_22_gram1839_run0_eq

private def box27686_22_gram1839_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1839_run0 0 0 1 7 (-36904747009045) false).map Grid.toRows)
private def box27686_22_gram1839_left : Option (Grid 12) := box27686_22_gram1839_leftRows.map Grid.ofRows
private theorem box27686_22_gram1839_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1839_run0 0 0 1 7 (-36904747009045) false = box27686_22_gram1839_left := by decide +kernel

private def box27686_22_gram1839_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1839_run0 0 0 1 7 (-36904747009045) true).map Grid.toRows)
private def box27686_22_gram1839_right : Option (Grid 12) := box27686_22_gram1839_rightRows.map Grid.ofRows
private theorem box27686_22_gram1839_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1839_run0 0 0 1 7 (-36904747009045) true = box27686_22_gram1839_right := by decide +kernel

private def box27686_22_gram1840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1839_left.bind (run row27686Orientation.signs 10 0x637276536372537140313270a07275a143717031))).map Grid.toRows)
private def box27686_22_gram1840_run0 : Option (Grid 12) := box27686_22_gram1840_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1840_run0_eq : (box27686_22_gram1839_left.bind (run row27686Orientation.signs 10 0x637276536372537140313270a07275a143717031)) = box27686_22_gram1840_run0 := by decide +kernel

private theorem box27686_22_gram1840_run : box27686_22_gram1839_left.bind (run row27686Orientation.signs 10 0x637276536372537140313270a07275a143717031) = box27686_22_gram1840_run0 :=
  box27686_22_gram1840_run0_eq

private def box27686_22_gram1840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1840_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram1840_left : Option (Grid 12) := box27686_22_gram1840_leftRows.map Grid.ofRows
private theorem box27686_22_gram1840_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1840_run0 0 0 1 10 (128174959840615) false = box27686_22_gram1840_left := by decide +kernel

private def box27686_22_gram1840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1840_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram1840_right : Option (Grid 12) := box27686_22_gram1840_rightRows.map Grid.ofRows
private theorem box27686_22_gram1840_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1840_run0 0 0 1 10 (128174959840615) true = box27686_22_gram1840_right := by decide +kernel

private def box27686_22_gram1841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1840_left.bind (run row27686Orientation.signs 7 0x5273537187a375a154a1a471a371))).map Grid.toRows)
private def box27686_22_gram1841_run0 : Option (Grid 12) := box27686_22_gram1841_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1841_run0_eq : (box27686_22_gram1840_left.bind (run row27686Orientation.signs 7 0x5273537187a375a154a1a471a371)) = box27686_22_gram1841_run0 := by decide +kernel

private theorem box27686_22_gram1841_run : box27686_22_gram1840_left.bind (run row27686Orientation.signs 7 0x5273537187a375a154a1a471a371) = box27686_22_gram1841_run0 :=
  box27686_22_gram1841_run0_eq

private def box27686_22_gram1841_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1841_run0 0 0 3 7 (71751657061631) false).map Grid.toRows)
private def box27686_22_gram1841_left : Option (Grid 12) := box27686_22_gram1841_leftRows.map Grid.ofRows
private theorem box27686_22_gram1841_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1841_run0 0 0 3 7 (71751657061631) false = box27686_22_gram1841_left := by decide +kernel

private def box27686_22_gram1841_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1841_run0 0 0 3 7 (71751657061631) true).map Grid.toRows)
private def box27686_22_gram1841_right : Option (Grid 12) := box27686_22_gram1841_rightRows.map Grid.ofRows
private theorem box27686_22_gram1841_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1841_run0 0 0 3 7 (71751657061631) true = box27686_22_gram1841_right := by decide +kernel

private def box27686_22_gram1842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1841_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967186717621984096b86175819397318621762184a0984061a582738173217380737653914390434031a62184a0327084a743a761a587a3a2732173a0738073a6536352a3715371437170313270))).map Grid.toRows)
private def box27686_22_gram1842_run0 : Option (Grid 12) := box27686_22_gram1842_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1842_run0_eq : (box27686_22_gram1841_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967186717621984096b86175819397318621762184a0984061a582738173217380737653914390434031a62184a0327084a743a761a587a3a2732173a0738073a6536352a3715371437170313270)) = box27686_22_gram1842_run0 := by decide +kernel

private def box27686_22_gram1842_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1842_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b66375967186717621984096b861758193))).map Grid.toRows)
private def box27686_22_gram1842_run32 : Option (Grid 12) := box27686_22_gram1842_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1842_run32_eq : (box27686_22_gram1842_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b66375967186717621984096b861758193)) = box27686_22_gram1842_run32 := by decide +kernel

private theorem box27686_22_gram1842_run : box27686_22_gram1841_left.bind (run row27686Orientation.signs 44 0x63b996b8b39898b66375967186717621984096b86175819397318621762184a0984061a582738173217380737653914390434031a62184a0327084a743a761a587a3a2732173a0738073a6536352a3715371437170313270) = box27686_22_gram1842_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x63b996b8b39898b66375967186717621984096b86175819397318621762184a0984061a582738173217380737653914390434031a62184a0327084a743a761a587a3a2732173a0738073a6536352a3715371437170313270 box27686_22_gram1842_run0_eq (box27686_22_gram1842_run32_eq)

def box27686_22_gram1842 : Tree 12 := .close 44 0x63b996b8b39898b66375967186717621984096b86175819397318621762184a0984061a582738173217380737653914390434031a62184a0327084a743a761a587a3a2732173a0738073a6536352a3715371437170313270
private theorem box27686_22_gram1842_checked : box27686_22_gram1842.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1841_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1842_run (by decide +kernel)

private def box27686_22_gram1843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1841_right.bind (run row27686Orientation.signs 32 0x409898b696718671762186b996b89675617584a1967195719541973186217621984061a581938273217380737653914387a14031a62198a084a03270a94043a761a587a38493a2732173a0738073a653a0726352a371537170313270))).map Grid.toRows)
private def box27686_22_gram1843_run0 : Option (Grid 12) := box27686_22_gram1843_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1843_run0_eq : (box27686_22_gram1841_right.bind (run row27686Orientation.signs 32 0x409898b696718671762186b996b89675617584a1967195719541973186217621984061a581938273217380737653914387a14031a62198a084a03270a94043a761a587a38493a2732173a0738073a653a0726352a371537170313270)) = box27686_22_gram1843_run0 := by decide +kernel

private def box27686_22_gram1843_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1843_run0.bind (run row27686Orientation.signs 14 0x409898b696718671762186b996b89675617584a19671957195419731))).map Grid.toRows)
private def box27686_22_gram1843_run32 : Option (Grid 12) := box27686_22_gram1843_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1843_run32_eq : (box27686_22_gram1843_run0.bind (run row27686Orientation.signs 14 0x409898b696718671762186b996b89675617584a19671957195419731)) = box27686_22_gram1843_run32 := by decide +kernel

private theorem box27686_22_gram1843_run : box27686_22_gram1841_right.bind (run row27686Orientation.signs 46 0x409898b696718671762186b996b89675617584a1967195719541973186217621984061a581938273217380737653914387a14031a62198a084a03270a94043a761a587a38493a2732173a0738073a653a0726352a371537170313270) = box27686_22_gram1843_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x409898b696718671762186b996b89675617584a1967195719541973186217621984061a581938273217380737653914387a14031a62198a084a03270a94043a761a587a38493a2732173a0738073a653a0726352a371537170313270 box27686_22_gram1843_run0_eq (box27686_22_gram1843_run32_eq)

def box27686_22_gram1843 : Tree 12 := .close 46 0x409898b696718671762186b996b89675617584a1967195719541973186217621984061a581938273217380737653914387a14031a62198a084a03270a94043a761a587a38493a2732173a0738073a653a0726352a371537170313270
private theorem box27686_22_gram1843_checked : box27686_22_gram1843.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1841_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1843_run (by decide +kernel)

def box27686_22_gram1841 : Tree 12 := .split 7 0x5273537187a375a154a1a471a371 3 7 (71751657061631) box27686_22_gram1842 box27686_22_gram1843
private theorem box27686_22_gram1841_checked : box27686_22_gram1841.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1840_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1841_run box27686_22_gram1841_left_eq box27686_22_gram1841_right_eq box27686_22_gram1842_checked box27686_22_gram1843_checked

private def box27686_22_gram1844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1840_right.bind (run row27686Orientation.signs 32 0x6175762161752173762132a061a5a273a051705195415031a62132a061a5a27321735073a653765363525471537132a087a3a2735273a07387a175a1a471a371))).map Grid.toRows)
private def box27686_22_gram1844_run0 : Option (Grid 12) := box27686_22_gram1844_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1844_run0_eq : (box27686_22_gram1840_right.bind (run row27686Orientation.signs 32 0x6175762161752173762132a061a5a273a051705195415031a62132a061a5a27321735073a653765363525471537132a087a3a2735273a07387a175a1a471a371)) = box27686_22_gram1844_run0 := by decide +kernel

private theorem box27686_22_gram1844_run : box27686_22_gram1840_right.bind (run row27686Orientation.signs 32 0x6175762161752173762132a061a5a273a051705195415031a62132a061a5a27321735073a653765363525471537132a087a3a2735273a07387a175a1a471a371) = box27686_22_gram1844_run0 :=
  box27686_22_gram1844_run0_eq

private def box27686_22_gram1844_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1844_run0 0 0 3 7 (71751657061631) false).map Grid.toRows)
private def box27686_22_gram1844_left : Option (Grid 12) := box27686_22_gram1844_leftRows.map Grid.ofRows
private theorem box27686_22_gram1844_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1844_run0 0 0 3 7 (71751657061631) false = box27686_22_gram1844_left := by decide +kernel

private def box27686_22_gram1844_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1844_run0 0 0 3 7 (71751657061631) true).map Grid.toRows)
private def box27686_22_gram1844_right : Option (Grid 12) := box27686_22_gram1844_rightRows.map Grid.ofRows
private theorem box27686_22_gram1844_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1844_run0 0 0 3 7 (71751657061631) true = box27686_22_gram1844_right := by decide +kernel

private def box27686_22_gram1845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1844_left.bind (run row27686Orientation.signs 32 0x826186b996b898b661758273967197318621762198a032a0a9406175a273827381732173807397539543914382a14031762132a043a787a3a2732173a073a072a371537143717031))).map Grid.toRows)
private def box27686_22_gram1845_run0 : Option (Grid 12) := box27686_22_gram1845_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1845_run0_eq : (box27686_22_gram1844_left.bind (run row27686Orientation.signs 32 0x826186b996b898b661758273967197318621762198a032a0a9406175a273827381732173807397539543914382a14031762132a043a787a3a2732173a073a072a371537143717031)) = box27686_22_gram1845_run0 := by decide +kernel

private def box27686_22_gram1845_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1845_run0.bind (run row27686Orientation.signs 4 0x826186b996b898b6))).map Grid.toRows)
private def box27686_22_gram1845_run32 : Option (Grid 12) := box27686_22_gram1845_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1845_run32_eq : (box27686_22_gram1845_run0.bind (run row27686Orientation.signs 4 0x826186b996b898b6)) = box27686_22_gram1845_run32 := by decide +kernel

private theorem box27686_22_gram1845_run : box27686_22_gram1844_left.bind (run row27686Orientation.signs 36 0x826186b996b898b661758273967197318621762198a032a0a9406175a273827381732173807397539543914382a14031762132a043a787a3a2732173a073a072a371537143717031) = box27686_22_gram1845_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x826186b996b898b661758273967197318621762198a032a0a9406175a273827381732173807397539543914382a14031762132a043a787a3a2732173a073a072a371537143717031 box27686_22_gram1845_run0_eq (box27686_22_gram1845_run32_eq)

def box27686_22_gram1845 : Tree 12 := .close 36 0x826186b996b898b661758273967197318621762198a032a0a9406175a273827381732173807397539543914382a14031762132a043a787a3a2732173a073a072a371537143717031
private theorem box27686_22_gram1845_checked : box27686_22_gram1845.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1844_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1845_run (by decide +kernel)

private def box27686_22_gram1846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1844_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762198a0a94086b996b821a798b66175a273827381732173a073807382a1967170519731503140318621762198a032a0a94021a787a382a3a273827381732173a0738073975395439143a072a371537143717031))).map Grid.toRows)
private def box27686_22_gram1846_run0 : Option (Grid 12) := box27686_22_gram1846_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1846_run0_eq : (box27686_22_gram1844_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762198a0a94086b996b821a798b66175a273827381732173a073807382a1967170519731503140318621762198a032a0a94021a787a382a3a273827381732173a0738073975395439143a072a371537143717031)) = box27686_22_gram1846_run0 := by decide +kernel

private def box27686_22_gram1846_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1846_run0.bind (run row27686Orientation.signs 14 0x96b898b696718621762198a0a94086b996b821a798b66175a2738273))).map Grid.toRows)
private def box27686_22_gram1846_run32 : Option (Grid 12) := box27686_22_gram1846_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1846_run32_eq : (box27686_22_gram1846_run0.bind (run row27686Orientation.signs 14 0x96b898b696718621762198a0a94086b996b821a798b66175a2738273)) = box27686_22_gram1846_run32 := by decide +kernel

private theorem box27686_22_gram1846_run : box27686_22_gram1844_right.bind (run row27686Orientation.signs 46 0x96b898b696718621762198a0a94086b996b821a798b66175a273827381732173a073807382a1967170519731503140318621762198a032a0a94021a787a382a3a273827381732173a0738073975395439143a072a371537143717031) = box27686_22_gram1846_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x96b898b696718621762198a0a94086b996b821a798b66175a273827381732173a073807382a1967170519731503140318621762198a032a0a94021a787a382a3a273827381732173a0738073975395439143a072a371537143717031 box27686_22_gram1846_run0_eq (box27686_22_gram1846_run32_eq)

def box27686_22_gram1846 : Tree 12 := .close 46 0x96b898b696718621762198a0a94086b996b821a798b66175a273827381732173a073807382a1967170519731503140318621762198a032a0a94021a787a382a3a273827381732173a0738073975395439143a072a371537143717031
private theorem box27686_22_gram1846_checked : box27686_22_gram1846.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1844_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1846_run (by decide +kernel)

def box27686_22_gram1844 : Tree 12 := .split 32 0x6175762161752173762132a061a5a273a051705195415031a62132a061a5a27321735073a653765363525471537132a087a3a2735273a07387a175a1a471a371 3 7 (71751657061631) box27686_22_gram1845 box27686_22_gram1846
private theorem box27686_22_gram1844_checked : box27686_22_gram1844.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1840_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1844_run box27686_22_gram1844_left_eq box27686_22_gram1844_right_eq box27686_22_gram1845_checked box27686_22_gram1846_checked

def box27686_22_gram1840 : Tree 12 := .split 10 0x637276536372537140313270a07275a143717031 1 10 (128174959840615) box27686_22_gram1841 box27686_22_gram1844
private theorem box27686_22_gram1840_checked : box27686_22_gram1840.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1839_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1840_run box27686_22_gram1840_left_eq box27686_22_gram1840_right_eq box27686_22_gram1841_checked box27686_22_gram1844_checked

private def box27686_22_gram1847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1839_right.bind (run row27686Orientation.signs 14 0x5371403132706320321043a72173a072607275a15471a37143717031))).map Grid.toRows)
private def box27686_22_gram1847_run0 : Option (Grid 12) := box27686_22_gram1847_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1847_run0_eq : (box27686_22_gram1839_right.bind (run row27686Orientation.signs 14 0x5371403132706320321043a72173a072607275a15471a37143717031)) = box27686_22_gram1847_run0 := by decide +kernel

private theorem box27686_22_gram1847_run : box27686_22_gram1839_right.bind (run row27686Orientation.signs 14 0x5371403132706320321043a72173a072607275a15471a37143717031) = box27686_22_gram1847_run0 :=
  box27686_22_gram1847_run0_eq

private def box27686_22_gram1847_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1847_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram1847_left : Option (Grid 12) := box27686_22_gram1847_leftRows.map Grid.ofRows
private theorem box27686_22_gram1847_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1847_run0 0 0 1 10 (128174959840615) false = box27686_22_gram1847_left := by decide +kernel

private def box27686_22_gram1847_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1847_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram1847_right : Option (Grid 12) := box27686_22_gram1847_rightRows.map Grid.ofRows
private theorem box27686_22_gram1847_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1847_run0 0 0 1 10 (128174959840615) true = box27686_22_gram1847_right := by decide +kernel

private def box27686_22_gram1848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1847_left.bind (run row27686Orientation.signs 25 0x6175762161752173762132a0a273217387a132a061a58173a65376536352954187a3a2735273a07387a175a154a1a471a371))).map Grid.toRows)
private def box27686_22_gram1848_run0 : Option (Grid 12) := box27686_22_gram1848_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1848_run0_eq : (box27686_22_gram1847_left.bind (run row27686Orientation.signs 25 0x6175762161752173762132a0a273217387a132a061a58173a65376536352954187a3a2735273a07387a175a154a1a471a371)) = box27686_22_gram1848_run0 := by decide +kernel

private theorem box27686_22_gram1848_run : box27686_22_gram1847_left.bind (run row27686Orientation.signs 25 0x6175762161752173762132a0a273217387a132a061a58173a65376536352954187a3a2735273a07387a175a154a1a471a371) = box27686_22_gram1848_run0 :=
  box27686_22_gram1848_run0_eq

private def box27686_22_gram1848_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1848_run0 0 0 3 7 (71751657061631) false).map Grid.toRows)
private def box27686_22_gram1848_left : Option (Grid 12) := box27686_22_gram1848_leftRows.map Grid.ofRows
private theorem box27686_22_gram1848_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1848_run0 0 0 3 7 (71751657061631) false = box27686_22_gram1848_left := by decide +kernel

private def box27686_22_gram1848_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1848_run0 0 0 3 7 (71751657061631) true).map Grid.toRows)
private def box27686_22_gram1848_right : Option (Grid 12) := box27686_22_gram1848_rightRows.map Grid.ofRows
private theorem box27686_22_gram1848_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1848_run0 0 0 3 7 (71751657061631) true = box27686_22_gram1848_right := by decide +kernel

private def box27686_22_gram1849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1848_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967586717621984086b996b898b6967561752173975384a19671867195419731762132a0984084a76175a27381732173807391434031762132a043a787a3a2732173a073a072a37153717031))).map Grid.toRows)
private def box27686_22_gram1849_run0 : Option (Grid 12) := box27686_22_gram1849_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1849_run0_eq : (box27686_22_gram1848_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967586717621984086b996b898b6967561752173975384a19671867195419731762132a0984084a76175a27381732173807391434031762132a043a787a3a2732173a073a072a37153717031)) = box27686_22_gram1849_run0 := by decide +kernel

private def box27686_22_gram1849_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1849_run0.bind (run row27686Orientation.signs 9 0x86b996b898b6967586717621984086b996b8))).map Grid.toRows)
private def box27686_22_gram1849_run32 : Option (Grid 12) := box27686_22_gram1849_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1849_run32_eq : (box27686_22_gram1849_run0.bind (run row27686Orientation.signs 9 0x86b996b898b6967586717621984086b996b8)) = box27686_22_gram1849_run32 := by decide +kernel

private theorem box27686_22_gram1849_run : box27686_22_gram1848_left.bind (run row27686Orientation.signs 41 0x86b996b898b6967586717621984086b996b898b6967561752173975384a19671867195419731762132a0984084a76175a27381732173807391434031762132a043a787a3a2732173a073a072a37153717031) = box27686_22_gram1849_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x86b996b898b6967586717621984086b996b898b6967561752173975384a19671867195419731762132a0984084a76175a27381732173807391434031762132a043a787a3a2732173a073a072a37153717031 box27686_22_gram1849_run0_eq (box27686_22_gram1849_run32_eq)

def box27686_22_gram1849 : Tree 12 := .close 41 0x86b996b898b6967586717621984086b996b898b6967561752173975384a19671867195419731762132a0984084a76175a27381732173807391434031762132a043a787a3a2732173a073a072a37153717031
private theorem box27686_22_gram1849_checked : box27686_22_gram1849.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1848_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1849_run (by decide +kernel)

private def box27686_22_gram1850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1848_right.bind (run row27686Orientation.signs 32 0x1083817380a281628732826186b996b898b6967561758273217386719541762198a032a0a940974096b898b696756175a2738173217380739753914387a19671867195414031762198a032a0a940974043a787a3a27381732173a073807397539143a072a371537143717031))).map Grid.toRows)
private def box27686_22_gram1850_run0 : Option (Grid 12) := box27686_22_gram1850_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1850_run0_eq : (box27686_22_gram1848_right.bind (run row27686Orientation.signs 32 0x1083817380a281628732826186b996b898b6967561758273217386719541762198a032a0a940974096b898b696756175a2738173217380739753914387a19671867195414031762198a032a0a940974043a787a3a27381732173a073807397539143a072a371537143717031)) = box27686_22_gram1850_run0 := by decide +kernel

private def box27686_22_gram1850_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1850_run0.bind (run row27686Orientation.signs 22 0x1083817380a281628732826186b996b898b6967561758273217386719541762198a032a0a940974096b898b6))).map Grid.toRows)
private def box27686_22_gram1850_run32 : Option (Grid 12) := box27686_22_gram1850_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1850_run32_eq : (box27686_22_gram1850_run0.bind (run row27686Orientation.signs 22 0x1083817380a281628732826186b996b898b6967561758273217386719541762198a032a0a940974096b898b6)) = box27686_22_gram1850_run32 := by decide +kernel

private theorem box27686_22_gram1850_run : box27686_22_gram1848_right.bind (run row27686Orientation.signs 54 0x1083817380a281628732826186b996b898b6967561758273217386719541762198a032a0a940974096b898b696756175a2738173217380739753914387a19671867195414031762198a032a0a940974043a787a3a27381732173a073807397539143a072a371537143717031) = box27686_22_gram1850_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x1083817380a281628732826186b996b898b6967561758273217386719541762198a032a0a940974096b898b696756175a2738173217380739753914387a19671867195414031762198a032a0a940974043a787a3a27381732173a073807397539143a072a371537143717031 box27686_22_gram1850_run0_eq (box27686_22_gram1850_run32_eq)

def box27686_22_gram1850 : Tree 12 := .close 54 0x1083817380a281628732826186b996b898b6967561758273217386719541762198a032a0a940974096b898b696756175a2738173217380739753914387a19671867195414031762198a032a0a940974043a787a3a27381732173a073807397539143a072a371537143717031
private theorem box27686_22_gram1850_checked : box27686_22_gram1850.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1848_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1850_run (by decide +kernel)

def box27686_22_gram1848 : Tree 12 := .split 25 0x6175762161752173762132a0a273217387a132a061a58173a65376536352954187a3a2735273a07387a175a154a1a471a371 3 7 (71751657061631) box27686_22_gram1849 box27686_22_gram1850
private theorem box27686_22_gram1848_checked : box27686_22_gram1848.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1847_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1848_run box27686_22_gram1848_left_eq box27686_22_gram1848_right_eq box27686_22_gram1849_checked box27686_22_gram1850_checked

private def box27686_22_gram1851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1847_right.bind (run row27686Orientation.signs 32 0x617587a38173a372762132a087a3a2732173a37287a132a0a273a37232a0827387a3a372a0519541503132a061a5a2735073a6537653914363525341403132a043a7a2735273a07375a154a1a471a371))).map Grid.toRows)
private def box27686_22_gram1851_run0 : Option (Grid 12) := box27686_22_gram1851_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1851_run0_eq : (box27686_22_gram1847_right.bind (run row27686Orientation.signs 32 0x617587a38173a372762132a087a3a2732173a37287a132a0a273a37232a0827387a3a372a0519541503132a061a5a2735073a6537653914363525341403132a043a7a2735273a07375a154a1a471a371)) = box27686_22_gram1851_run0 := by decide +kernel

private def box27686_22_gram1851_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1851_run0.bind (run row27686Orientation.signs 8 0x617587a38173a372762132a087a3a273))).map Grid.toRows)
private def box27686_22_gram1851_run32 : Option (Grid 12) := box27686_22_gram1851_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1851_run32_eq : (box27686_22_gram1851_run0.bind (run row27686Orientation.signs 8 0x617587a38173a372762132a087a3a273)) = box27686_22_gram1851_run32 := by decide +kernel

private theorem box27686_22_gram1851_run : box27686_22_gram1847_right.bind (run row27686Orientation.signs 40 0x617587a38173a372762132a087a3a2732173a37287a132a0a273a37232a0827387a3a372a0519541503132a061a5a2735073a6537653914363525341403132a043a7a2735273a07375a154a1a471a371) = box27686_22_gram1851_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x617587a38173a372762132a087a3a2732173a37287a132a0a273a37232a0827387a3a372a0519541503132a061a5a2735073a6537653914363525341403132a043a7a2735273a07375a154a1a471a371 box27686_22_gram1851_run0_eq (box27686_22_gram1851_run32_eq)

private def box27686_22_gram1851_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1851_run32 0 0 3 7 (71751657061631) false).map Grid.toRows)
private def box27686_22_gram1851_left : Option (Grid 12) := box27686_22_gram1851_leftRows.map Grid.ofRows
private theorem box27686_22_gram1851_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1851_run32 0 0 3 7 (71751657061631) false = box27686_22_gram1851_left := by decide +kernel

private def box27686_22_gram1851_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1851_run32 0 0 3 7 (71751657061631) true).map Grid.toRows)
private def box27686_22_gram1851_right : Option (Grid 12) := box27686_22_gram1851_rightRows.map Grid.ofRows
private theorem box27686_22_gram1851_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1851_run32 0 0 3 7 (71751657061631) true = box27686_22_gram1851_right := by decide +kernel

private def box27686_22_gram1852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1851_left.bind (run row27686Orientation.signs 32 0x10838173807380a281628732826186b996b821a798b69675617587a382a3a2738173217397539543a3728621762198a032a0a94043a782a721a7617587a382a3a27381732173a0738073a07287a1a3715371973170317621))).map Grid.toRows)
private def box27686_22_gram1852_run0 : Option (Grid 12) := box27686_22_gram1852_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1852_run0_eq : (box27686_22_gram1851_left.bind (run row27686Orientation.signs 32 0x10838173807380a281628732826186b996b821a798b69675617587a382a3a2738173217397539543a3728621762198a032a0a94043a782a721a7617587a382a3a27381732173a0738073a07287a1a3715371973170317621)) = box27686_22_gram1852_run0 := by decide +kernel

private def box27686_22_gram1852_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1852_run0.bind (run row27686Orientation.signs 12 0x10838173807380a281628732826186b996b821a798b69675))).map Grid.toRows)
private def box27686_22_gram1852_run32 : Option (Grid 12) := box27686_22_gram1852_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1852_run32_eq : (box27686_22_gram1852_run0.bind (run row27686Orientation.signs 12 0x10838173807380a281628732826186b996b821a798b69675)) = box27686_22_gram1852_run32 := by decide +kernel

private theorem box27686_22_gram1852_run : box27686_22_gram1851_left.bind (run row27686Orientation.signs 44 0x10838173807380a281628732826186b996b821a798b69675617587a382a3a2738173217397539543a3728621762198a032a0a94043a782a721a7617587a382a3a27381732173a0738073a07287a1a3715371973170317621) = box27686_22_gram1852_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x10838173807380a281628732826186b996b821a798b69675617587a382a3a2738173217397539543a3728621762198a032a0a94043a782a721a7617587a382a3a27381732173a0738073a07287a1a3715371973170317621 box27686_22_gram1852_run0_eq (box27686_22_gram1852_run32_eq)

def box27686_22_gram1852 : Tree 12 := .close 44 0x10838173807380a281628732826186b996b821a798b69675617587a382a3a2738173217397539543a3728621762198a032a0a94043a782a721a7617587a382a3a27381732173a0738073a07287a1a3715371973170317621
private theorem box27686_22_gram1852_checked : box27686_22_gram1852.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1851_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1852_run (by decide +kernel)

private def box27686_22_gram1853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1851_right.bind (run row27686Orientation.signs 27 0x96b898b6967597539543867195415341762198402130321084a743a732a721a787a380a3a273817321739143a37287a1a37153714371))).map Grid.toRows)
private def box27686_22_gram1853_run0 : Option (Grid 12) := box27686_22_gram1853_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1853_run0_eq : (box27686_22_gram1851_right.bind (run row27686Orientation.signs 27 0x96b898b6967597539543867195415341762198402130321084a743a732a721a787a380a3a273817321739143a37287a1a37153714371)) = box27686_22_gram1853_run0 := by decide +kernel

private theorem box27686_22_gram1853_run : box27686_22_gram1851_right.bind (run row27686Orientation.signs 27 0x96b898b6967597539543867195415341762198402130321084a743a732a721a787a380a3a273817321739143a37287a1a37153714371) = box27686_22_gram1853_run0 :=
  box27686_22_gram1853_run0_eq

def box27686_22_gram1853 : Tree 12 := .close 27 0x96b898b6967597539543867195415341762198402130321084a743a732a721a787a380a3a273817321739143a37287a1a37153714371
private theorem box27686_22_gram1853_checked : box27686_22_gram1853.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1851_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1853_run (by decide +kernel)

def box27686_22_gram1851 : Tree 12 := .split 40 0x617587a38173a372762132a087a3a2732173a37287a132a0a273a37232a0827387a3a372a0519541503132a061a5a2735073a6537653914363525341403132a043a7a2735273a07375a154a1a471a371 3 7 (71751657061631) box27686_22_gram1852 box27686_22_gram1853
private theorem box27686_22_gram1851_checked : box27686_22_gram1851.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1847_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1851_run box27686_22_gram1851_left_eq box27686_22_gram1851_right_eq box27686_22_gram1852_checked box27686_22_gram1853_checked

def box27686_22_gram1847 : Tree 12 := .split 14 0x5371403132706320321043a72173a072607275a15471a37143717031 1 10 (128174959840615) box27686_22_gram1848 box27686_22_gram1851
private theorem box27686_22_gram1847_checked : box27686_22_gram1847.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1839_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1847_run box27686_22_gram1847_left_eq box27686_22_gram1847_right_eq box27686_22_gram1848_checked box27686_22_gram1851_checked

def box27686_22_gram1839 : Tree 12 := .split 2 0x43a7a371 1 7 (-36904747009045) box27686_22_gram1840 box27686_22_gram1847
theorem box27686_22_gram1839_checked : box27686_22_gram1839.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1838_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1839_run box27686_22_gram1839_left_eq box27686_22_gram1839_right_eq box27686_22_gram1840_checked box27686_22_gram1847_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
