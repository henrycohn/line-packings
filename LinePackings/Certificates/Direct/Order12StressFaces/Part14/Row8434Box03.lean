module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8434 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8434_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8434Pattern row8434Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box8434_3_start : Option (Grid 12) := box8434_3_startRows.map Grid.ofRows
private theorem box8434_3_start_eq : (some (angleStart row8434Pattern row8434Cuts (204896190859312, 205265626766245))) = box8434_3_start := by decide +kernel

private def box8434_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_3_start.bind (run row8434Orientation.signs 18 0x21303210714343712130321075b954b976a864a887a6b495987481748074403121303210))).map Grid.toRows)
private def box8434_3_gram0_run0 : Option (Grid 12) := box8434_3_gram0_run0Rows.map Grid.ofRows
private theorem box8434_3_gram0_run0_eq : (box8434_3_start.bind (run row8434Orientation.signs 18 0x21303210714343712130321075b954b976a864a887a6b495987481748074403121303210)) = box8434_3_gram0_run0 := by decide +kernel

private theorem box8434_3_gram0_run : box8434_3_start.bind (run row8434Orientation.signs 18 0x21303210714343712130321075b954b976a864a887a6b495987481748074403121303210) = box8434_3_gram0_run0 :=
  box8434_3_gram0_run0_eq

private def box8434_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_3_gram0_run0 0 0 1 8 (125951611848860) false).map Grid.toRows)
private def box8434_3_gram0_left : Option (Grid 12) := box8434_3_gram0_leftRows.map Grid.ofRows
private theorem box8434_3_gram0_left_eq : splitChild? row8434Orientation.signs box8434_3_gram0_run0 0 0 1 8 (125951611848860) false = box8434_3_gram0_left := by decide +kernel

private def box8434_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_3_gram0_run0 0 0 1 8 (125951611848860) true).map Grid.toRows)
private def box8434_3_gram0_right : Option (Grid 12) := box8434_3_gram0_rightRows.map Grid.ofRows
private theorem box8434_3_gram0_right_eq : splitChild? row8434Orientation.signs box8434_3_gram0_run0 0 0 1 8 (125951611848860) true = box8434_3_gram0_right := by decide +kernel

private def box8434_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_3_gram0_left.bind (run row8434Orientation.signs 2 0xa1846184))).map Grid.toRows)
private def box8434_3_gram1_run0 : Option (Grid 12) := box8434_3_gram1_run0Rows.map Grid.ofRows
private theorem box8434_3_gram1_run0_eq : (box8434_3_gram0_left.bind (run row8434Orientation.signs 2 0xa1846184)) = box8434_3_gram1_run0 := by decide +kernel

private theorem box8434_3_gram1_run : box8434_3_gram0_left.bind (run row8434Orientation.signs 2 0xa1846184) = box8434_3_gram1_run0 :=
  box8434_3_gram1_run0_eq

private def box8434_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_3_gram1_run0 0 0 1 7 (67081718698506) false).map Grid.toRows)
private def box8434_3_gram1_left : Option (Grid 12) := box8434_3_gram1_leftRows.map Grid.ofRows
private theorem box8434_3_gram1_left_eq : splitChild? row8434Orientation.signs box8434_3_gram1_run0 0 0 1 7 (67081718698506) false = box8434_3_gram1_left := by decide +kernel

private def box8434_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_3_gram1_run0 0 0 1 7 (67081718698506) true).map Grid.toRows)
private def box8434_3_gram1_right : Option (Grid 12) := box8434_3_gram1_rightRows.map Grid.ofRows
private theorem box8434_3_gram1_right_eq : splitChild? row8434Orientation.signs box8434_3_gram1_run0 0 0 1 7 (67081718698506) true = box8434_3_gram1_right := by decide +kernel

private def box8434_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_3_gram1_left.bind (run row8434Orientation.signs 10 0xa074a0419041804191a4a1747043437140717031))).map Grid.toRows)
private def box8434_3_gram2_run0 : Option (Grid 12) := box8434_3_gram2_run0Rows.map Grid.ofRows
private theorem box8434_3_gram2_run0_eq : (box8434_3_gram1_left.bind (run row8434Orientation.signs 10 0xa074a0419041804191a4a1747043437140717031)) = box8434_3_gram2_run0 := by decide +kernel

private theorem box8434_3_gram2_run : box8434_3_gram1_left.bind (run row8434Orientation.signs 10 0xa074a0419041804191a4a1747043437140717031) = box8434_3_gram2_run0 :=
  box8434_3_gram2_run0_eq

private def box8434_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_3_gram2_run0 0 0 1 8 (86294604390167) false).map Grid.toRows)
private def box8434_3_gram2_left : Option (Grid 12) := box8434_3_gram2_leftRows.map Grid.ofRows
private theorem box8434_3_gram2_left_eq : splitChild? row8434Orientation.signs box8434_3_gram2_run0 0 0 1 8 (86294604390167) false = box8434_3_gram2_left := by decide +kernel

private def box8434_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_3_gram2_run0 0 0 1 8 (86294604390167) true).map Grid.toRows)
private def box8434_3_gram2_right : Option (Grid 12) := box8434_3_gram2_rightRows.map Grid.ofRows
private theorem box8434_3_gram2_right_eq : splitChild? row8434Orientation.signs box8434_3_gram2_run0 0 0 1 8 (86294604390167) true = box8434_3_gram2_right := by decide +kernel

private def box8434_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_3_gram2_left.bind (run row8434Orientation.signs 14 0x60a86074729676947691649176a864a872a861a8a894807198418741))).map Grid.toRows)
private def box8434_3_gram3_run0 : Option (Grid 12) := box8434_3_gram3_run0Rows.map Grid.ofRows
private theorem box8434_3_gram3_run0_eq : (box8434_3_gram2_left.bind (run row8434Orientation.signs 14 0x60a86074729676947691649176a864a872a861a8a894807198418741)) = box8434_3_gram3_run0 := by decide +kernel

private theorem box8434_3_gram3_run : box8434_3_gram2_left.bind (run row8434Orientation.signs 14 0x60a86074729676947691649176a864a872a861a8a894807198418741) = box8434_3_gram3_run0 :=
  box8434_3_gram3_run0_eq

private def box8434_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_3_gram3_run0 0 0 1 7 (41954991927574) false).map Grid.toRows)
private def box8434_3_gram3_left : Option (Grid 12) := box8434_3_gram3_leftRows.map Grid.ofRows
private theorem box8434_3_gram3_left_eq : splitChild? row8434Orientation.signs box8434_3_gram3_run0 0 0 1 7 (41954991927574) false = box8434_3_gram3_left := by decide +kernel

private def box8434_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_3_gram3_run0 0 0 1 7 (41954991927574) true).map Grid.toRows)
private def box8434_3_gram3_right : Option (Grid 12) := box8434_3_gram3_rightRows.map Grid.ofRows
private theorem box8434_3_gram3_right_eq : splitChild? row8434Orientation.signs box8434_3_gram3_run0 0 0 1 7 (41954991927574) true = box8434_3_gram3_right := by decide +kernel

private def box8434_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_3_gram3_left.bind (run row8434Orientation.signs 31 0x8062605250a1659182918071926121306120321061a860a82198829680969286a08691a451a4a8949874a174704343718271907180716071407187417031))).map Grid.toRows)
private def box8434_3_gram4_run0 : Option (Grid 12) := box8434_3_gram4_run0Rows.map Grid.ofRows
private theorem box8434_3_gram4_run0_eq : (box8434_3_gram3_left.bind (run row8434Orientation.signs 31 0x8062605250a1659182918071926121306120321061a860a82198829680969286a08691a451a4a8949874a174704343718271907180716071407187417031)) = box8434_3_gram4_run0 := by decide +kernel

private theorem box8434_3_gram4_run : box8434_3_gram3_left.bind (run row8434Orientation.signs 31 0x8062605250a1659182918071926121306120321061a860a82198829680969286a08691a451a4a8949874a174704343718271907180716071407187417031) = box8434_3_gram4_run0 :=
  box8434_3_gram4_run0_eq

def box8434_3_gram4 : Tree 12 := .close 31 0x8062605250a1659182918071926121306120321061a860a82198829680969286a08691a451a4a8949874a174704343718271907180716071407187417031
private theorem box8434_3_gram4_checked : box8434_3_gram4.checkToFrom row8434Orientation.signs (fun _ => false) box8434_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box8434_3_gram4_run (by decide +kernel)

private def box8434_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_3_gram3_right.bind (run row8434Orientation.signs 6 0x908690748071607140717031))).map Grid.toRows)
private def box8434_3_gram5_run0 : Option (Grid 12) := box8434_3_gram5_run0Rows.map Grid.ofRows
private theorem box8434_3_gram5_run0_eq : (box8434_3_gram3_right.bind (run row8434Orientation.signs 6 0x908690748071607140717031)) = box8434_3_gram5_run0 := by decide +kernel

private theorem box8434_3_gram5_run : box8434_3_gram3_right.bind (run row8434Orientation.signs 6 0x908690748071607140717031) = box8434_3_gram5_run0 :=
  box8434_3_gram5_run0_eq

def box8434_3_gram5 : Tree 12 := .close 6 0x908690748071607140717031
private theorem box8434_3_gram5_checked : box8434_3_gram5.checkToFrom row8434Orientation.signs (fun _ => false) box8434_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box8434_3_gram5_run (by decide +kernel)

def box8434_3_gram3 : Tree 12 := .split 14 0x60a86074729676947691649176a864a872a861a8a894807198418741 1 7 (41954991927574) box8434_3_gram4 box8434_3_gram5
private theorem box8434_3_gram3_checked : box8434_3_gram3.checkToFrom row8434Orientation.signs (fun _ => false) box8434_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box8434_3_gram3_run box8434_3_gram3_left_eq box8434_3_gram3_right_eq box8434_3_gram4_checked box8434_3_gram5_checked

private def box8434_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_3_gram2_right.bind (run row8434Orientation.signs 1 0x61a8))).map Grid.toRows)
private def box8434_3_gram6_run0 : Option (Grid 12) := box8434_3_gram6_run0Rows.map Grid.ofRows
private theorem box8434_3_gram6_run0_eq : (box8434_3_gram2_right.bind (run row8434Orientation.signs 1 0x61a8)) = box8434_3_gram6_run0 := by decide +kernel

private theorem box8434_3_gram6_run : box8434_3_gram2_right.bind (run row8434Orientation.signs 1 0x61a8) = box8434_3_gram6_run0 :=
  box8434_3_gram6_run0_eq

private def box8434_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_3_gram6_run0 0 0 1 7 (41954991927574) false).map Grid.toRows)
private def box8434_3_gram6_left : Option (Grid 12) := box8434_3_gram6_leftRows.map Grid.ofRows
private theorem box8434_3_gram6_left_eq : splitChild? row8434Orientation.signs box8434_3_gram6_run0 0 0 1 7 (41954991927574) false = box8434_3_gram6_left := by decide +kernel

private def box8434_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_3_gram6_run0 0 0 1 7 (41954991927574) true).map Grid.toRows)
private def box8434_3_gram6_right : Option (Grid 12) := box8434_3_gram6_rightRows.map Grid.ofRows
private theorem box8434_3_gram6_right_eq : splitChild? row8434Orientation.signs box8434_3_gram6_run0 0 0 1 7 (41954991927574) true = box8434_3_gram6_right := by decide +kernel

private def box8434_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_3_gram6_left.bind (run row8434Orientation.signs 29 0x60526591607151a06170a0745074705450627691659154a051a0a0745062659160716170769175916071407161a891a451a4a174704376914371))).map Grid.toRows)
private def box8434_3_gram7_run0 : Option (Grid 12) := box8434_3_gram7_run0Rows.map Grid.ofRows
private theorem box8434_3_gram7_run0_eq : (box8434_3_gram6_left.bind (run row8434Orientation.signs 29 0x60526591607151a06170a0745074705450627691659154a051a0a0745062659160716170769175916071407161a891a451a4a174704376914371)) = box8434_3_gram7_run0 := by decide +kernel

private theorem box8434_3_gram7_run : box8434_3_gram6_left.bind (run row8434Orientation.signs 29 0x60526591607151a06170a0745074705450627691659154a051a0a0745062659160716170769175916071407161a891a451a4a174704376914371) = box8434_3_gram7_run0 :=
  box8434_3_gram7_run0_eq

def box8434_3_gram7 : Tree 12 := .close 29 0x60526591607151a06170a0745074705450627691659154a051a0a0745062659160716170769175916071407161a891a451a4a174704376914371
private theorem box8434_3_gram7_checked : box8434_3_gram7.checkToFrom row8434Orientation.signs (fun _ => false) box8434_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box8434_3_gram7_run (by decide +kernel)

private def box8434_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_3_gram6_right.bind (run row8434Orientation.signs 18 0x9086605250a165919841617061a860a891a451a4a174a074769190718071407187417031))).map Grid.toRows)
private def box8434_3_gram8_run0 : Option (Grid 12) := box8434_3_gram8_run0Rows.map Grid.ofRows
private theorem box8434_3_gram8_run0_eq : (box8434_3_gram6_right.bind (run row8434Orientation.signs 18 0x9086605250a165919841617061a860a891a451a4a174a074769190718071407187417031)) = box8434_3_gram8_run0 := by decide +kernel

private theorem box8434_3_gram8_run : box8434_3_gram6_right.bind (run row8434Orientation.signs 18 0x9086605250a165919841617061a860a891a451a4a174a074769190718071407187417031) = box8434_3_gram8_run0 :=
  box8434_3_gram8_run0_eq

def box8434_3_gram8 : Tree 12 := .close 18 0x9086605250a165919841617061a860a891a451a4a174a074769190718071407187417031
private theorem box8434_3_gram8_checked : box8434_3_gram8.checkToFrom row8434Orientation.signs (fun _ => false) box8434_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box8434_3_gram8_run (by decide +kernel)

def box8434_3_gram6 : Tree 12 := .split 1 0x61a8 1 7 (41954991927574) box8434_3_gram7 box8434_3_gram8
private theorem box8434_3_gram6_checked : box8434_3_gram6.checkToFrom row8434Orientation.signs (fun _ => false) box8434_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box8434_3_gram6_run box8434_3_gram6_left_eq box8434_3_gram6_right_eq box8434_3_gram7_checked box8434_3_gram8_checked

def box8434_3_gram2 : Tree 12 := .split 10 0xa074a0419041804191a4a1747043437140717031 1 8 (86294604390167) box8434_3_gram3 box8434_3_gram6
private theorem box8434_3_gram2_checked : box8434_3_gram2.checkToFrom row8434Orientation.signs (fun _ => false) box8434_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box8434_3_gram2_run box8434_3_gram2_left_eq box8434_3_gram2_right_eq box8434_3_gram3_checked box8434_3_gram6_checked

private def box8434_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_3_gram1_right.bind (run row8434Orientation.signs 29 0x6071769490748074714376916491437190714071703176a864a861a8b48791a4a8949874714343719841874190414031a1749174817471434371))).map Grid.toRows)
private def box8434_3_gram9_run0 : Option (Grid 12) := box8434_3_gram9_run0Rows.map Grid.ofRows
private theorem box8434_3_gram9_run0_eq : (box8434_3_gram1_right.bind (run row8434Orientation.signs 29 0x6071769490748074714376916491437190714071703176a864a861a8b48791a4a8949874714343719841874190414031a1749174817471434371)) = box8434_3_gram9_run0 := by decide +kernel

private theorem box8434_3_gram9_run : box8434_3_gram1_right.bind (run row8434Orientation.signs 29 0x6071769490748074714376916491437190714071703176a864a861a8b48791a4a8949874714343719841874190414031a1749174817471434371) = box8434_3_gram9_run0 :=
  box8434_3_gram9_run0_eq

private def box8434_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_3_gram9_run0 0 0 1 8 (101283405966416) false).map Grid.toRows)
private def box8434_3_gram9_left : Option (Grid 12) := box8434_3_gram9_leftRows.map Grid.ofRows
private theorem box8434_3_gram9_left_eq : splitChild? row8434Orientation.signs box8434_3_gram9_run0 0 0 1 8 (101283405966416) false = box8434_3_gram9_left := by decide +kernel

private def box8434_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_3_gram9_run0 0 0 1 8 (101283405966416) true).map Grid.toRows)
private def box8434_3_gram9_right : Option (Grid 12) := box8434_3_gram9_rightRows.map Grid.ofRows
private theorem box8434_3_gram9_right_eq : splitChild? row8434Orientation.signs box8434_3_gram9_run0 0 0 1 8 (101283405966416) true = box8434_3_gram9_right := by decide +kernel

private def box8434_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_3_gram9_left.bind (run row8434Orientation.signs 22 0x928182719261925151a07290219051b961a8a09782969286908691a451a4a894b184a1849874807187418031))).map Grid.toRows)
private def box8434_3_gram10_run0 : Option (Grid 12) := box8434_3_gram10_run0Rows.map Grid.ofRows
private theorem box8434_3_gram10_run0_eq : (box8434_3_gram9_left.bind (run row8434Orientation.signs 22 0x928182719261925151a07290219051b961a8a09782969286908691a451a4a894b184a1849874807187418031)) = box8434_3_gram10_run0 := by decide +kernel

private theorem box8434_3_gram10_run : box8434_3_gram9_left.bind (run row8434Orientation.signs 22 0x928182719261925151a07290219051b961a8a09782969286908691a451a4a894b184a1849874807187418031) = box8434_3_gram10_run0 :=
  box8434_3_gram10_run0_eq

def box8434_3_gram10 : Tree 12 := .close 22 0x928182719261925151a07290219051b961a8a09782969286908691a451a4a894b184a1849874807187418031
private theorem box8434_3_gram10_checked : box8434_3_gram10.checkToFrom row8434Orientation.signs (fun _ => false) box8434_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box8434_3_gram10_run (by decide +kernel)

private def box8434_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_3_gram9_right.bind (run row8434Orientation.signs 1 0x61a8))).map Grid.toRows)
private def box8434_3_gram11_run0 : Option (Grid 12) := box8434_3_gram11_run0Rows.map Grid.ofRows
private theorem box8434_3_gram11_run0_eq : (box8434_3_gram9_right.bind (run row8434Orientation.signs 1 0x61a8)) = box8434_3_gram11_run0 := by decide +kernel

private theorem box8434_3_gram11_run : box8434_3_gram9_right.bind (run row8434Orientation.signs 1 0x61a8) = box8434_3_gram11_run0 :=
  box8434_3_gram11_run0_eq

private def box8434_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_3_gram11_run0 0 0 1 7 (86624022596451) false).map Grid.toRows)
private def box8434_3_gram11_left : Option (Grid 12) := box8434_3_gram11_leftRows.map Grid.ofRows
private theorem box8434_3_gram11_left_eq : splitChild? row8434Orientation.signs box8434_3_gram11_run0 0 0 1 7 (86624022596451) false = box8434_3_gram11_left := by decide +kernel

private def box8434_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_3_gram11_run0 0 0 1 7 (86624022596451) true).map Grid.toRows)
private def box8434_3_gram11_right : Option (Grid 12) := box8434_3_gram11_rightRows.map Grid.ofRows
private theorem box8434_3_gram11_right_eq : splitChild? row8434Orientation.signs box8434_3_gram11_run0 0 0 1 7 (86624022596451) true = box8434_3_gram11_right := by decide +kernel

private def box8434_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_3_gram11_left.bind (run row8434Orientation.signs 22 0x9261925151a02190926061a860a8a0978096908691a451a4a8949874a1749074506280716071407187417031))).map Grid.toRows)
private def box8434_3_gram12_run0 : Option (Grid 12) := box8434_3_gram12_run0Rows.map Grid.ofRows
private theorem box8434_3_gram12_run0_eq : (box8434_3_gram11_left.bind (run row8434Orientation.signs 22 0x9261925151a02190926061a860a8a0978096908691a451a4a8949874a1749074506280716071407187417031)) = box8434_3_gram12_run0 := by decide +kernel

private theorem box8434_3_gram12_run : box8434_3_gram11_left.bind (run row8434Orientation.signs 22 0x9261925151a02190926061a860a8a0978096908691a451a4a8949874a1749074506280716071407187417031) = box8434_3_gram12_run0 :=
  box8434_3_gram12_run0_eq

def box8434_3_gram12 : Tree 12 := .close 22 0x9261925151a02190926061a860a8a0978096908691a451a4a8949874a1749074506280716071407187417031
private theorem box8434_3_gram12_checked : box8434_3_gram12.checkToFrom row8434Orientation.signs (fun _ => false) box8434_3_gram11_left = true :=
  Tree.checkToFrom_close_eq box8434_3_gram12_run (by decide +kernel)

private def box8434_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_3_gram11_right.bind (run row8434Orientation.signs 25 0x928182719261925151a072902190a09782969286908691a451a49874a1749074507471435062437180716071407187417031))).map Grid.toRows)
private def box8434_3_gram13_run0 : Option (Grid 12) := box8434_3_gram13_run0Rows.map Grid.ofRows
private theorem box8434_3_gram13_run0_eq : (box8434_3_gram11_right.bind (run row8434Orientation.signs 25 0x928182719261925151a072902190a09782969286908691a451a49874a1749074507471435062437180716071407187417031)) = box8434_3_gram13_run0 := by decide +kernel

private theorem box8434_3_gram13_run : box8434_3_gram11_right.bind (run row8434Orientation.signs 25 0x928182719261925151a072902190a09782969286908691a451a49874a1749074507471435062437180716071407187417031) = box8434_3_gram13_run0 :=
  box8434_3_gram13_run0_eq

def box8434_3_gram13 : Tree 12 := .close 25 0x928182719261925151a072902190a09782969286908691a451a49874a1749074507471435062437180716071407187417031
private theorem box8434_3_gram13_checked : box8434_3_gram13.checkToFrom row8434Orientation.signs (fun _ => false) box8434_3_gram11_right = true :=
  Tree.checkToFrom_close_eq box8434_3_gram13_run (by decide +kernel)

def box8434_3_gram11 : Tree 12 := .split 1 0x61a8 1 7 (86624022596451) box8434_3_gram12 box8434_3_gram13
private theorem box8434_3_gram11_checked : box8434_3_gram11.checkToFrom row8434Orientation.signs (fun _ => false) box8434_3_gram9_right = true :=
  Tree.checkToFrom_split_eq box8434_3_gram11_run box8434_3_gram11_left_eq box8434_3_gram11_right_eq box8434_3_gram12_checked box8434_3_gram13_checked

def box8434_3_gram9 : Tree 12 := .split 29 0x6071769490748074714376916491437190714071703176a864a861a8b48791a4a8949874714343719841874190414031a1749174817471434371 1 8 (101283405966416) box8434_3_gram10 box8434_3_gram11
private theorem box8434_3_gram9_checked : box8434_3_gram9.checkToFrom row8434Orientation.signs (fun _ => false) box8434_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box8434_3_gram9_run box8434_3_gram9_left_eq box8434_3_gram9_right_eq box8434_3_gram10_checked box8434_3_gram11_checked

def box8434_3_gram1 : Tree 12 := .split 2 0xa1846184 1 7 (67081718698506) box8434_3_gram2 box8434_3_gram9
private theorem box8434_3_gram1_checked : box8434_3_gram1.checkToFrom row8434Orientation.signs (fun _ => false) box8434_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box8434_3_gram1_run box8434_3_gram1_left_eq box8434_3_gram1_right_eq box8434_3_gram2_checked box8434_3_gram9_checked

private def box8434_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_3_gram0_right.bind (run row8434Orientation.signs 2 0xb1846184))).map Grid.toRows)
private def box8434_3_gram14_run0 : Option (Grid 12) := box8434_3_gram14_run0Rows.map Grid.ofRows
private theorem box8434_3_gram14_run0_eq : (box8434_3_gram0_right.bind (run row8434Orientation.signs 2 0xb1846184)) = box8434_3_gram14_run0 := by decide +kernel

private theorem box8434_3_gram14_run : box8434_3_gram0_right.bind (run row8434Orientation.signs 2 0xb1846184) = box8434_3_gram14_run0 :=
  box8434_3_gram14_run0_eq

private def box8434_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_3_gram14_run0 0 0 1 7 (67081718698506) false).map Grid.toRows)
private def box8434_3_gram14_left : Option (Grid 12) := box8434_3_gram14_leftRows.map Grid.ofRows
private theorem box8434_3_gram14_left_eq : splitChild? row8434Orientation.signs box8434_3_gram14_run0 0 0 1 7 (67081718698506) false = box8434_3_gram14_left := by decide +kernel

private def box8434_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_3_gram14_run0 0 0 1 7 (67081718698506) true).map Grid.toRows)
private def box8434_3_gram14_right : Option (Grid 12) := box8434_3_gram14_rightRows.map Grid.ofRows
private theorem box8434_3_gram14_right_eq : splitChild? row8434Orientation.signs box8434_3_gram14_run0 0 0 1 7 (67081718698506) true = box8434_3_gram14_right := by decide +kernel

private def box8434_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_3_gram14_left.bind (run row8434Orientation.signs 6 0xa04161a991a451a4a174a197))).map Grid.toRows)
private def box8434_3_gram15_run0 : Option (Grid 12) := box8434_3_gram15_run0Rows.map Grid.ofRows
private theorem box8434_3_gram15_run0_eq : (box8434_3_gram14_left.bind (run row8434Orientation.signs 6 0xa04161a991a451a4a174a197)) = box8434_3_gram15_run0 := by decide +kernel

private theorem box8434_3_gram15_run : box8434_3_gram14_left.bind (run row8434Orientation.signs 6 0xa04161a991a451a4a174a197) = box8434_3_gram15_run0 :=
  box8434_3_gram15_run0_eq

private def box8434_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_3_gram15_run0 0 0 1 8 (165608619307552) false).map Grid.toRows)
private def box8434_3_gram15_left : Option (Grid 12) := box8434_3_gram15_leftRows.map Grid.ofRows
private theorem box8434_3_gram15_left_eq : splitChild? row8434Orientation.signs box8434_3_gram15_run0 0 0 1 8 (165608619307552) false = box8434_3_gram15_left := by decide +kernel

private def box8434_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_3_gram15_run0 0 0 1 8 (165608619307552) true).map Grid.toRows)
private def box8434_3_gram15_right : Option (Grid 12) := box8434_3_gram15_rightRows.map Grid.ofRows
private theorem box8434_3_gram15_right_eq : splitChild? row8434Orientation.signs box8434_3_gram15_run0 0 0 1 8 (165608619307552) true = box8434_3_gram15_right := by decide +kernel

private def box8434_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_3_gram15_left.bind (run row8434Orientation.signs 1 0x61a8))).map Grid.toRows)
private def box8434_3_gram16_run0 : Option (Grid 12) := box8434_3_gram16_run0Rows.map Grid.ofRows
private theorem box8434_3_gram16_run0_eq : (box8434_3_gram15_left.bind (run row8434Orientation.signs 1 0x61a8)) = box8434_3_gram16_run0 := by decide +kernel

private theorem box8434_3_gram16_run : box8434_3_gram15_left.bind (run row8434Orientation.signs 1 0x61a8) = box8434_3_gram16_run0 :=
  box8434_3_gram16_run0_eq

private def box8434_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_3_gram16_run0 0 0 1 7 (41954991927574) false).map Grid.toRows)
private def box8434_3_gram16_left : Option (Grid 12) := box8434_3_gram16_leftRows.map Grid.ofRows
private theorem box8434_3_gram16_left_eq : splitChild? row8434Orientation.signs box8434_3_gram16_run0 0 0 1 7 (41954991927574) false = box8434_3_gram16_left := by decide +kernel

private def box8434_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_3_gram16_run0 0 0 1 7 (41954991927574) true).map Grid.toRows)
private def box8434_3_gram16_right : Option (Grid 12) := box8434_3_gram16_rightRows.map Grid.ofRows
private theorem box8434_3_gram16_right_eq : splitChild? row8434Orientation.signs box8434_3_gram16_run0 0 0 1 7 (41954991927574) true = box8434_3_gram16_right := by decide +kernel

private def box8434_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_3_gram16_left.bind (run row8434Orientation.signs 6 0x74b8b471b187b174b4878741))).map Grid.toRows)
private def box8434_3_gram17_run0 : Option (Grid 12) := box8434_3_gram17_run0Rows.map Grid.ofRows
private theorem box8434_3_gram17_run0_eq : (box8434_3_gram16_left.bind (run row8434Orientation.signs 6 0x74b8b471b187b174b4878741)) = box8434_3_gram17_run0 := by decide +kernel

private theorem box8434_3_gram17_run : box8434_3_gram16_left.bind (run row8434Orientation.signs 6 0x74b8b471b187b174b4878741) = box8434_3_gram17_run0 :=
  box8434_3_gram17_run0_eq

def box8434_3_gram17 : Tree 12 := .close 6 0x74b8b471b187b174b4878741
private theorem box8434_3_gram17_checked : box8434_3_gram17.checkToFrom row8434Orientation.signs (fun _ => false) box8434_3_gram16_left = true :=
  Tree.checkToFrom_close_eq box8434_3_gram17_run (by decide +kernel)

private def box8434_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_3_gram16_right.bind (run row8434Orientation.signs 21 0x60526591607151a0617061a8506250a1769165916071a841617061a891a4a174a0747691607140717031))).map Grid.toRows)
private def box8434_3_gram18_run0 : Option (Grid 12) := box8434_3_gram18_run0Rows.map Grid.ofRows
private theorem box8434_3_gram18_run0_eq : (box8434_3_gram16_right.bind (run row8434Orientation.signs 21 0x60526591607151a0617061a8506250a1769165916071a841617061a891a4a174a0747691607140717031)) = box8434_3_gram18_run0 := by decide +kernel

private theorem box8434_3_gram18_run : box8434_3_gram16_right.bind (run row8434Orientation.signs 21 0x60526591607151a0617061a8506250a1769165916071a841617061a891a4a174a0747691607140717031) = box8434_3_gram18_run0 :=
  box8434_3_gram18_run0_eq

def box8434_3_gram18 : Tree 12 := .close 21 0x60526591607151a0617061a8506250a1769165916071a841617061a891a4a174a0747691607140717031
private theorem box8434_3_gram18_checked : box8434_3_gram18.checkToFrom row8434Orientation.signs (fun _ => false) box8434_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box8434_3_gram18_run (by decide +kernel)

def box8434_3_gram16 : Tree 12 := .split 1 0x61a8 1 7 (41954991927574) box8434_3_gram17 box8434_3_gram18
private theorem box8434_3_gram16_checked : box8434_3_gram16.checkToFrom row8434Orientation.signs (fun _ => false) box8434_3_gram15_left = true :=
  Tree.checkToFrom_split_eq box8434_3_gram16_run box8434_3_gram16_left_eq box8434_3_gram16_right_eq box8434_3_gram17_checked box8434_3_gram18_checked

private def box8434_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_3_gram15_right.bind (run row8434Orientation.signs 8 0x65916174769151b961a8b487b1848741))).map Grid.toRows)
private def box8434_3_gram19_run0 : Option (Grid 12) := box8434_3_gram19_run0Rows.map Grid.ofRows
private theorem box8434_3_gram19_run0_eq : (box8434_3_gram15_right.bind (run row8434Orientation.signs 8 0x65916174769151b961a8b487b1848741)) = box8434_3_gram19_run0 := by decide +kernel

private theorem box8434_3_gram19_run : box8434_3_gram15_right.bind (run row8434Orientation.signs 8 0x65916174769151b961a8b487b1848741) = box8434_3_gram19_run0 :=
  box8434_3_gram19_run0_eq

private def box8434_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_3_gram19_run0 0 0 1 7 (41954991927574) false).map Grid.toRows)
private def box8434_3_gram19_left : Option (Grid 12) := box8434_3_gram19_leftRows.map Grid.ofRows
private theorem box8434_3_gram19_left_eq : splitChild? row8434Orientation.signs box8434_3_gram19_run0 0 0 1 7 (41954991927574) false = box8434_3_gram19_left := by decide +kernel

private def box8434_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_3_gram19_run0 0 0 1 7 (41954991927574) true).map Grid.toRows)
private def box8434_3_gram19_right : Option (Grid 12) := box8434_3_gram19_rightRows.map Grid.ofRows
private theorem box8434_3_gram19_right_eq : splitChild? row8434Orientation.signs box8434_3_gram19_run0 0 0 1 7 (41954991927574) true = box8434_3_gram19_right := by decide +kernel

private def box8434_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_3_gram19_left.bind (run row8434Orientation.signs 8 0xb184b174b471b198b4879874b1748741))).map Grid.toRows)
private def box8434_3_gram20_run0 : Option (Grid 12) := box8434_3_gram20_run0Rows.map Grid.ofRows
private theorem box8434_3_gram20_run0_eq : (box8434_3_gram19_left.bind (run row8434Orientation.signs 8 0xb184b174b471b198b4879874b1748741)) = box8434_3_gram20_run0 := by decide +kernel

private theorem box8434_3_gram20_run : box8434_3_gram19_left.bind (run row8434Orientation.signs 8 0xb184b174b471b198b4879874b1748741) = box8434_3_gram20_run0 :=
  box8434_3_gram20_run0_eq

def box8434_3_gram20 : Tree 12 := .close 8 0xb184b174b471b198b4879874b1748741
private theorem box8434_3_gram20_checked : box8434_3_gram20.checkToFrom row8434Orientation.signs (fun _ => false) box8434_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box8434_3_gram20_run (by decide +kernel)

private def box8434_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_3_gram19_right.bind (run row8434Orientation.signs 14 0x60526591509151a091a4a174a0749074607450745062607140717031))).map Grid.toRows)
private def box8434_3_gram21_run0 : Option (Grid 12) := box8434_3_gram21_run0Rows.map Grid.ofRows
private theorem box8434_3_gram21_run0_eq : (box8434_3_gram19_right.bind (run row8434Orientation.signs 14 0x60526591509151a091a4a174a0749074607450745062607140717031)) = box8434_3_gram21_run0 := by decide +kernel

private theorem box8434_3_gram21_run : box8434_3_gram19_right.bind (run row8434Orientation.signs 14 0x60526591509151a091a4a174a0749074607450745062607140717031) = box8434_3_gram21_run0 :=
  box8434_3_gram21_run0_eq

def box8434_3_gram21 : Tree 12 := .close 14 0x60526591509151a091a4a174a0749074607450745062607140717031
private theorem box8434_3_gram21_checked : box8434_3_gram21.checkToFrom row8434Orientation.signs (fun _ => false) box8434_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box8434_3_gram21_run (by decide +kernel)

def box8434_3_gram19 : Tree 12 := .split 8 0x65916174769151b961a8b487b1848741 1 7 (41954991927574) box8434_3_gram20 box8434_3_gram21
private theorem box8434_3_gram19_checked : box8434_3_gram19.checkToFrom row8434Orientation.signs (fun _ => false) box8434_3_gram15_right = true :=
  Tree.checkToFrom_split_eq box8434_3_gram19_run box8434_3_gram19_left_eq box8434_3_gram19_right_eq box8434_3_gram20_checked box8434_3_gram21_checked

def box8434_3_gram15 : Tree 12 := .split 6 0xa04161a991a451a4a174a197 1 8 (165608619307552) box8434_3_gram16 box8434_3_gram19
private theorem box8434_3_gram15_checked : box8434_3_gram15.checkToFrom row8434Orientation.signs (fun _ => false) box8434_3_gram14_left = true :=
  Tree.checkToFrom_split_eq box8434_3_gram15_run box8434_3_gram15_left_eq box8434_3_gram15_right_eq box8434_3_gram16_checked box8434_3_gram19_checked

private def box8434_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_3_gram14_right.bind (run row8434Orientation.signs 32 0x53a9a3976397a09791a451a49374a174a0749074507471434371907140717031403171434371714343717143437190414031a19793a49174a073714343717031))).map Grid.toRows)
private def box8434_3_gram22_run0 : Option (Grid 12) := box8434_3_gram22_run0Rows.map Grid.ofRows
private theorem box8434_3_gram22_run0_eq : (box8434_3_gram14_right.bind (run row8434Orientation.signs 32 0x53a9a3976397a09791a451a49374a174a0749074507471434371907140717031403171434371714343717143437190414031a19793a49174a073714343717031)) = box8434_3_gram22_run0 := by decide +kernel

private theorem box8434_3_gram22_run : box8434_3_gram14_right.bind (run row8434Orientation.signs 32 0x53a9a3976397a09791a451a49374a174a0749074507471434371907140717031403171434371714343717143437190414031a19793a49174a073714343717031) = box8434_3_gram22_run0 :=
  box8434_3_gram22_run0_eq

private def box8434_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_3_gram22_run0 0 0 1 8 (165608619307552) false).map Grid.toRows)
private def box8434_3_gram22_left : Option (Grid 12) := box8434_3_gram22_leftRows.map Grid.ofRows
private theorem box8434_3_gram22_left_eq : splitChild? row8434Orientation.signs box8434_3_gram22_run0 0 0 1 8 (165608619307552) false = box8434_3_gram22_left := by decide +kernel

private def box8434_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_3_gram22_run0 0 0 1 8 (165608619307552) true).map Grid.toRows)
private def box8434_3_gram22_right : Option (Grid 12) := box8434_3_gram22_rightRows.map Grid.ofRows
private theorem box8434_3_gram22_right_eq : splitChild? row8434Orientation.signs box8434_3_gram22_run0 0 0 1 8 (165608619307552) true = box8434_3_gram22_right := by decide +kernel

private def box8434_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_3_gram22_left.bind (run row8434Orientation.signs 2 0x769161a8))).map Grid.toRows)
private def box8434_3_gram23_run0 : Option (Grid 12) := box8434_3_gram23_run0Rows.map Grid.ofRows
private theorem box8434_3_gram23_run0_eq : (box8434_3_gram22_left.bind (run row8434Orientation.signs 2 0x769161a8)) = box8434_3_gram23_run0 := by decide +kernel

private theorem box8434_3_gram23_run : box8434_3_gram22_left.bind (run row8434Orientation.signs 2 0x769161a8) = box8434_3_gram23_run0 :=
  box8434_3_gram23_run0_eq

private def box8434_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_3_gram23_run0 0 0 1 8 (145780115578206) false).map Grid.toRows)
private def box8434_3_gram23_left : Option (Grid 12) := box8434_3_gram23_leftRows.map Grid.ofRows
private theorem box8434_3_gram23_left_eq : splitChild? row8434Orientation.signs box8434_3_gram23_run0 0 0 1 8 (145780115578206) false = box8434_3_gram23_left := by decide +kernel

private def box8434_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_3_gram23_run0 0 0 1 8 (145780115578206) true).map Grid.toRows)
private def box8434_3_gram23_right : Option (Grid 12) := box8434_3_gram23_rightRows.map Grid.ofRows
private theorem box8434_3_gram23_right_eq : splitChild? row8434Orientation.signs box8434_3_gram23_run0 0 0 1 8 (145780115578206) true = box8434_3_gram23_right := by decide +kernel

private def box8434_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_3_gram23_left.bind (run row8434Orientation.signs 19 0x745054a74075507454a3506260526591607151a075405320506276916591607161a8a89498a1))).map Grid.toRows)
private def box8434_3_gram24_run0 : Option (Grid 12) := box8434_3_gram24_run0Rows.map Grid.ofRows
private theorem box8434_3_gram24_run0_eq : (box8434_3_gram23_left.bind (run row8434Orientation.signs 19 0x745054a74075507454a3506260526591607151a075405320506276916591607161a8a89498a1)) = box8434_3_gram24_run0 := by decide +kernel

private theorem box8434_3_gram24_run : box8434_3_gram23_left.bind (run row8434Orientation.signs 19 0x745054a74075507454a3506260526591607151a075405320506276916591607161a8a89498a1) = box8434_3_gram24_run0 :=
  box8434_3_gram24_run0_eq

def box8434_3_gram24 : Tree 12 := .close 19 0x745054a74075507454a3506260526591607151a075405320506276916591607161a8a89498a1
private theorem box8434_3_gram24_checked : box8434_3_gram24.checkToFrom row8434Orientation.signs (fun _ => false) box8434_3_gram23_left = true :=
  Tree.checkToFrom_close_eq box8434_3_gram24_run (by decide +kernel)

private def box8434_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_3_gram23_right.bind (run row8434Orientation.signs 17 0x705454a35062659151a05310507450626591607151a07540506276916591607161a8))).map Grid.toRows)
private def box8434_3_gram25_run0 : Option (Grid 12) := box8434_3_gram25_run0Rows.map Grid.ofRows
private theorem box8434_3_gram25_run0_eq : (box8434_3_gram23_right.bind (run row8434Orientation.signs 17 0x705454a35062659151a05310507450626591607151a07540506276916591607161a8)) = box8434_3_gram25_run0 := by decide +kernel

private theorem box8434_3_gram25_run : box8434_3_gram23_right.bind (run row8434Orientation.signs 17 0x705454a35062659151a05310507450626591607151a07540506276916591607161a8) = box8434_3_gram25_run0 :=
  box8434_3_gram25_run0_eq

def box8434_3_gram25 : Tree 12 := .close 17 0x705454a35062659151a05310507450626591607151a07540506276916591607161a8
private theorem box8434_3_gram25_checked : box8434_3_gram25.checkToFrom row8434Orientation.signs (fun _ => false) box8434_3_gram23_right = true :=
  Tree.checkToFrom_close_eq box8434_3_gram25_run (by decide +kernel)

def box8434_3_gram23 : Tree 12 := .split 2 0x769161a8 1 8 (145780115578206) box8434_3_gram24 box8434_3_gram25
private theorem box8434_3_gram23_checked : box8434_3_gram23.checkToFrom row8434Orientation.signs (fun _ => false) box8434_3_gram22_left = true :=
  Tree.checkToFrom_split_eq box8434_3_gram23_run box8434_3_gram23_left_eq box8434_3_gram23_right_eq box8434_3_gram24_checked box8434_3_gram25_checked

private def box8434_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_3_gram22_right.bind (run row8434Orientation.signs 4 0x769151b961a8b184))).map Grid.toRows)
private def box8434_3_gram26_run0 : Option (Grid 12) := box8434_3_gram26_run0Rows.map Grid.ofRows
private theorem box8434_3_gram26_run0_eq : (box8434_3_gram22_right.bind (run row8434Orientation.signs 4 0x769151b961a8b184)) = box8434_3_gram26_run0 := by decide +kernel

private theorem box8434_3_gram26_run : box8434_3_gram22_right.bind (run row8434Orientation.signs 4 0x769151b961a8b184) = box8434_3_gram26_run0 :=
  box8434_3_gram26_run0_eq

private def box8434_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_3_gram26_run0 0 0 1 8 (185437123036898) false).map Grid.toRows)
private def box8434_3_gram26_left : Option (Grid 12) := box8434_3_gram26_leftRows.map Grid.ofRows
private theorem box8434_3_gram26_left_eq : splitChild? row8434Orientation.signs box8434_3_gram26_run0 0 0 1 8 (185437123036898) false = box8434_3_gram26_left := by decide +kernel

private def box8434_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_3_gram26_run0 0 0 1 8 (185437123036898) true).map Grid.toRows)
private def box8434_3_gram26_right : Option (Grid 12) := box8434_3_gram26_rightRows.map Grid.ofRows
private theorem box8434_3_gram26_right_eq : splitChild? row8434Orientation.signs box8434_3_gram26_run0 0 0 1 8 (185437123036898) true = box8434_3_gram26_right := by decide +kernel

private def box8434_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_3_gram26_left.bind (run row8434Orientation.signs 17 0x5470754054a75062659151a0754050626591607151a0506276916591607161a8a841))).map Grid.toRows)
private def box8434_3_gram27_run0 : Option (Grid 12) := box8434_3_gram27_run0Rows.map Grid.ofRows
private theorem box8434_3_gram27_run0_eq : (box8434_3_gram26_left.bind (run row8434Orientation.signs 17 0x5470754054a75062659151a0754050626591607151a0506276916591607161a8a841)) = box8434_3_gram27_run0 := by decide +kernel

private theorem box8434_3_gram27_run : box8434_3_gram26_left.bind (run row8434Orientation.signs 17 0x5470754054a75062659151a0754050626591607151a0506276916591607161a8a841) = box8434_3_gram27_run0 :=
  box8434_3_gram27_run0_eq

def box8434_3_gram27 : Tree 12 := .close 17 0x5470754054a75062659151a0754050626591607151a0506276916591607161a8a841
private theorem box8434_3_gram27_checked : box8434_3_gram27.checkToFrom row8434Orientation.signs (fun _ => false) box8434_3_gram26_left = true :=
  Tree.checkToFrom_close_eq box8434_3_gram27_run (by decide +kernel)

private def box8434_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_3_gram26_right.bind (run row8434Orientation.signs 9 0x659151b983a6b184769161a8b48787418341))).map Grid.toRows)
private def box8434_3_gram28_run0 : Option (Grid 12) := box8434_3_gram28_run0Rows.map Grid.ofRows
private theorem box8434_3_gram28_run0_eq : (box8434_3_gram26_right.bind (run row8434Orientation.signs 9 0x659151b983a6b184769161a8b48787418341)) = box8434_3_gram28_run0 := by decide +kernel

private theorem box8434_3_gram28_run : box8434_3_gram26_right.bind (run row8434Orientation.signs 9 0x659151b983a6b184769161a8b48787418341) = box8434_3_gram28_run0 :=
  box8434_3_gram28_run0_eq

private def box8434_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_3_gram28_run0 0 0 1 7 (86624022596451) false).map Grid.toRows)
private def box8434_3_gram28_left : Option (Grid 12) := box8434_3_gram28_leftRows.map Grid.ofRows
private theorem box8434_3_gram28_left_eq : splitChild? row8434Orientation.signs box8434_3_gram28_run0 0 0 1 7 (86624022596451) false = box8434_3_gram28_left := by decide +kernel

private def box8434_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_3_gram28_run0 0 0 1 7 (86624022596451) true).map Grid.toRows)
private def box8434_3_gram28_right : Option (Grid 12) := box8434_3_gram28_rightRows.map Grid.ofRows
private theorem box8434_3_gram28_right_eq : splitChild? row8434Orientation.signs box8434_3_gram28_run0 0 0 1 7 (86624022596451) true = box8434_3_gram28_right := by decide +kernel

private def box8434_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_3_gram28_left.bind (run row8434Orientation.signs 18 0x60526591509151a091a451a4a1746174a074907460745074506276916471607140717031))).map Grid.toRows)
private def box8434_3_gram29_run0 : Option (Grid 12) := box8434_3_gram29_run0Rows.map Grid.ofRows
private theorem box8434_3_gram29_run0_eq : (box8434_3_gram28_left.bind (run row8434Orientation.signs 18 0x60526591509151a091a451a4a1746174a074907460745074506276916471607140717031)) = box8434_3_gram29_run0 := by decide +kernel

private theorem box8434_3_gram29_run : box8434_3_gram28_left.bind (run row8434Orientation.signs 18 0x60526591509151a091a451a4a1746174a074907460745074506276916471607140717031) = box8434_3_gram29_run0 :=
  box8434_3_gram29_run0_eq

def box8434_3_gram29 : Tree 12 := .close 18 0x60526591509151a091a451a4a1746174a074907460745074506276916471607140717031
private theorem box8434_3_gram29_checked : box8434_3_gram29.checkToFrom row8434Orientation.signs (fun _ => false) box8434_3_gram28_left = true :=
  Tree.checkToFrom_close_eq box8434_3_gram29_run (by decide +kernel)

private def box8434_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_3_gram28_right.bind (run row8434Orientation.signs 21 0x50626591609150919071703151a061a8a09791a451a4a1749074a8437143509183714371907140717031))).map Grid.toRows)
private def box8434_3_gram30_run0 : Option (Grid 12) := box8434_3_gram30_run0Rows.map Grid.ofRows
private theorem box8434_3_gram30_run0_eq : (box8434_3_gram28_right.bind (run row8434Orientation.signs 21 0x50626591609150919071703151a061a8a09791a451a4a1749074a8437143509183714371907140717031)) = box8434_3_gram30_run0 := by decide +kernel

private theorem box8434_3_gram30_run : box8434_3_gram28_right.bind (run row8434Orientation.signs 21 0x50626591609150919071703151a061a8a09791a451a4a1749074a8437143509183714371907140717031) = box8434_3_gram30_run0 :=
  box8434_3_gram30_run0_eq

def box8434_3_gram30 : Tree 12 := .close 21 0x50626591609150919071703151a061a8a09791a451a4a1749074a8437143509183714371907140717031
private theorem box8434_3_gram30_checked : box8434_3_gram30.checkToFrom row8434Orientation.signs (fun _ => false) box8434_3_gram28_right = true :=
  Tree.checkToFrom_close_eq box8434_3_gram30_run (by decide +kernel)

def box8434_3_gram28 : Tree 12 := .split 9 0x659151b983a6b184769161a8b48787418341 1 7 (86624022596451) box8434_3_gram29 box8434_3_gram30
private theorem box8434_3_gram28_checked : box8434_3_gram28.checkToFrom row8434Orientation.signs (fun _ => false) box8434_3_gram26_right = true :=
  Tree.checkToFrom_split_eq box8434_3_gram28_run box8434_3_gram28_left_eq box8434_3_gram28_right_eq box8434_3_gram29_checked box8434_3_gram30_checked

def box8434_3_gram26 : Tree 12 := .split 4 0x769151b961a8b184 1 8 (185437123036898) box8434_3_gram27 box8434_3_gram28
private theorem box8434_3_gram26_checked : box8434_3_gram26.checkToFrom row8434Orientation.signs (fun _ => false) box8434_3_gram22_right = true :=
  Tree.checkToFrom_split_eq box8434_3_gram26_run box8434_3_gram26_left_eq box8434_3_gram26_right_eq box8434_3_gram27_checked box8434_3_gram28_checked

def box8434_3_gram22 : Tree 12 := .split 32 0x53a9a3976397a09791a451a49374a174a0749074507471434371907140717031403171434371714343717143437190414031a19793a49174a073714343717031 1 8 (165608619307552) box8434_3_gram23 box8434_3_gram26
private theorem box8434_3_gram22_checked : box8434_3_gram22.checkToFrom row8434Orientation.signs (fun _ => false) box8434_3_gram14_right = true :=
  Tree.checkToFrom_split_eq box8434_3_gram22_run box8434_3_gram22_left_eq box8434_3_gram22_right_eq box8434_3_gram23_checked box8434_3_gram26_checked

def box8434_3_gram14 : Tree 12 := .split 2 0xb1846184 1 7 (67081718698506) box8434_3_gram15 box8434_3_gram22
private theorem box8434_3_gram14_checked : box8434_3_gram14.checkToFrom row8434Orientation.signs (fun _ => false) box8434_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box8434_3_gram14_run box8434_3_gram14_left_eq box8434_3_gram14_right_eq box8434_3_gram15_checked box8434_3_gram22_checked

def box8434_3_gram0 : Tree 12 := .split 18 0x21303210714343712130321075b954b976a864a887a6b495987481748074403121303210 1 8 (125951611848860) box8434_3_gram1 box8434_3_gram14
private theorem box8434_3_gram0_checked : box8434_3_gram0.checkToFrom row8434Orientation.signs (fun _ => false) box8434_3_start = true :=
  Tree.checkToFrom_split_eq box8434_3_gram0_run box8434_3_gram0_left_eq box8434_3_gram0_right_eq box8434_3_gram1_checked box8434_3_gram14_checked

def box8434_3 : CoherenceTree 12 := .box box8434_3_gram0

theorem box8434_3_checked : box8434_3.withAngles row8434Pattern row8434Orientation.signs row8434Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8434Pattern) (s := row8434Orientation.signs) (cuts := row8434Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box8434_3_gram0)
    box8434_3_start_eq box8434_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
