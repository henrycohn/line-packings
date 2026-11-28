module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_25_gram1894_run : box27686_25_gram1893_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1893_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1893_left

private def box27686_25_gram1894_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1893_left 0 0 1 7 (-61157902896872) false).map Grid.toRows)
private def box27686_25_gram1894_left : Option (Grid 12) := box27686_25_gram1894_leftRows.map Grid.ofRows
private theorem box27686_25_gram1894_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1893_left 0 0 1 7 (-61157902896872) false = box27686_25_gram1894_left := by decide +kernel

private def box27686_25_gram1894_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1893_left 0 0 1 7 (-61157902896872) true).map Grid.toRows)
private def box27686_25_gram1894_right : Option (Grid 12) := box27686_25_gram1894_rightRows.map Grid.ofRows
private theorem box27686_25_gram1894_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1893_left 0 0 1 7 (-61157902896872) true = box27686_25_gram1894_right := by decide +kernel

private def box27686_25_gram1895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1894_left.bind (run row27686Orientation.signs 7 0x6372973140313270914343717031))).map Grid.toRows)
private def box27686_25_gram1895_run0 : Option (Grid 12) := box27686_25_gram1895_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1895_run0_eq : (box27686_25_gram1894_left.bind (run row27686Orientation.signs 7 0x6372973140313270914343717031)) = box27686_25_gram1895_run0 := by decide +kernel

private theorem box27686_25_gram1895_run : box27686_25_gram1894_left.bind (run row27686Orientation.signs 7 0x6372973140313270914343717031) = box27686_25_gram1895_run0 :=
  box27686_25_gram1895_run0_eq

private def box27686_25_gram1895_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1895_run0 0 0 1 10 (128847213238437) false).map Grid.toRows)
private def box27686_25_gram1895_left : Option (Grid 12) := box27686_25_gram1895_leftRows.map Grid.ofRows
private theorem box27686_25_gram1895_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1895_run0 0 0 1 10 (128847213238437) false = box27686_25_gram1895_left := by decide +kernel

private def box27686_25_gram1895_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1895_run0 0 0 1 10 (128847213238437) true).map Grid.toRows)
private def box27686_25_gram1895_right : Option (Grid 12) := box27686_25_gram1895_rightRows.map Grid.ofRows
private theorem box27686_25_gram1895_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1895_run0 0 0 1 10 (128847213238437) true = box27686_25_gram1895_right := by decide +kernel

private def box27686_25_gram1896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1895_left.bind (run row27686Orientation.signs 22 0x807387a1847181939840807384718493705150319840817380735073537184a7a67587a387a175a1a471a371))).map Grid.toRows)
private def box27686_25_gram1896_run0 : Option (Grid 12) := box27686_25_gram1896_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1896_run0_eq : (box27686_25_gram1895_left.bind (run row27686Orientation.signs 22 0x807387a1847181939840807384718493705150319840817380735073537184a7a67587a387a175a1a471a371)) = box27686_25_gram1896_run0 := by decide +kernel

private theorem box27686_25_gram1896_run : box27686_25_gram1895_left.bind (run row27686Orientation.signs 22 0x807387a1847181939840807384718493705150319840817380735073537184a7a67587a387a175a1a471a371) = box27686_25_gram1896_run0 :=
  box27686_25_gram1896_run0_eq

private def box27686_25_gram1896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1896_run0 0 0 3 7 (49200994107061) false).map Grid.toRows)
private def box27686_25_gram1896_left : Option (Grid 12) := box27686_25_gram1896_leftRows.map Grid.ofRows
private theorem box27686_25_gram1896_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1896_run0 0 0 3 7 (49200994107061) false = box27686_25_gram1896_left := by decide +kernel

private def box27686_25_gram1896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1896_run0 0 0 3 7 (49200994107061) true).map Grid.toRows)
private def box27686_25_gram1896_right : Option (Grid 12) := box27686_25_gram1896_rightRows.map Grid.ofRows
private theorem box27686_25_gram1896_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1896_run0 0 0 3 7 (49200994107061) true = box27686_25_gram1896_right := by decide +kernel

private def box27686_25_gram1897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1896_left.bind (run row27686Orientation.signs 32 0x21656182826186b996b896a561a598a38193827396719571a62186213270a9409740914061a598a397839873a2738273527381732173a073a6537653904363527051503140313270a940974087a3a9835273a0739143a3715371437170313270))).map Grid.toRows)
private def box27686_25_gram1897_run0 : Option (Grid 12) := box27686_25_gram1897_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1897_run0_eq : (box27686_25_gram1896_left.bind (run row27686Orientation.signs 32 0x21656182826186b996b896a561a598a38193827396719571a62186213270a9409740914061a598a397839873a2738273527381732173a073a6537653904363527051503140313270a940974087a3a9835273a0739143a3715371437170313270)) = box27686_25_gram1897_run0 := by decide +kernel

private def box27686_25_gram1897_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1897_run0.bind (run row27686Orientation.signs 16 0x21656182826186b996b896a561a598a38193827396719571a62186213270a940))).map Grid.toRows)
private def box27686_25_gram1897_run32 : Option (Grid 12) := box27686_25_gram1897_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1897_run32_eq : (box27686_25_gram1897_run0.bind (run row27686Orientation.signs 16 0x21656182826186b996b896a561a598a38193827396719571a62186213270a940)) = box27686_25_gram1897_run32 := by decide +kernel

private theorem box27686_25_gram1897_run : box27686_25_gram1896_left.bind (run row27686Orientation.signs 48 0x21656182826186b996b896a561a598a38193827396719571a62186213270a9409740914061a598a397839873a2738273527381732173a073a6537653904363527051503140313270a940974087a3a9835273a0739143a3715371437170313270) = box27686_25_gram1897_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x21656182826186b996b896a561a598a38193827396719571a62186213270a9409740914061a598a397839873a2738273527381732173a073a6537653904363527051503140313270a940974087a3a9835273a0739143a3715371437170313270 box27686_25_gram1897_run0_eq (box27686_25_gram1897_run32_eq)

def box27686_25_gram1897 : Tree 12 := .close 48 0x21656182826186b996b896a561a598a38193827396719571a62186213270a9409740914061a598a397839873a2738273527381732173a073a6537653904363527051503140313270a940974087a3a9835273a0739143a3715371437170313270
private theorem box27686_25_gram1897_checked : box27686_25_gram1897.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1896_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1897_run (by decide +kernel)

private def box27686_25_gram1898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1896_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b896a561a598a396a3819363529571a6218621a9409740914061a59783a273827352732173a6537653904363524031327087a38193a9835273a0739143a371637153714371703132709840))).map Grid.toRows)
private def box27686_25_gram1898_run0 : Option (Grid 12) := box27686_25_gram1898_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1898_run0_eq : (box27686_25_gram1896_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b896a561a598a396a3819363529571a6218621a9409740914061a59783a273827352732173a6537653904363524031327087a38193a9835273a0739143a371637153714371703132709840)) = box27686_25_gram1898_run0 := by decide +kernel

private def box27686_25_gram1898_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1898_run0.bind (run row27686Orientation.signs 11 0x98b696718621762186b996b896a561a598a396a38193))).map Grid.toRows)
private def box27686_25_gram1898_run32 : Option (Grid 12) := box27686_25_gram1898_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1898_run32_eq : (box27686_25_gram1898_run0.bind (run row27686Orientation.signs 11 0x98b696718621762186b996b896a561a598a396a38193)) = box27686_25_gram1898_run32 := by decide +kernel

private theorem box27686_25_gram1898_run : box27686_25_gram1896_right.bind (run row27686Orientation.signs 43 0x98b696718621762186b996b896a561a598a396a3819363529571a6218621a9409740914061a59783a273827352732173a6537653904363524031327087a38193a9835273a0739143a371637153714371703132709840) = box27686_25_gram1898_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x98b696718621762186b996b896a561a598a396a3819363529571a6218621a9409740914061a59783a273827352732173a6537653904363524031327087a38193a9835273a0739143a371637153714371703132709840 box27686_25_gram1898_run0_eq (box27686_25_gram1898_run32_eq)

def box27686_25_gram1898 : Tree 12 := .close 43 0x98b696718621762186b996b896a561a598a396a3819363529571a6218621a9409740914061a59783a273827352732173a6537653904363524031327087a38193a9835273a0739143a371637153714371703132709840
private theorem box27686_25_gram1898_checked : box27686_25_gram1898.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1896_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1898_run (by decide +kernel)

def box27686_25_gram1896 : Tree 12 := .split 22 0x807387a1847181939840807384718493705150319840817380735073537184a7a67587a387a175a1a471a371 3 7 (49200994107061) box27686_25_gram1897 box27686_25_gram1898
private theorem box27686_25_gram1896_checked : box27686_25_gram1896.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1895_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1896_run box27686_25_gram1896_left_eq box27686_25_gram1896_right_eq box27686_25_gram1897_checked box27686_25_gram1898_checked

private def box27686_25_gram1899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1895_right.bind (run row27686Orientation.signs 3 0x87a175a1a471))).map Grid.toRows)
private def box27686_25_gram1899_run0 : Option (Grid 12) := box27686_25_gram1899_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1899_run0_eq : (box27686_25_gram1895_right.bind (run row27686Orientation.signs 3 0x87a175a1a471)) = box27686_25_gram1899_run0 := by decide +kernel

private theorem box27686_25_gram1899_run : box27686_25_gram1895_right.bind (run row27686Orientation.signs 3 0x87a175a1a471) = box27686_25_gram1899_run0 :=
  box27686_25_gram1899_run0_eq

private def box27686_25_gram1899_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1899_run0 0 0 3 7 (49200994107061) false).map Grid.toRows)
private def box27686_25_gram1899_left : Option (Grid 12) := box27686_25_gram1899_leftRows.map Grid.ofRows
private theorem box27686_25_gram1899_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1899_run0 0 0 3 7 (49200994107061) false = box27686_25_gram1899_left := by decide +kernel

private def box27686_25_gram1899_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1899_run0 0 0 3 7 (49200994107061) true).map Grid.toRows)
private def box27686_25_gram1899_right : Option (Grid 12) := box27686_25_gram1899_rightRows.map Grid.ofRows
private theorem box27686_25_gram1899_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1899_run0 0 0 3 7 (49200994107061) true = box27686_25_gram1899_right := by decide +kernel

private def box27686_25_gram1900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1899_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b661a59671a62186217621984061a5819384719731a62198409740914061a58493a2738273817321738073a653765391439043635282a1847140313270984084a743a787a380a352732173a073a3715371437170313270))).map Grid.toRows)
private def box27686_25_gram1900_run0 : Option (Grid 12) := box27686_25_gram1900_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1900_run0_eq : (box27686_25_gram1899_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b661a59671a62186217621984061a5819384719731a62198409740914061a58493a2738273817321738073a653765391439043635282a1847140313270984084a743a787a380a352732173a073a3715371437170313270)) = box27686_25_gram1900_run0 := by decide +kernel

private def box27686_25_gram1900_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1900_run0.bind (run row27686Orientation.signs 17 0x81628132826186b996b898b661a59671a62186217621984061a5819384719731a621))).map Grid.toRows)
private def box27686_25_gram1900_run32 : Option (Grid 12) := box27686_25_gram1900_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1900_run32_eq : (box27686_25_gram1900_run0.bind (run row27686Orientation.signs 17 0x81628132826186b996b898b661a59671a62186217621984061a5819384719731a621)) = box27686_25_gram1900_run32 := by decide +kernel

private theorem box27686_25_gram1900_run : box27686_25_gram1899_left.bind (run row27686Orientation.signs 49 0x81628132826186b996b898b661a59671a62186217621984061a5819384719731a62198409740914061a58493a2738273817321738073a653765391439043635282a1847140313270984084a743a787a380a352732173a073a3715371437170313270) = box27686_25_gram1900_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x81628132826186b996b898b661a59671a62186217621984061a5819384719731a62198409740914061a58493a2738273817321738073a653765391439043635282a1847140313270984084a743a787a380a352732173a073a3715371437170313270 box27686_25_gram1900_run0_eq (box27686_25_gram1900_run32_eq)

def box27686_25_gram1900 : Tree 12 := .close 49 0x81628132826186b996b898b661a59671a62186217621984061a5819384719731a62198409740914061a58493a2738273817321738073a653765391439043635282a1847140313270984084a743a787a380a352732173a073a3715371437170313270
private theorem box27686_25_gram1900_checked : box27686_25_gram1900.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1899_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1900_run (by decide +kernel)

private def box27686_25_gram1901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1899_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b861a59671a62186217621984061a581938471a62198409740914061a58493a2738273817321738073a6537653914390436352847140313270984084a743a787a352738073a371537170313270))).map Grid.toRows)
private def box27686_25_gram1901_run0 : Option (Grid 12) := box27686_25_gram1901_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1901_run0_eq : (box27686_25_gram1899_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b861a59671a62186217621984061a581938471a62198409740914061a58493a2738273817321738073a6537653914390436352847140313270984084a743a787a352738073a371537170313270)) = box27686_25_gram1901_run0 := by decide +kernel

private def box27686_25_gram1901_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1901_run0.bind (run row27686Orientation.signs 12 0x98b696718621762186b996b861a59671a621862176219840))).map Grid.toRows)
private def box27686_25_gram1901_run32 : Option (Grid 12) := box27686_25_gram1901_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1901_run32_eq : (box27686_25_gram1901_run0.bind (run row27686Orientation.signs 12 0x98b696718621762186b996b861a59671a621862176219840)) = box27686_25_gram1901_run32 := by decide +kernel

private theorem box27686_25_gram1901_run : box27686_25_gram1899_right.bind (run row27686Orientation.signs 44 0x98b696718621762186b996b861a59671a62186217621984061a581938471a62198409740914061a58493a2738273817321738073a6537653914390436352847140313270984084a743a787a352738073a371537170313270) = box27686_25_gram1901_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x98b696718621762186b996b861a59671a62186217621984061a581938471a62198409740914061a58493a2738273817321738073a6537653914390436352847140313270984084a743a787a352738073a371537170313270 box27686_25_gram1901_run0_eq (box27686_25_gram1901_run32_eq)

def box27686_25_gram1901 : Tree 12 := .close 44 0x98b696718621762186b996b861a59671a62186217621984061a581938471a62198409740914061a58493a2738273817321738073a6537653914390436352847140313270984084a743a787a352738073a371537170313270
private theorem box27686_25_gram1901_checked : box27686_25_gram1901.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1899_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1901_run (by decide +kernel)

def box27686_25_gram1899 : Tree 12 := .split 3 0x87a175a1a471 3 7 (49200994107061) box27686_25_gram1900 box27686_25_gram1901
private theorem box27686_25_gram1899_checked : box27686_25_gram1899.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1895_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1899_run box27686_25_gram1899_left_eq box27686_25_gram1899_right_eq box27686_25_gram1900_checked box27686_25_gram1901_checked

def box27686_25_gram1895 : Tree 12 := .split 7 0x6372973140313270914343717031 1 10 (128847213238437) box27686_25_gram1896 box27686_25_gram1899
private theorem box27686_25_gram1895_checked : box27686_25_gram1895.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1894_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1895_run box27686_25_gram1895_left_eq box27686_25_gram1895_right_eq box27686_25_gram1896_checked box27686_25_gram1899_checked

private def box27686_25_gram1902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1894_right.bind (run row27686Orientation.signs 5 0x63725371327075a17031))).map Grid.toRows)
private def box27686_25_gram1902_run0 : Option (Grid 12) := box27686_25_gram1902_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1902_run0_eq : (box27686_25_gram1894_right.bind (run row27686Orientation.signs 5 0x63725371327075a17031)) = box27686_25_gram1902_run0 := by decide +kernel

private theorem box27686_25_gram1902_run : box27686_25_gram1894_right.bind (run row27686Orientation.signs 5 0x63725371327075a17031) = box27686_25_gram1902_run0 :=
  box27686_25_gram1902_run0_eq

private def box27686_25_gram1902_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1902_run0 0 0 1 10 (128847213238437) false).map Grid.toRows)
private def box27686_25_gram1902_left : Option (Grid 12) := box27686_25_gram1902_leftRows.map Grid.ofRows
private theorem box27686_25_gram1902_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1902_run0 0 0 1 10 (128847213238437) false = box27686_25_gram1902_left := by decide +kernel

private def box27686_25_gram1902_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1902_run0 0 0 1 10 (128847213238437) true).map Grid.toRows)
private def box27686_25_gram1902_right : Option (Grid 12) := box27686_25_gram1902_rightRows.map Grid.ofRows
private theorem box27686_25_gram1902_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1902_run0 0 0 1 10 (128847213238437) true = box27686_25_gram1902_right := by decide +kernel

private def box27686_25_gram1903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1902_left.bind (run row27686Orientation.signs 16 0x527387a17051327050737051507353717051403143a787a3507375a1a471a371))).map Grid.toRows)
private def box27686_25_gram1903_run0 : Option (Grid 12) := box27686_25_gram1903_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1903_run0_eq : (box27686_25_gram1902_left.bind (run row27686Orientation.signs 16 0x527387a17051327050737051507353717051403143a787a3507375a1a471a371)) = box27686_25_gram1903_run0 := by decide +kernel

private theorem box27686_25_gram1903_run : box27686_25_gram1902_left.bind (run row27686Orientation.signs 16 0x527387a17051327050737051507353717051403143a787a3507375a1a471a371) = box27686_25_gram1903_run0 :=
  box27686_25_gram1903_run0_eq

private def box27686_25_gram1903_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1903_run0 0 0 3 7 (49200994107061) false).map Grid.toRows)
private def box27686_25_gram1903_left : Option (Grid 12) := box27686_25_gram1903_leftRows.map Grid.ofRows
private theorem box27686_25_gram1903_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1903_run0 0 0 3 7 (49200994107061) false = box27686_25_gram1903_left := by decide +kernel

private def box27686_25_gram1903_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1903_run0 0 0 3 7 (49200994107061) true).map Grid.toRows)
private def box27686_25_gram1903_right : Option (Grid 12) := box27686_25_gram1903_rightRows.map Grid.ofRows
private theorem box27686_25_gram1903_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1903_run0 0 0 3 7 (49200994107061) true = box27686_25_gram1903_right := by decide +kernel

private def box27686_25_gram1904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1903_left.bind (run row27686Orientation.signs 32 0x10838173807281628732826186b996b86175817387a196719731862176219840914061a58493978382738173217380739143904387a184714031a6213270984084a743a761a587a3a273817321738073a65376536352a3715371437170313270))).map Grid.toRows)
private def box27686_25_gram1904_run0 : Option (Grid 12) := box27686_25_gram1904_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1904_run0_eq : (box27686_25_gram1903_left.bind (run row27686Orientation.signs 32 0x10838173807281628732826186b996b86175817387a196719731862176219840914061a58493978382738173217380739143904387a184714031a6213270984084a743a761a587a3a273817321738073a65376536352a3715371437170313270)) = box27686_25_gram1904_run0 := by decide +kernel

private def box27686_25_gram1904_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1904_run0.bind (run row27686Orientation.signs 16 0x10838173807281628732826186b996b86175817387a196719731862176219840))).map Grid.toRows)
private def box27686_25_gram1904_run32 : Option (Grid 12) := box27686_25_gram1904_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1904_run32_eq : (box27686_25_gram1904_run0.bind (run row27686Orientation.signs 16 0x10838173807281628732826186b996b86175817387a196719731862176219840)) = box27686_25_gram1904_run32 := by decide +kernel

private theorem box27686_25_gram1904_run : box27686_25_gram1903_left.bind (run row27686Orientation.signs 48 0x10838173807281628732826186b996b86175817387a196719731862176219840914061a58493978382738173217380739143904387a184714031a6213270984084a743a761a587a3a273817321738073a65376536352a3715371437170313270) = box27686_25_gram1904_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x10838173807281628732826186b996b86175817387a196719731862176219840914061a58493978382738173217380739143904387a184714031a6213270984084a743a761a587a3a273817321738073a65376536352a3715371437170313270 box27686_25_gram1904_run0_eq (box27686_25_gram1904_run32_eq)

def box27686_25_gram1904 : Tree 12 := .close 48 0x10838173807281628732826186b996b86175817387a196719731862176219840914061a58493978382738173217380739143904387a184714031a6213270984084a743a761a587a3a273817321738073a65376536352a3715371437170313270
private theorem box27686_25_gram1904_checked : box27686_25_gram1904.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1903_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1904_run (by decide +kernel)

private def box27686_25_gram1905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1903_right.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b861759671973186217621984061a584939783827381732173807376539143904387a184714031a6213270984084a743a761a587a3a273817321738073a6536352a3715371437170313270))).map Grid.toRows)
private def box27686_25_gram1905_run0 : Option (Grid 12) := box27686_25_gram1905_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1905_run0_eq : (box27686_25_gram1903_right.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b861759671973186217621984061a584939783827381732173807376539143904387a184714031a6213270984084a743a761a587a3a273817321738073a6536352a3715371437170313270)) = box27686_25_gram1905_run0 := by decide +kernel

private def box27686_25_gram1905_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1905_run0.bind (run row27686Orientation.signs 14 0x608280726072768160818261862186b996b861759671973186217621))).map Grid.toRows)
private def box27686_25_gram1905_run32 : Option (Grid 12) := box27686_25_gram1905_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1905_run32_eq : (box27686_25_gram1905_run0.bind (run row27686Orientation.signs 14 0x608280726072768160818261862186b996b861759671973186217621)) = box27686_25_gram1905_run32 := by decide +kernel

private theorem box27686_25_gram1905_run : box27686_25_gram1903_right.bind (run row27686Orientation.signs 46 0x608280726072768160818261862186b996b861759671973186217621984061a584939783827381732173807376539143904387a184714031a6213270984084a743a761a587a3a273817321738073a6536352a3715371437170313270) = box27686_25_gram1905_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x608280726072768160818261862186b996b861759671973186217621984061a584939783827381732173807376539143904387a184714031a6213270984084a743a761a587a3a273817321738073a6536352a3715371437170313270 box27686_25_gram1905_run0_eq (box27686_25_gram1905_run32_eq)

def box27686_25_gram1905 : Tree 12 := .close 46 0x608280726072768160818261862186b996b861759671973186217621984061a584939783827381732173807376539143904387a184714031a6213270984084a743a761a587a3a273817321738073a6536352a3715371437170313270
private theorem box27686_25_gram1905_checked : box27686_25_gram1905.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1903_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1905_run (by decide +kernel)

def box27686_25_gram1903 : Tree 12 := .split 16 0x527387a17051327050737051507353717051403143a787a3507375a1a471a371 3 7 (49200994107061) box27686_25_gram1904 box27686_25_gram1905
private theorem box27686_25_gram1903_checked : box27686_25_gram1903.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1902_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1903_run box27686_25_gram1903_left_eq box27686_25_gram1903_right_eq box27686_25_gram1904_checked box27686_25_gram1905_checked

private def box27686_25_gram1906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1902_right.bind (run row27686Orientation.signs 32 0x61a576536352a62161a5a27352732173a621327061a57051a62161a5a27321735073a621327061a5a27321737051a621327061a5a27321735073a6536352705150313270527353717051507387a175a1a471a371))).map Grid.toRows)
private def box27686_25_gram1906_run0 : Option (Grid 12) := box27686_25_gram1906_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1906_run0_eq : (box27686_25_gram1902_right.bind (run row27686Orientation.signs 32 0x61a576536352a62161a5a27352732173a621327061a57051a62161a5a27321735073a621327061a5a27321737051a621327061a5a27321735073a6536352705150313270527353717051507387a175a1a471a371)) = box27686_25_gram1906_run0 := by decide +kernel

private def box27686_25_gram1906_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1906_run0.bind (run row27686Orientation.signs 10 0x61a576536352a62161a5a27352732173a6213270))).map Grid.toRows)
private def box27686_25_gram1906_run32 : Option (Grid 12) := box27686_25_gram1906_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1906_run32_eq : (box27686_25_gram1906_run0.bind (run row27686Orientation.signs 10 0x61a576536352a62161a5a27352732173a6213270)) = box27686_25_gram1906_run32 := by decide +kernel

private theorem box27686_25_gram1906_run : box27686_25_gram1902_right.bind (run row27686Orientation.signs 42 0x61a576536352a62161a5a27352732173a621327061a57051a62161a5a27321735073a621327061a5a27321737051a621327061a5a27321735073a6536352705150313270527353717051507387a175a1a471a371) = box27686_25_gram1906_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x61a576536352a62161a5a27352732173a621327061a57051a62161a5a27321735073a621327061a5a27321737051a621327061a5a27321735073a6536352705150313270527353717051507387a175a1a471a371 box27686_25_gram1906_run0_eq (box27686_25_gram1906_run32_eq)

private def box27686_25_gram1906_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1906_run32 0 0 3 7 (49200994107061) false).map Grid.toRows)
private def box27686_25_gram1906_left : Option (Grid 12) := box27686_25_gram1906_leftRows.map Grid.ofRows
private theorem box27686_25_gram1906_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1906_run32 0 0 3 7 (49200994107061) false = box27686_25_gram1906_left := by decide +kernel

private def box27686_25_gram1906_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1906_run32 0 0 3 7 (49200994107061) true).map Grid.toRows)
private def box27686_25_gram1906_right : Option (Grid 12) := box27686_25_gram1906_rightRows.map Grid.ofRows
private theorem box27686_25_gram1906_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1906_run32 0 0 3 7 (49200994107061) true = box27686_25_gram1906_right := by decide +kernel

private def box27686_25_gram1907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1906_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984086b996b884a798b661a5217387a196719731a6218621762132709840914061a5a27382738173217380739143904382a170514031a621327084a743a7617587a3a27321735073a3714371703176213270))).map Grid.toRows)
private def box27686_25_gram1907_run0 : Option (Grid 12) := box27686_25_gram1907_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1907_run0_eq : (box27686_25_gram1906_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984086b996b884a798b661a5217387a196719731a6218621762132709840914061a5a27382738173217380739143904382a170514031a621327084a743a7617587a3a27321735073a3714371703176213270)) = box27686_25_gram1907_run0 := by decide +kernel

private def box27686_25_gram1907_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1907_run0.bind (run row27686Orientation.signs 15 0x86b996b898b6967186217621984086b996b884a798b661a5217387a19671))).map Grid.toRows)
private def box27686_25_gram1907_run32 : Option (Grid 12) := box27686_25_gram1907_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1907_run32_eq : (box27686_25_gram1907_run0.bind (run row27686Orientation.signs 15 0x86b996b898b6967186217621984086b996b884a798b661a5217387a19671)) = box27686_25_gram1907_run32 := by decide +kernel

private theorem box27686_25_gram1907_run : box27686_25_gram1906_left.bind (run row27686Orientation.signs 47 0x86b996b898b6967186217621984086b996b884a798b661a5217387a196719731a6218621762132709840914061a5a27382738173217380739143904382a170514031a621327084a743a7617587a3a27321735073a3714371703176213270) = box27686_25_gram1907_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x86b996b898b6967186217621984086b996b884a798b661a5217387a196719731a6218621762132709840914061a5a27382738173217380739143904382a170514031a621327084a743a7617587a3a27321735073a3714371703176213270 box27686_25_gram1907_run0_eq (box27686_25_gram1907_run32_eq)

def box27686_25_gram1907 : Tree 12 := .close 47 0x86b996b898b6967186217621984086b996b884a798b661a5217387a196719731a6218621762132709840914061a5a27382738173217380739143904382a170514031a621327084a743a7617587a3a27321735073a3714371703176213270
private theorem box27686_25_gram1907_checked : box27686_25_gram1907.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1906_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1907_run (by decide +kernel)

private def box27686_25_gram1908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1906_right.bind (run row27686Orientation.signs 32 0x2186617575a382a3a3826182826186b996b898b66175a273967197318621762198409140617582738173217380739143904382a140317621327084a743a7617587a32173a3714371703176213270))).map Grid.toRows)
private def box27686_25_gram1908_run0 : Option (Grid 12) := box27686_25_gram1908_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1908_run0_eq : (box27686_25_gram1906_right.bind (run row27686Orientation.signs 32 0x2186617575a382a3a3826182826186b996b898b66175a273967197318621762198409140617582738173217380739143904382a140317621327084a743a7617587a32173a3714371703176213270)) = box27686_25_gram1908_run0 := by decide +kernel

private def box27686_25_gram1908_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1908_run0.bind (run row27686Orientation.signs 7 0x2186617575a382a3a38261828261))).map Grid.toRows)
private def box27686_25_gram1908_run32 : Option (Grid 12) := box27686_25_gram1908_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1908_run32_eq : (box27686_25_gram1908_run0.bind (run row27686Orientation.signs 7 0x2186617575a382a3a38261828261)) = box27686_25_gram1908_run32 := by decide +kernel

private theorem box27686_25_gram1908_run : box27686_25_gram1906_right.bind (run row27686Orientation.signs 39 0x2186617575a382a3a3826182826186b996b898b66175a273967197318621762198409140617582738173217380739143904382a140317621327084a743a7617587a32173a3714371703176213270) = box27686_25_gram1908_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x2186617575a382a3a3826182826186b996b898b66175a273967197318621762198409140617582738173217380739143904382a140317621327084a743a7617587a32173a3714371703176213270 box27686_25_gram1908_run0_eq (box27686_25_gram1908_run32_eq)

def box27686_25_gram1908 : Tree 12 := .close 39 0x2186617575a382a3a3826182826186b996b898b66175a273967197318621762198409140617582738173217380739143904382a140317621327084a743a7617587a32173a3714371703176213270
private theorem box27686_25_gram1908_checked : box27686_25_gram1908.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1906_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1908_run (by decide +kernel)

def box27686_25_gram1906 : Tree 12 := .split 42 0x61a576536352a62161a5a27352732173a621327061a57051a62161a5a27321735073a621327061a5a27321737051a621327061a5a27321735073a6536352705150313270527353717051507387a175a1a471a371 3 7 (49200994107061) box27686_25_gram1907 box27686_25_gram1908
private theorem box27686_25_gram1906_checked : box27686_25_gram1906.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1902_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1906_run box27686_25_gram1906_left_eq box27686_25_gram1906_right_eq box27686_25_gram1907_checked box27686_25_gram1908_checked

def box27686_25_gram1902 : Tree 12 := .split 5 0x63725371327075a17031 1 10 (128847213238437) box27686_25_gram1903 box27686_25_gram1906
private theorem box27686_25_gram1902_checked : box27686_25_gram1902.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1894_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1902_run box27686_25_gram1902_left_eq box27686_25_gram1902_right_eq box27686_25_gram1903_checked box27686_25_gram1906_checked

def box27686_25_gram1894 : Tree 12 := .split 0 0x0 1 7 (-61157902896872) box27686_25_gram1895 box27686_25_gram1902
theorem box27686_25_gram1894_checked : box27686_25_gram1894.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1893_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1894_run box27686_25_gram1894_left_eq box27686_25_gram1894_right_eq box27686_25_gram1895_checked box27686_25_gram1902_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
