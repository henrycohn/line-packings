module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram1884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1868_right.bind (run row27686Orientation.signs 6 0x403143a75073a37143717031))).map Grid.toRows)
private def box27686_30_gram1884_run0 : Option (Grid 12) := box27686_30_gram1884_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1884_run0_eq : (box27686_30_gram1868_right.bind (run row27686Orientation.signs 6 0x403143a75073a37143717031)) = box27686_30_gram1884_run0 := by decide +kernel

private theorem box27686_30_gram1884_run : box27686_30_gram1868_right.bind (run row27686Orientation.signs 6 0x403143a75073a37143717031) = box27686_30_gram1884_run0 :=
  box27686_30_gram1884_run0_eq

private def box27686_30_gram1884_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1884_run0 0 0 1 10 (108467895340888) false).map Grid.toRows)
private def box27686_30_gram1884_left : Option (Grid 12) := box27686_30_gram1884_leftRows.map Grid.ofRows
private theorem box27686_30_gram1884_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1884_run0 0 0 1 10 (108467895340888) false = box27686_30_gram1884_left := by decide +kernel

private def box27686_30_gram1884_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1884_run0 0 0 1 10 (108467895340888) true).map Grid.toRows)
private def box27686_30_gram1884_right : Option (Grid 12) := box27686_30_gram1884_rightRows.map Grid.ofRows
private theorem box27686_30_gram1884_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1884_run0 0 0 1 10 (108467895340888) true = box27686_30_gram1884_right := by decide +kernel

private def box27686_30_gram1885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1884_left.bind (run row27686Orientation.signs 12 0x9840849084a084909830807387a187a3a073a471a371a051))).map Grid.toRows)
private def box27686_30_gram1885_run0 : Option (Grid 12) := box27686_30_gram1885_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1885_run0_eq : (box27686_30_gram1884_left.bind (run row27686Orientation.signs 12 0x9840849084a084909830807387a187a3a073a471a371a051)) = box27686_30_gram1885_run0 := by decide +kernel

private theorem box27686_30_gram1885_run : box27686_30_gram1884_left.bind (run row27686Orientation.signs 12 0x9840849084a084909830807387a187a3a073a471a371a051) = box27686_30_gram1885_run0 :=
  box27686_30_gram1885_run0_eq

private def box27686_30_gram1885_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1885_run0 0 0 1 7 (-62734214503372) false).map Grid.toRows)
private def box27686_30_gram1885_left : Option (Grid 12) := box27686_30_gram1885_leftRows.map Grid.ofRows
private theorem box27686_30_gram1885_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1885_run0 0 0 1 7 (-62734214503372) false = box27686_30_gram1885_left := by decide +kernel

private def box27686_30_gram1885_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1885_run0 0 0 1 7 (-62734214503372) true).map Grid.toRows)
private def box27686_30_gram1885_right : Option (Grid 12) := box27686_30_gram1885_rightRows.map Grid.ofRows
private theorem box27686_30_gram1885_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1885_run0 0 0 1 7 (-62734214503372) true = box27686_30_gram1885_right := by decide +kernel

private def box27686_30_gram1886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1885_left.bind (run row27686Orientation.signs 20 0x917497839183817387a1987181939173817387a191748193978387a1917481939783914387a14371))).map Grid.toRows)
private def box27686_30_gram1886_run0 : Option (Grid 12) := box27686_30_gram1886_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1886_run0_eq : (box27686_30_gram1885_left.bind (run row27686Orientation.signs 20 0x917497839183817387a1987181939173817387a191748193978387a1917481939783914387a14371)) = box27686_30_gram1886_run0 := by decide +kernel

private theorem box27686_30_gram1886_run : box27686_30_gram1885_left.bind (run row27686Orientation.signs 20 0x917497839183817387a1987181939173817387a191748193978387a1917481939783914387a14371) = box27686_30_gram1886_run0 :=
  box27686_30_gram1886_run0_eq

def box27686_30_gram1886 : Tree 12 := .close 20 0x917497839183817387a1987181939173817387a191748193978387a1917481939783914387a14371
private theorem box27686_30_gram1886_checked : box27686_30_gram1886.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1885_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1886_run (by decide +kernel)

private def box27686_30_gram1887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1885_right.bind (run row27686Orientation.signs 32 0xb3989174978387a198408193847191749783807387a181939174978387a181939174978387a181939174978387a181939174978387a1403184a08193a073914375a1a471a3714371))).map Grid.toRows)
private def box27686_30_gram1887_run0 : Option (Grid 12) := box27686_30_gram1887_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1887_run0_eq : (box27686_30_gram1885_right.bind (run row27686Orientation.signs 32 0xb3989174978387a198408193847191749783807387a181939174978387a181939174978387a181939174978387a181939174978387a1403184a08193a073914375a1a471a3714371)) = box27686_30_gram1887_run0 := by decide +kernel

private def box27686_30_gram1887_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1887_run0.bind (run row27686Orientation.signs 4 0xb3989174978387a1))).map Grid.toRows)
private def box27686_30_gram1887_run32 : Option (Grid 12) := box27686_30_gram1887_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1887_run32_eq : (box27686_30_gram1887_run0.bind (run row27686Orientation.signs 4 0xb3989174978387a1)) = box27686_30_gram1887_run32 := by decide +kernel

private theorem box27686_30_gram1887_run : box27686_30_gram1885_right.bind (run row27686Orientation.signs 36 0xb3989174978387a198408193847191749783807387a181939174978387a181939174978387a181939174978387a181939174978387a1403184a08193a073914375a1a471a3714371) = box27686_30_gram1887_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xb3989174978387a198408193847191749783807387a181939174978387a181939174978387a181939174978387a181939174978387a1403184a08193a073914375a1a471a3714371 box27686_30_gram1887_run0_eq (box27686_30_gram1887_run32_eq)

private def box27686_30_gram1887_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1887_run32 0 0 3 7 (86332350202833) false).map Grid.toRows)
private def box27686_30_gram1887_left : Option (Grid 12) := box27686_30_gram1887_leftRows.map Grid.ofRows
private theorem box27686_30_gram1887_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1887_run32 0 0 3 7 (86332350202833) false = box27686_30_gram1887_left := by decide +kernel

private def box27686_30_gram1887_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1887_run32 0 0 3 7 (86332350202833) true).map Grid.toRows)
private def box27686_30_gram1887_right : Option (Grid 12) := box27686_30_gram1887_rightRows.map Grid.ofRows
private theorem box27686_30_gram1887_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1887_run32 0 0 3 7 (86332350202833) true = box27686_30_gram1887_right := by decide +kernel

private def box27686_30_gram1888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1887_left.bind (run row27686Orientation.signs 32 0x52b6b265b562b281b198b597b19791748193978382739173817387a1b7819571973187319840b198b197b1849174819397835273917381732173807387a1b78184719731903140313270b1849174b793849381939783b1838173537143717031))).map Grid.toRows)
private def box27686_30_gram1888_run0 : Option (Grid 12) := box27686_30_gram1888_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1888_run0_eq : (box27686_30_gram1887_left.bind (run row27686Orientation.signs 32 0x52b6b265b562b281b198b597b19791748193978382739173817387a1b7819571973187319840b198b197b1849174819397835273917381732173807387a1b78184719731903140313270b1849174b793849381939783b1838173537143717031)) = box27686_30_gram1888_run0 := by decide +kernel

private def box27686_30_gram1888_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1888_run0.bind (run row27686Orientation.signs 16 0x52b6b265b562b281b198b597b19791748193978382739173817387a1b7819571))).map Grid.toRows)
private def box27686_30_gram1888_run32 : Option (Grid 12) := box27686_30_gram1888_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1888_run32_eq : (box27686_30_gram1888_run0.bind (run row27686Orientation.signs 16 0x52b6b265b562b281b198b597b19791748193978382739173817387a1b7819571)) = box27686_30_gram1888_run32 := by decide +kernel

private theorem box27686_30_gram1888_run : box27686_30_gram1887_left.bind (run row27686Orientation.signs 48 0x52b6b265b562b281b198b597b19791748193978382739173817387a1b7819571973187319840b198b197b1849174819397835273917381732173807387a1b78184719731903140313270b1849174b793849381939783b1838173537143717031) = box27686_30_gram1888_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x52b6b265b562b281b198b597b19791748193978382739173817387a1b7819571973187319840b198b197b1849174819397835273917381732173807387a1b78184719731903140313270b1849174b793849381939783b1838173537143717031 box27686_30_gram1888_run0_eq (box27686_30_gram1888_run32_eq)

def box27686_30_gram1888 : Tree 12 := .close 48 0x52b6b265b562b281b198b597b19791748193978382739173817387a1b7819571973187319840b198b197b1849174819397835273917381732173807387a1b78184719731903140313270b1849174b793849381939783b1838173537143717031
private theorem box27686_30_gram1888_checked : box27686_30_gram1888.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1887_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1888_run (by decide +kernel)

private def box27686_30_gram1889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1887_right.bind (run row27686Orientation.signs 32 0xb265b562b28182718731b597b19752b691748193978382739173817387a1b781b2819571827197318731b198b597b1979174819397838273527391738173217387a1b78195719731873132709840b1849174b793849381939783b1839173817380735371437132717031))).map Grid.toRows)
private def box27686_30_gram1889_run0 : Option (Grid 12) := box27686_30_gram1889_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1889_run0_eq : (box27686_30_gram1887_right.bind (run row27686Orientation.signs 32 0xb265b562b28182718731b597b19752b691748193978382739173817387a1b781b2819571827197318731b198b597b1979174819397838273527391738173217387a1b78195719731873132709840b1849174b793849381939783b1839173817380735371437132717031)) = box27686_30_gram1889_run0 := by decide +kernel

private def box27686_30_gram1889_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1889_run0.bind (run row27686Orientation.signs 21 0xb265b562b28182718731b597b19752b691748193978382739173817387a1b781b2819571827197318731))).map Grid.toRows)
private def box27686_30_gram1889_run32 : Option (Grid 12) := box27686_30_gram1889_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1889_run32_eq : (box27686_30_gram1889_run0.bind (run row27686Orientation.signs 21 0xb265b562b28182718731b597b19752b691748193978382739173817387a1b781b2819571827197318731)) = box27686_30_gram1889_run32 := by decide +kernel

private theorem box27686_30_gram1889_run : box27686_30_gram1887_right.bind (run row27686Orientation.signs 53 0xb265b562b28182718731b597b19752b691748193978382739173817387a1b781b2819571827197318731b198b597b1979174819397838273527391738173217387a1b78195719731873132709840b1849174b793849381939783b1839173817380735371437132717031) = box27686_30_gram1889_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0xb265b562b28182718731b597b19752b691748193978382739173817387a1b781b2819571827197318731b198b597b1979174819397838273527391738173217387a1b78195719731873132709840b1849174b793849381939783b1839173817380735371437132717031 box27686_30_gram1889_run0_eq (box27686_30_gram1889_run32_eq)

def box27686_30_gram1889 : Tree 12 := .close 53 0xb265b562b28182718731b597b19752b691748193978382739173817387a1b781b2819571827197318731b198b597b1979174819397838273527391738173217387a1b78195719731873132709840b1849174b793849381939783b1839173817380735371437132717031
private theorem box27686_30_gram1889_checked : box27686_30_gram1889.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1887_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1889_run (by decide +kernel)

def box27686_30_gram1887 : Tree 12 := .split 36 0xb3989174978387a198408193847191749783807387a181939174978387a181939174978387a181939174978387a181939174978387a1403184a08193a073914375a1a471a3714371 3 7 (86332350202833) box27686_30_gram1888 box27686_30_gram1889
private theorem box27686_30_gram1887_checked : box27686_30_gram1887.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1885_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1887_run box27686_30_gram1887_left_eq box27686_30_gram1887_right_eq box27686_30_gram1888_checked box27686_30_gram1889_checked

def box27686_30_gram1885 : Tree 12 := .split 12 0x9840849084a084909830807387a187a3a073a471a371a051 1 7 (-62734214503372) box27686_30_gram1886 box27686_30_gram1887
private theorem box27686_30_gram1885_checked : box27686_30_gram1885.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1884_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1885_run box27686_30_gram1885_left_eq box27686_30_gram1885_right_eq box27686_30_gram1886_checked box27686_30_gram1887_checked

private theorem box27686_30_gram1890_run : box27686_30_gram1884_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1884_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1884_right

private def box27686_30_gram1890_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1884_right 0 0 1 7 (-62734214503372) false).map Grid.toRows)
private def box27686_30_gram1890_left : Option (Grid 12) := box27686_30_gram1890_leftRows.map Grid.ofRows
private theorem box27686_30_gram1890_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1884_right 0 0 1 7 (-62734214503372) false = box27686_30_gram1890_left := by decide +kernel

private def box27686_30_gram1890_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1884_right 0 0 1 7 (-62734214503372) true).map Grid.toRows)
private def box27686_30_gram1890_right : Option (Grid 12) := box27686_30_gram1890_rightRows.map Grid.ofRows
private theorem box27686_30_gram1890_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1884_right 0 0 1 7 (-62734214503372) true = box27686_30_gram1890_right := by decide +kernel

private def box27686_30_gram1891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1890_left.bind (run row27686Orientation.signs 13 0x984084a0807387a1a051503184a787a375a1a471a37153717031))).map Grid.toRows)
private def box27686_30_gram1891_run0 : Option (Grid 12) := box27686_30_gram1891_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1891_run0_eq : (box27686_30_gram1890_left.bind (run row27686Orientation.signs 13 0x984084a0807387a1a051503184a787a375a1a471a37153717031)) = box27686_30_gram1891_run0 := by decide +kernel

private theorem box27686_30_gram1891_run : box27686_30_gram1890_left.bind (run row27686Orientation.signs 13 0x984084a0807387a1a051503184a787a375a1a471a37153717031) = box27686_30_gram1891_run0 :=
  box27686_30_gram1891_run0_eq

private def box27686_30_gram1891_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1891_run0 0 0 3 7 (86332350202833) false).map Grid.toRows)
private def box27686_30_gram1891_left : Option (Grid 12) := box27686_30_gram1891_leftRows.map Grid.ofRows
private theorem box27686_30_gram1891_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1891_run0 0 0 3 7 (86332350202833) false = box27686_30_gram1891_left := by decide +kernel

private def box27686_30_gram1891_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1891_run0 0 0 3 7 (86332350202833) true).map Grid.toRows)
private def box27686_30_gram1891_right : Option (Grid 12) := box27686_30_gram1891_rightRows.map Grid.ofRows
private theorem box27686_30_gram1891_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1891_run0 0 0 3 7 (86332350202833) true = box27686_30_gram1891_right := by decide +kernel

private def box27686_30_gram1892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1891_left.bind (run row27686Orientation.signs 27 0x917497839183817387a1873171948193978398739173817387a1973191749783817387a18731819391739174978387a1819391434371))).map Grid.toRows)
private def box27686_30_gram1892_run0 : Option (Grid 12) := box27686_30_gram1892_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1892_run0_eq : (box27686_30_gram1891_left.bind (run row27686Orientation.signs 27 0x917497839183817387a1873171948193978398739173817387a1973191749783817387a18731819391739174978387a1819391434371)) = box27686_30_gram1892_run0 := by decide +kernel

private theorem box27686_30_gram1892_run : box27686_30_gram1891_left.bind (run row27686Orientation.signs 27 0x917497839183817387a1873171948193978398739173817387a1973191749783817387a18731819391739174978387a1819391434371) = box27686_30_gram1892_run0 :=
  box27686_30_gram1892_run0_eq

def box27686_30_gram1892 : Tree 12 := .close 27 0x917497839183817387a1873171948193978398739173817387a1973191749783817387a18731819391739174978387a1819391434371
private theorem box27686_30_gram1892_checked : box27686_30_gram1892.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1891_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1892_run (by decide +kernel)

private def box27686_30_gram1893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1891_right.bind (run row27686Orientation.signs 32 0x715275a152717521218052b671949174978387a1b28182718731b198b597b19791748193978382739173817387a1b781957197319840b198b1849174b7939783b1838173807387a187319031b3988193917398409174978387a1819384a091749783807387a1819321309174978387a14031327084938193a0739143a371437132717031))).map Grid.toRows)
private def box27686_30_gram1893_run0 : Option (Grid 12) := box27686_30_gram1893_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1893_run0_eq : (box27686_30_gram1891_right.bind (run row27686Orientation.signs 32 0x715275a152717521218052b671949174978387a1b28182718731b198b597b19791748193978382739173817387a1b781957197319840b198b1849174b7939783b1838173807387a187319031b3988193917398409174978387a1819384a091749783807387a1819321309174978387a14031327084938193a0739143a371437132717031)) = box27686_30_gram1893_run0 := by decide +kernel

private def box27686_30_gram1893_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1893_run0.bind (run row27686Orientation.signs 32 0x715275a152717521218052b671949174978387a1b28182718731b198b597b19791748193978382739173817387a1b781957197319840b198b1849174b7939783b1838173))).map Grid.toRows)
private def box27686_30_gram1893_run32 : Option (Grid 12) := box27686_30_gram1893_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1893_run32_eq : (box27686_30_gram1893_run0.bind (run row27686Orientation.signs 32 0x715275a152717521218052b671949174978387a1b28182718731b198b597b19791748193978382739173817387a1b781957197319840b198b1849174b7939783b1838173)) = box27686_30_gram1893_run32 := by decide +kernel

private def box27686_30_gram1893_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1893_run32.bind (run row27686Orientation.signs 2 0x715275a1))).map Grid.toRows)
private def box27686_30_gram1893_run64 : Option (Grid 12) := box27686_30_gram1893_run64Rows.map Grid.ofRows
private theorem box27686_30_gram1893_run64_eq : (box27686_30_gram1893_run32.bind (run row27686Orientation.signs 2 0x715275a1)) = box27686_30_gram1893_run64 := by decide +kernel

private theorem box27686_30_gram1893_run : box27686_30_gram1891_right.bind (run row27686Orientation.signs 66 0x715275a152717521218052b671949174978387a1b28182718731b198b597b19791748193978382739173817387a1b781957197319840b198b1849174b7939783b1838173807387a187319031b3988193917398409174978387a1819384a091749783807387a1819321309174978387a14031327084938193a0739143a371437132717031) = box27686_30_gram1893_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x715275a152717521218052b671949174978387a1b28182718731b198b597b19791748193978382739173817387a1b781957197319840b198b1849174b7939783b1838173807387a187319031b3988193917398409174978387a1819384a091749783807387a1819321309174978387a14031327084938193a0739143a371437132717031 box27686_30_gram1893_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x715275a152717521218052b671949174978387a1b28182718731b198b597b19791748193978382739173817387a1b781957197319840b198b1849174b7939783b1838173 box27686_30_gram1893_run32_eq (box27686_30_gram1893_run64_eq))

def box27686_30_gram1893 : Tree 12 := .close 66 0x715275a152717521218052b671949174978387a1b28182718731b198b597b19791748193978382739173817387a1b781957197319840b198b1849174b7939783b1838173807387a187319031b3988193917398409174978387a1819384a091749783807387a1819321309174978387a14031327084938193a0739143a371437132717031
private theorem box27686_30_gram1893_checked : box27686_30_gram1893.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1891_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1893_run (by decide +kernel)

def box27686_30_gram1891 : Tree 12 := .split 13 0x984084a0807387a1a051503184a787a375a1a471a37153717031 3 7 (86332350202833) box27686_30_gram1892 box27686_30_gram1893
private theorem box27686_30_gram1891_checked : box27686_30_gram1891.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1890_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1891_run box27686_30_gram1891_left_eq box27686_30_gram1891_right_eq box27686_30_gram1892_checked box27686_30_gram1893_checked

private def box27686_30_gram1894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1890_right.bind (run row27686Orientation.signs 12 0x984084a08073403184a743a787a3a07375a1a471a3717031))).map Grid.toRows)
private def box27686_30_gram1894_run0 : Option (Grid 12) := box27686_30_gram1894_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1894_run0_eq : (box27686_30_gram1890_right.bind (run row27686Orientation.signs 12 0x984084a08073403184a743a787a3a07375a1a471a3717031)) = box27686_30_gram1894_run0 := by decide +kernel

private theorem box27686_30_gram1894_run : box27686_30_gram1890_right.bind (run row27686Orientation.signs 12 0x984084a08073403184a743a787a3a07375a1a471a3717031) = box27686_30_gram1894_run0 :=
  box27686_30_gram1894_run0_eq

private def box27686_30_gram1894_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1894_run0 0 0 3 7 (86332350202833) false).map Grid.toRows)
private def box27686_30_gram1894_left : Option (Grid 12) := box27686_30_gram1894_leftRows.map Grid.ofRows
private theorem box27686_30_gram1894_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1894_run0 0 0 3 7 (86332350202833) false = box27686_30_gram1894_left := by decide +kernel

private def box27686_30_gram1894_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1894_run0 0 0 3 7 (86332350202833) true).map Grid.toRows)
private def box27686_30_gram1894_right : Option (Grid 12) := box27686_30_gram1894_rightRows.map Grid.ofRows
private theorem box27686_30_gram1894_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1894_run0 0 0 3 7 (86332350202833) true = box27686_30_gram1894_right := by decide +kernel

private def box27686_30_gram1895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1894_left.bind (run row27686Orientation.signs 10 0x2173637232708193765391436372437170313270))).map Grid.toRows)
private def box27686_30_gram1895_run0 : Option (Grid 12) := box27686_30_gram1895_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1895_run0_eq : (box27686_30_gram1894_left.bind (run row27686Orientation.signs 10 0x2173637232708193765391436372437170313270)) = box27686_30_gram1895_run0 := by decide +kernel

private theorem box27686_30_gram1895_run : box27686_30_gram1894_left.bind (run row27686Orientation.signs 10 0x2173637232708193765391436372437170313270) = box27686_30_gram1895_run0 :=
  box27686_30_gram1895_run0_eq

private def box27686_30_gram1895_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1895_run0 0 0 1 10 (114081575582837) false).map Grid.toRows)
private def box27686_30_gram1895_left : Option (Grid 12) := box27686_30_gram1895_leftRows.map Grid.ofRows
private theorem box27686_30_gram1895_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1895_run0 0 0 1 10 (114081575582837) false = box27686_30_gram1895_left := by decide +kernel

private def box27686_30_gram1895_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1895_run0 0 0 1 10 (114081575582837) true).map Grid.toRows)
private def box27686_30_gram1895_right : Option (Grid 12) := box27686_30_gram1895_rightRows.map Grid.ofRows
private theorem box27686_30_gram1895_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1895_run0 0 0 1 10 (114081575582837) true = box27686_30_gram1895_right := by decide +kernel

private def box27686_30_gram1896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1895_left.bind (run row27686Orientation.signs 32 0x409898b696759783807387a184a1967195718621762196b8617581939173217395419731862176213270984061a59174978382738073a6537653635287a184a1705150318493819352735371403182a032a043a791749783a07387a175a154a1a471a371))).map Grid.toRows)
private def box27686_30_gram1896_run0 : Option (Grid 12) := box27686_30_gram1896_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1896_run0_eq : (box27686_30_gram1895_left.bind (run row27686Orientation.signs 32 0x409898b696759783807387a184a1967195718621762196b8617581939173217395419731862176213270984061a59174978382738073a6537653635287a184a1705150318493819352735371403182a032a043a791749783a07387a175a154a1a471a371)) = box27686_30_gram1896_run0 := by decide +kernel

private def box27686_30_gram1896_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1896_run0.bind (run row27686Orientation.signs 18 0x409898b696759783807387a184a1967195718621762196b8617581939173217395419731))).map Grid.toRows)
private def box27686_30_gram1896_run32 : Option (Grid 12) := box27686_30_gram1896_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1896_run32_eq : (box27686_30_gram1896_run0.bind (run row27686Orientation.signs 18 0x409898b696759783807387a184a1967195718621762196b8617581939173217395419731)) = box27686_30_gram1896_run32 := by decide +kernel

private theorem box27686_30_gram1896_run : box27686_30_gram1895_left.bind (run row27686Orientation.signs 50 0x409898b696759783807387a184a1967195718621762196b8617581939173217395419731862176213270984061a59174978382738073a6537653635287a184a1705150318493819352735371403182a032a043a791749783a07387a175a154a1a471a371) = box27686_30_gram1896_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x409898b696759783807387a184a1967195718621762196b8617581939173217395419731862176213270984061a59174978382738073a6537653635287a184a1705150318493819352735371403182a032a043a791749783a07387a175a154a1a471a371 box27686_30_gram1896_run0_eq (box27686_30_gram1896_run32_eq)

def box27686_30_gram1896 : Tree 12 := .close 50 0x409898b696759783807387a184a1967195718621762196b8617581939173217395419731862176213270984061a59174978382738073a6537653635287a184a1705150318493819352735371403182a032a043a791749783a07387a175a154a1a471a371
private theorem box27686_30_gram1896_checked : box27686_30_gram1896.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1895_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1896_run (by decide +kernel)

private def box27686_30_gram1897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1895_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762196b8617586217621984061a5978382738073a65376539843635287a184a1849381935273914390435371403132a043a7a07375a1a471a371))).map Grid.toRows)
private def box27686_30_gram1897_run0 : Option (Grid 12) := box27686_30_gram1897_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1897_run0_eq : (box27686_30_gram1895_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762196b8617586217621984061a5978382738073a65376539843635287a184a1849381935273914390435371403132a043a7a07375a1a471a371)) = box27686_30_gram1897_run0 := by decide +kernel

private def box27686_30_gram1897_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1897_run0.bind (run row27686Orientation.signs 4 0x63b996b8b39898b6))).map Grid.toRows)
private def box27686_30_gram1897_run32 : Option (Grid 12) := box27686_30_gram1897_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1897_run32_eq : (box27686_30_gram1897_run0.bind (run row27686Orientation.signs 4 0x63b996b8b39898b6)) = box27686_30_gram1897_run32 := by decide +kernel

private theorem box27686_30_gram1897_run : box27686_30_gram1895_right.bind (run row27686Orientation.signs 36 0x63b996b8b39898b6637596718621762196b8617586217621984061a5978382738073a65376539843635287a184a1849381935273914390435371403132a043a7a07375a1a471a371) = box27686_30_gram1897_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x63b996b8b39898b6637596718621762196b8617586217621984061a5978382738073a65376539843635287a184a1849381935273914390435371403132a043a7a07375a1a471a371 box27686_30_gram1897_run0_eq (box27686_30_gram1897_run32_eq)

def box27686_30_gram1897 : Tree 12 := .close 36 0x63b996b8b39898b6637596718621762196b8617586217621984061a5978382738073a65376539843635287a184a1849381935273914390435371403132a043a7a07375a1a471a371
private theorem box27686_30_gram1897_checked : box27686_30_gram1897.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1895_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1897_run (by decide +kernel)

def box27686_30_gram1895 : Tree 12 := .split 10 0x2173637232708193765391436372437170313270 1 10 (114081575582837) box27686_30_gram1896 box27686_30_gram1897
private theorem box27686_30_gram1895_checked : box27686_30_gram1895.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1894_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1895_run box27686_30_gram1895_left_eq box27686_30_gram1895_right_eq box27686_30_gram1896_checked box27686_30_gram1897_checked

private def box27686_30_gram1898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1894_right.bind (run row27686Orientation.signs 9 0x637232702173765363725371327170313270))).map Grid.toRows)
private def box27686_30_gram1898_run0 : Option (Grid 12) := box27686_30_gram1898_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1898_run0_eq : (box27686_30_gram1894_right.bind (run row27686Orientation.signs 9 0x637232702173765363725371327170313270)) = box27686_30_gram1898_run0 := by decide +kernel

private theorem box27686_30_gram1898_run : box27686_30_gram1894_right.bind (run row27686Orientation.signs 9 0x637232702173765363725371327170313270) = box27686_30_gram1898_run0 :=
  box27686_30_gram1898_run0_eq

private def box27686_30_gram1898_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1898_run0 0 0 1 10 (114081575582837) false).map Grid.toRows)
private def box27686_30_gram1898_left : Option (Grid 12) := box27686_30_gram1898_leftRows.map Grid.ofRows
private theorem box27686_30_gram1898_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1898_run0 0 0 1 10 (114081575582837) false = box27686_30_gram1898_left := by decide +kernel

private def box27686_30_gram1898_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1898_run0 0 0 1 10 (114081575582837) true).map Grid.toRows)
private def box27686_30_gram1898_right : Option (Grid 12) := box27686_30_gram1898_rightRows.map Grid.ofRows
private theorem box27686_30_gram1898_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1898_run0 0 0 1 10 (114081575582837) true = box27686_30_gram1898_right := by decide +kernel

private def box27686_30_gram1899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1898_left.bind (run row27686Orientation.signs 13 0x7653615287a181935273914363725371403143a7765375a1a471))).map Grid.toRows)
private def box27686_30_gram1899_run0 : Option (Grid 12) := box27686_30_gram1899_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1899_run0_eq : (box27686_30_gram1898_left.bind (run row27686Orientation.signs 13 0x7653615287a181935273914363725371403143a7765375a1a471)) = box27686_30_gram1899_run0 := by decide +kernel

private theorem box27686_30_gram1899_run : box27686_30_gram1898_left.bind (run row27686Orientation.signs 13 0x7653615287a181935273914363725371403143a7765375a1a471) = box27686_30_gram1899_run0 :=
  box27686_30_gram1899_run0_eq

private def box27686_30_gram1899_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1899_run0 0 0 1 7 (-57257907411744) false).map Grid.toRows)
private def box27686_30_gram1899_left : Option (Grid 12) := box27686_30_gram1899_leftRows.map Grid.ofRows
private theorem box27686_30_gram1899_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1899_run0 0 0 1 7 (-57257907411744) false = box27686_30_gram1899_left := by decide +kernel

private def box27686_30_gram1899_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1899_run0 0 0 1 7 (-57257907411744) true).map Grid.toRows)
private def box27686_30_gram1899_right : Option (Grid 12) := box27686_30_gram1899_rightRows.map Grid.ofRows
private theorem box27686_30_gram1899_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1899_run0 0 0 1 7 (-57257907411744) true = box27686_30_gram1899_right := by decide +kernel

private def box27686_30_gram1900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1899_left.bind (run row27686Orientation.signs 28 0x98b69675867597838573984387a185a195718571762184a021a0974061758193a273a073807391437632a371637153714371327197417031))).map Grid.toRows)
private def box27686_30_gram1900_run0 : Option (Grid 12) := box27686_30_gram1900_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1900_run0_eq : (box27686_30_gram1899_left.bind (run row27686Orientation.signs 28 0x98b69675867597838573984387a185a195718571762184a021a0974061758193a273a073807391437632a371637153714371327197417031)) = box27686_30_gram1900_run0 := by decide +kernel

private theorem box27686_30_gram1900_run : box27686_30_gram1899_left.bind (run row27686Orientation.signs 28 0x98b69675867597838573984387a185a195718571762184a021a0974061758193a273a073807391437632a371637153714371327197417031) = box27686_30_gram1900_run0 :=
  box27686_30_gram1900_run0_eq

def box27686_30_gram1900 : Tree 12 := .close 28 0x98b69675867597838573984387a185a195718571762184a021a0974061758193a273a073807391437632a371637153714371327197417031
private theorem box27686_30_gram1900_checked : box27686_30_gram1900.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1899_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1900_run (by decide +kernel)

private def box27686_30_gram1901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1899_right.bind (run row27686Orientation.signs 32 0x409898b69675867597838673857380739843904387a185a1957185715371954197314031762184a021a043a761a58193a273a0738073a6539143635275a154a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_30_gram1901_run0 : Option (Grid 12) := box27686_30_gram1901_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1901_run0_eq : (box27686_30_gram1899_right.bind (run row27686Orientation.signs 32 0x409898b69675867597838673857380739843904387a185a1957185715371954197314031762184a021a043a761a58193a273a0738073a6539143635275a154a1a471a3716371537143717031)) = box27686_30_gram1901_run0 := by decide +kernel

private def box27686_30_gram1901_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1901_run0.bind (run row27686Orientation.signs 6 0x409898b69675867597838673))).map Grid.toRows)
private def box27686_30_gram1901_run32 : Option (Grid 12) := box27686_30_gram1901_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1901_run32_eq : (box27686_30_gram1901_run0.bind (run row27686Orientation.signs 6 0x409898b69675867597838673)) = box27686_30_gram1901_run32 := by decide +kernel

private theorem box27686_30_gram1901_run : box27686_30_gram1899_right.bind (run row27686Orientation.signs 38 0x409898b69675867597838673857380739843904387a185a1957185715371954197314031762184a021a043a761a58193a273a0738073a6539143635275a154a1a471a3716371537143717031) = box27686_30_gram1901_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x409898b69675867597838673857380739843904387a185a1957185715371954197314031762184a021a043a761a58193a273a0738073a6539143635275a154a1a471a3716371537143717031 box27686_30_gram1901_run0_eq (box27686_30_gram1901_run32_eq)

def box27686_30_gram1901 : Tree 12 := .close 38 0x409898b69675867597838673857380739843904387a185a1957185715371954197314031762184a021a043a761a58193a273a0738073a6539143635275a154a1a471a3716371537143717031
private theorem box27686_30_gram1901_checked : box27686_30_gram1901.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1899_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1901_run (by decide +kernel)

def box27686_30_gram1899 : Tree 12 := .split 13 0x7653615287a181935273914363725371403143a7765375a1a471 1 7 (-57257907411744) box27686_30_gram1900 box27686_30_gram1901
private theorem box27686_30_gram1899_checked : box27686_30_gram1899.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1898_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1899_run box27686_30_gram1899_left_eq box27686_30_gram1899_right_eq box27686_30_gram1900_checked box27686_30_gram1901_checked

private def box27686_30_gram1902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1898_right.bind (run row27686Orientation.signs 21 0x862161a58273a6537653635287a181935273914363725371a94043a7a073765375a182a1a471a371a051))).map Grid.toRows)
private def box27686_30_gram1902_run0 : Option (Grid 12) := box27686_30_gram1902_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1902_run0_eq : (box27686_30_gram1898_right.bind (run row27686Orientation.signs 21 0x862161a58273a6537653635287a181935273914363725371a94043a7a073765375a182a1a471a371a051)) = box27686_30_gram1902_run0 := by decide +kernel

private theorem box27686_30_gram1902_run : box27686_30_gram1898_right.bind (run row27686Orientation.signs 21 0x862161a58273a6537653635287a181935273914363725371a94043a7a073765375a182a1a471a371a051) = box27686_30_gram1902_run0 :=
  box27686_30_gram1902_run0_eq

private def box27686_30_gram1902_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1902_run0 0 0 1 7 (-57257907411744) false).map Grid.toRows)
private def box27686_30_gram1902_left : Option (Grid 12) := box27686_30_gram1902_leftRows.map Grid.ofRows
private theorem box27686_30_gram1902_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1902_run0 0 0 1 7 (-57257907411744) false = box27686_30_gram1902_left := by decide +kernel

private def box27686_30_gram1902_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1902_run0 0 0 1 7 (-57257907411744) true).map Grid.toRows)
private def box27686_30_gram1902_right : Option (Grid 12) := box27686_30_gram1902_rightRows.map Grid.ofRows
private theorem box27686_30_gram1902_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1902_run0 0 0 1 7 (-57257907411744) true = box27686_30_gram1902_right := by decide +kernel

private def box27686_30_gram1903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1902_left.bind (run row27686Orientation.signs 27 0x98b69675954197318621762196b88675617587a397838673984391436352763287a175a184a154a195718571a471a371637143713271))).map Grid.toRows)
private def box27686_30_gram1903_run0 : Option (Grid 12) := box27686_30_gram1903_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1903_run0_eq : (box27686_30_gram1902_left.bind (run row27686Orientation.signs 27 0x98b69675954197318621762196b88675617587a397838673984391436352763287a175a184a154a195718571a471a371637143713271)) = box27686_30_gram1903_run0 := by decide +kernel

private theorem box27686_30_gram1903_run : box27686_30_gram1902_left.bind (run row27686Orientation.signs 27 0x98b69675954197318621762196b88675617587a397838673984391436352763287a175a184a154a195718571a471a371637143713271) = box27686_30_gram1903_run0 :=
  box27686_30_gram1903_run0_eq

def box27686_30_gram1903 : Tree 12 := .close 27 0x98b69675954197318621762196b88675617587a397838673984391436352763287a175a184a154a195718571a471a371637143713271
private theorem box27686_30_gram1903_checked : box27686_30_gram1903.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1902_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1903_run (by decide +kernel)

private def box27686_30_gram1904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1902_right.bind (run row27686Orientation.signs 32 0x409898b69675867598a397838573807387a1957185715371954197314031762184a021a0a94096b843a761a598a387a38193a983a273a0738073a6539143a072635275a154a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_30_gram1904_run0 : Option (Grid 12) := box27686_30_gram1904_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1904_run0_eq : (box27686_30_gram1902_right.bind (run row27686Orientation.signs 32 0x409898b69675867598a397838573807387a1957185715371954197314031762184a021a0a94096b843a761a598a387a38193a983a273a0738073a6539143a072635275a154a1a4715471a371537143717031)) = box27686_30_gram1904_run0 := by decide +kernel

private def box27686_30_gram1904_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1904_run0.bind (run row27686Orientation.signs 9 0x409898b69675867598a397838573807387a1))).map Grid.toRows)
private def box27686_30_gram1904_run32 : Option (Grid 12) := box27686_30_gram1904_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1904_run32_eq : (box27686_30_gram1904_run0.bind (run row27686Orientation.signs 9 0x409898b69675867598a397838573807387a1)) = box27686_30_gram1904_run32 := by decide +kernel

private theorem box27686_30_gram1904_run : box27686_30_gram1902_right.bind (run row27686Orientation.signs 41 0x409898b69675867598a397838573807387a1957185715371954197314031762184a021a0a94096b843a761a598a387a38193a983a273a0738073a6539143a072635275a154a1a4715471a371537143717031) = box27686_30_gram1904_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x409898b69675867598a397838573807387a1957185715371954197314031762184a021a0a94096b843a761a598a387a38193a983a273a0738073a6539143a072635275a154a1a4715471a371537143717031 box27686_30_gram1904_run0_eq (box27686_30_gram1904_run32_eq)

def box27686_30_gram1904 : Tree 12 := .close 41 0x409898b69675867598a397838573807387a1957185715371954197314031762184a021a0a94096b843a761a598a387a38193a983a273a0738073a6539143a072635275a154a1a4715471a371537143717031
private theorem box27686_30_gram1904_checked : box27686_30_gram1904.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1902_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1904_run (by decide +kernel)

def box27686_30_gram1902 : Tree 12 := .split 21 0x862161a58273a6537653635287a181935273914363725371a94043a7a073765375a182a1a471a371a051 1 7 (-57257907411744) box27686_30_gram1903 box27686_30_gram1904
private theorem box27686_30_gram1902_checked : box27686_30_gram1902.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1898_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1902_run box27686_30_gram1902_left_eq box27686_30_gram1902_right_eq box27686_30_gram1903_checked box27686_30_gram1904_checked

def box27686_30_gram1898 : Tree 12 := .split 9 0x637232702173765363725371327170313270 1 10 (114081575582837) box27686_30_gram1899 box27686_30_gram1902
private theorem box27686_30_gram1898_checked : box27686_30_gram1898.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1894_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1898_run box27686_30_gram1898_left_eq box27686_30_gram1898_right_eq box27686_30_gram1899_checked box27686_30_gram1902_checked

def box27686_30_gram1894 : Tree 12 := .split 12 0x984084a08073403184a743a787a3a07375a1a471a3717031 3 7 (86332350202833) box27686_30_gram1895 box27686_30_gram1898
private theorem box27686_30_gram1894_checked : box27686_30_gram1894.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1890_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1894_run box27686_30_gram1894_left_eq box27686_30_gram1894_right_eq box27686_30_gram1895_checked box27686_30_gram1898_checked

def box27686_30_gram1890 : Tree 12 := .split 0 0x0 1 7 (-62734214503372) box27686_30_gram1891 box27686_30_gram1894
private theorem box27686_30_gram1890_checked : box27686_30_gram1890.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1884_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1890_run box27686_30_gram1890_left_eq box27686_30_gram1890_right_eq box27686_30_gram1891_checked box27686_30_gram1894_checked

def box27686_30_gram1884 : Tree 12 := .split 6 0x403143a75073a37143717031 1 10 (108467895340888) box27686_30_gram1885 box27686_30_gram1890
theorem box27686_30_gram1884_checked : box27686_30_gram1884.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1868_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1884_run box27686_30_gram1884_left_eq box27686_30_gram1884_right_eq box27686_30_gram1885_checked box27686_30_gram1890_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
