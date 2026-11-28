module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram1874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1806_right.bind (run row27686Orientation.signs 1 0xa351))).map Grid.toRows)
private def box27686_21_gram1874_run0 : Option (Grid 12) := box27686_21_gram1874_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1874_run0_eq : (box27686_21_gram1806_right.bind (run row27686Orientation.signs 1 0xa351)) = box27686_21_gram1874_run0 := by decide +kernel

private theorem box27686_21_gram1874_run : box27686_21_gram1806_right.bind (run row27686Orientation.signs 1 0xa351) = box27686_21_gram1874_run0 :=
  box27686_21_gram1874_run0_eq

private def box27686_21_gram1874_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1874_run0 0 0 1 7 (-82890168948621) false).map Grid.toRows)
private def box27686_21_gram1874_left : Option (Grid 12) := box27686_21_gram1874_leftRows.map Grid.ofRows
private theorem box27686_21_gram1874_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1874_run0 0 0 1 7 (-82890168948621) false = box27686_21_gram1874_left := by decide +kernel

private def box27686_21_gram1874_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1874_run0 0 0 1 7 (-82890168948621) true).map Grid.toRows)
private def box27686_21_gram1874_right : Option (Grid 12) := box27686_21_gram1874_rightRows.map Grid.ofRows
private theorem box27686_21_gram1874_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1874_run0 0 0 1 7 (-82890168948621) true = box27686_21_gram1874_right := by decide +kernel

private def box27686_21_gram1875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1874_left.bind (run row27686Orientation.signs 4 0x71a5713232717531))).map Grid.toRows)
private def box27686_21_gram1875_run0 : Option (Grid 12) := box27686_21_gram1875_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1875_run0_eq : (box27686_21_gram1874_left.bind (run row27686Orientation.signs 4 0x71a5713232717531)) = box27686_21_gram1875_run0 := by decide +kernel

private theorem box27686_21_gram1875_run : box27686_21_gram1874_left.bind (run row27686Orientation.signs 4 0x71a5713232717531) = box27686_21_gram1875_run0 :=
  box27686_21_gram1875_run0_eq

def box27686_21_gram1875 : Tree 12 := .close 4 0x71a5713232717531
private theorem box27686_21_gram1875_checked : box27686_21_gram1875.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1874_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1875_run (by decide +kernel)

private theorem box27686_21_gram1876_run : box27686_21_gram1874_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1874_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1874_right

private def box27686_21_gram1876_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1874_right 0 0 3 7 (160389876897558) false).map Grid.toRows)
private def box27686_21_gram1876_left : Option (Grid 12) := box27686_21_gram1876_leftRows.map Grid.ofRows
private theorem box27686_21_gram1876_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1874_right 0 0 3 7 (160389876897558) false = box27686_21_gram1876_left := by decide +kernel

private def box27686_21_gram1876_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1874_right 0 0 3 7 (160389876897558) true).map Grid.toRows)
private def box27686_21_gram1876_right : Option (Grid 12) := box27686_21_gram1876_rightRows.map Grid.ofRows
private theorem box27686_21_gram1876_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1874_right 0 0 3 7 (160389876897558) true = box27686_21_gram1876_right := by decide +kernel

private def box27686_21_gram1877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1876_left.bind (run row27686Orientation.signs 3 0x3210213032a7))).map Grid.toRows)
private def box27686_21_gram1877_run0 : Option (Grid 12) := box27686_21_gram1877_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1877_run0_eq : (box27686_21_gram1876_left.bind (run row27686Orientation.signs 3 0x3210213032a7)) = box27686_21_gram1877_run0 := by decide +kernel

private theorem box27686_21_gram1877_run : box27686_21_gram1876_left.bind (run row27686Orientation.signs 3 0x3210213032a7) = box27686_21_gram1877_run0 :=
  box27686_21_gram1877_run0_eq

private def box27686_21_gram1877_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1877_run0 0 0 1 10 (162126409134170) false).map Grid.toRows)
private def box27686_21_gram1877_left : Option (Grid 12) := box27686_21_gram1877_leftRows.map Grid.ofRows
private theorem box27686_21_gram1877_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1877_run0 0 0 1 10 (162126409134170) false = box27686_21_gram1877_left := by decide +kernel

private def box27686_21_gram1877_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1877_run0 0 0 1 10 (162126409134170) true).map Grid.toRows)
private def box27686_21_gram1877_right : Option (Grid 12) := box27686_21_gram1877_rightRows.map Grid.ofRows
private theorem box27686_21_gram1877_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1877_run0 0 0 1 10 (162126409134170) true = box27686_21_gram1877_right := by decide +kernel

private theorem box27686_21_gram1878_run : box27686_21_gram1877_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1877_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1877_left

private def box27686_21_gram1878_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1877_left 0 0 1 7 (-53920385570491) false).map Grid.toRows)
private def box27686_21_gram1878_left : Option (Grid 12) := box27686_21_gram1878_leftRows.map Grid.ofRows
private theorem box27686_21_gram1878_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1877_left 0 0 1 7 (-53920385570491) false = box27686_21_gram1878_left := by decide +kernel

private def box27686_21_gram1878_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1877_left 0 0 1 7 (-53920385570491) true).map Grid.toRows)
private def box27686_21_gram1878_right : Option (Grid 12) := box27686_21_gram1878_rightRows.map Grid.ofRows
private theorem box27686_21_gram1878_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1877_left 0 0 1 7 (-53920385570491) true = box27686_21_gram1878_right := by decide +kernel

private def box27686_21_gram1879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1878_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531))).map Grid.toRows)
private def box27686_21_gram1879_run0 : Option (Grid 12) := box27686_21_gram1879_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1879_run0_eq : (box27686_21_gram1878_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531)) = box27686_21_gram1879_run0 := by decide +kernel

private theorem box27686_21_gram1879_run : box27686_21_gram1878_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531) = box27686_21_gram1879_run0 :=
  box27686_21_gram1879_run0_eq

def box27686_21_gram1879 : Tree 12 := .close 5 0xa751753171a575a17531
private theorem box27686_21_gram1879_checked : box27686_21_gram1879.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1878_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1879_run (by decide +kernel)

private def box27686_21_gram1880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1878_right.bind (run row27686Orientation.signs 1 0x4371))).map Grid.toRows)
private def box27686_21_gram1880_run0 : Option (Grid 12) := box27686_21_gram1880_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1880_run0_eq : (box27686_21_gram1878_right.bind (run row27686Orientation.signs 1 0x4371)) = box27686_21_gram1880_run0 := by decide +kernel

private theorem box27686_21_gram1880_run : box27686_21_gram1878_right.bind (run row27686Orientation.signs 1 0x4371) = box27686_21_gram1880_run0 :=
  box27686_21_gram1880_run0_eq

private def box27686_21_gram1880_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1880_run0 0 0 3 7 (136658976288950) false).map Grid.toRows)
private def box27686_21_gram1880_left : Option (Grid 12) := box27686_21_gram1880_leftRows.map Grid.ofRows
private theorem box27686_21_gram1880_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1880_run0 0 0 3 7 (136658976288950) false = box27686_21_gram1880_left := by decide +kernel

private def box27686_21_gram1880_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1880_run0 0 0 3 7 (136658976288950) true).map Grid.toRows)
private def box27686_21_gram1880_right : Option (Grid 12) := box27686_21_gram1880_rightRows.map Grid.ofRows
private theorem box27686_21_gram1880_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1880_run0 0 0 3 7 (136658976288950) true = box27686_21_gram1880_right := by decide +kernel

private def box27686_21_gram1881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1880_left.bind (run row27686Orientation.signs 5 0x3210a273213032a7a371))).map Grid.toRows)
private def box27686_21_gram1881_run0 : Option (Grid 12) := box27686_21_gram1881_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1881_run0_eq : (box27686_21_gram1880_left.bind (run row27686Orientation.signs 5 0x3210a273213032a7a371)) = box27686_21_gram1881_run0 := by decide +kernel

private theorem box27686_21_gram1881_run : box27686_21_gram1880_left.bind (run row27686Orientation.signs 5 0x3210a273213032a7a371) = box27686_21_gram1881_run0 :=
  box27686_21_gram1881_run0_eq

private def box27686_21_gram1881_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1881_run0 0 0 1 10 (139263774643868) false).map Grid.toRows)
private def box27686_21_gram1881_left : Option (Grid 12) := box27686_21_gram1881_leftRows.map Grid.ofRows
private theorem box27686_21_gram1881_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1881_run0 0 0 1 10 (139263774643868) false = box27686_21_gram1881_left := by decide +kernel

private def box27686_21_gram1881_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1881_run0 0 0 1 10 (139263774643868) true).map Grid.toRows)
private def box27686_21_gram1881_right : Option (Grid 12) := box27686_21_gram1881_rightRows.map Grid.ofRows
private theorem box27686_21_gram1881_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1881_run0 0 0 1 10 (139263774643868) true = box27686_21_gram1881_right := by decide +kernel

private theorem box27686_21_gram1882_run : box27686_21_gram1881_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1881_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1881_left

private def box27686_21_gram1882_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1881_left 0 0 1 7 (-39435493881426) false).map Grid.toRows)
private def box27686_21_gram1882_left : Option (Grid 12) := box27686_21_gram1882_leftRows.map Grid.ofRows
private theorem box27686_21_gram1882_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1881_left 0 0 1 7 (-39435493881426) false = box27686_21_gram1882_left := by decide +kernel

private def box27686_21_gram1882_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1881_left 0 0 1 7 (-39435493881426) true).map Grid.toRows)
private def box27686_21_gram1882_right : Option (Grid 12) := box27686_21_gram1882_rightRows.map Grid.ofRows
private theorem box27686_21_gram1882_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1881_left 0 0 1 7 (-39435493881426) true = box27686_21_gram1882_right := by decide +kernel

private def box27686_21_gram1883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1882_left.bind (run row27686Orientation.signs 5 0x84a7504375a1a4718731))).map Grid.toRows)
private def box27686_21_gram1883_run0 : Option (Grid 12) := box27686_21_gram1883_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1883_run0_eq : (box27686_21_gram1882_left.bind (run row27686Orientation.signs 5 0x84a7504375a1a4718731)) = box27686_21_gram1883_run0 := by decide +kernel

private theorem box27686_21_gram1883_run : box27686_21_gram1882_left.bind (run row27686Orientation.signs 5 0x84a7504375a1a4718731) = box27686_21_gram1883_run0 :=
  box27686_21_gram1883_run0_eq

private def box27686_21_gram1883_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1883_run0 0 0 3 7 (124793525984646) false).map Grid.toRows)
private def box27686_21_gram1883_left : Option (Grid 12) := box27686_21_gram1883_leftRows.map Grid.ofRows
private theorem box27686_21_gram1883_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1883_run0 0 0 3 7 (124793525984646) false = box27686_21_gram1883_left := by decide +kernel

private def box27686_21_gram1883_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1883_run0 0 0 3 7 (124793525984646) true).map Grid.toRows)
private def box27686_21_gram1883_right : Option (Grid 12) := box27686_21_gram1883_rightRows.map Grid.ofRows
private theorem box27686_21_gram1883_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1883_run0 0 0 3 7 (124793525984646) true = box27686_21_gram1883_right := by decide +kernel

private def box27686_21_gram1884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1883_left.bind (run row27686Orientation.signs 10 0x21303210213032105031213032a7a37153717031))).map Grid.toRows)
private def box27686_21_gram1884_run0 : Option (Grid 12) := box27686_21_gram1884_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1884_run0_eq : (box27686_21_gram1883_left.bind (run row27686Orientation.signs 10 0x21303210213032105031213032a7a37153717031)) = box27686_21_gram1884_run0 := by decide +kernel

private theorem box27686_21_gram1884_run : box27686_21_gram1883_left.bind (run row27686Orientation.signs 10 0x21303210213032105031213032a7a37153717031) = box27686_21_gram1884_run0 :=
  box27686_21_gram1884_run0_eq

private def box27686_21_gram1884_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1884_run0 0 0 1 10 (127832457398717) false).map Grid.toRows)
private def box27686_21_gram1884_left : Option (Grid 12) := box27686_21_gram1884_leftRows.map Grid.ofRows
private theorem box27686_21_gram1884_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1884_run0 0 0 1 10 (127832457398717) false = box27686_21_gram1884_left := by decide +kernel

private def box27686_21_gram1884_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1884_run0 0 0 1 10 (127832457398717) true).map Grid.toRows)
private def box27686_21_gram1884_right : Option (Grid 12) := box27686_21_gram1884_rightRows.map Grid.ofRows
private theorem box27686_21_gram1884_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1884_run0 0 0 1 10 (127832457398717) true = box27686_21_gram1884_right := by decide +kernel

private def box27686_21_gram1885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1884_left.bind (run row27686Orientation.signs 32 0x108381a280a2826186b996b898b661a5a67196718621762182a098402130617584939753a271a051405195415031762198a084a03270a940213061a58073914376a254715371705140515431a62132a043a787a3615275a154a152a1a471a371a271a051))).map Grid.toRows)
private def box27686_21_gram1885_run0 : Option (Grid 12) := box27686_21_gram1885_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1885_run0_eq : (box27686_21_gram1884_left.bind (run row27686Orientation.signs 32 0x108381a280a2826186b996b898b661a5a67196718621762182a098402130617584939753a271a051405195415031762198a084a03270a940213061a58073914376a254715371705140515431a62132a043a787a3615275a154a152a1a471a371a271a051)) = box27686_21_gram1885_run0 := by decide +kernel

private def box27686_21_gram1885_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1885_run0.bind (run row27686Orientation.signs 18 0x108381a280a2826186b996b898b661a5a67196718621762182a098402130617584939753))).map Grid.toRows)
private def box27686_21_gram1885_run32 : Option (Grid 12) := box27686_21_gram1885_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1885_run32_eq : (box27686_21_gram1885_run0.bind (run row27686Orientation.signs 18 0x108381a280a2826186b996b898b661a5a67196718621762182a098402130617584939753)) = box27686_21_gram1885_run32 := by decide +kernel

private theorem box27686_21_gram1885_run : box27686_21_gram1884_left.bind (run row27686Orientation.signs 50 0x108381a280a2826186b996b898b661a5a67196718621762182a098402130617584939753a271a051405195415031762198a084a03270a940213061a58073914376a254715371705140515431a62132a043a787a3615275a154a152a1a471a371a271a051) = box27686_21_gram1885_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x108381a280a2826186b996b898b661a5a67196718621762182a098402130617584939753a271a051405195415031762198a084a03270a940213061a58073914376a254715371705140515431a62132a043a787a3615275a154a152a1a471a371a271a051 box27686_21_gram1885_run0_eq (box27686_21_gram1885_run32_eq)

def box27686_21_gram1885 : Tree 12 := .close 50 0x108381a280a2826186b996b898b661a5a67196718621762182a098402130617584939753a271a051405195415031762198a084a03270a940213061a58073914376a254715371705140515431a62132a043a787a3615275a154a152a1a471a371a271a051
private theorem box27686_21_gram1885_checked : box27686_21_gram1885.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1884_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1885_run (by decide +kernel)

private def box27686_21_gram1886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1884_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_21_gram1886_run0 : Option (Grid 12) := box27686_21_gram1886_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1886_run0_eq : (box27686_21_gram1884_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271)) = box27686_21_gram1886_run0 := by decide +kernel

private theorem box27686_21_gram1886_run : box27686_21_gram1884_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271) = box27686_21_gram1886_run0 :=
  box27686_21_gram1886_run0_eq

def box27686_21_gram1886 : Tree 12 := .close 9 0x321021a7a2712130321032a721a7a371a271
private theorem box27686_21_gram1886_checked : box27686_21_gram1886.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1884_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1886_run (by decide +kernel)

def box27686_21_gram1884 : Tree 12 := .split 10 0x21303210213032105031213032a7a37153717031 1 10 (127832457398717) box27686_21_gram1885 box27686_21_gram1886
private theorem box27686_21_gram1884_checked : box27686_21_gram1884.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1883_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1884_run box27686_21_gram1884_left_eq box27686_21_gram1884_right_eq box27686_21_gram1885_checked box27686_21_gram1886_checked

private def box27686_21_gram1887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1883_right.bind (run row27686Orientation.signs 4 0xa175753171a57531))).map Grid.toRows)
private def box27686_21_gram1887_run0 : Option (Grid 12) := box27686_21_gram1887_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1887_run0_eq : (box27686_21_gram1883_right.bind (run row27686Orientation.signs 4 0xa175753171a57531)) = box27686_21_gram1887_run0 := by decide +kernel

private theorem box27686_21_gram1887_run : box27686_21_gram1883_right.bind (run row27686Orientation.signs 4 0xa175753171a57531) = box27686_21_gram1887_run0 :=
  box27686_21_gram1887_run0_eq

def box27686_21_gram1887 : Tree 12 := .close 4 0xa175753171a57531
private theorem box27686_21_gram1887_checked : box27686_21_gram1887.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1883_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1887_run (by decide +kernel)

def box27686_21_gram1883 : Tree 12 := .split 5 0x84a7504375a1a4718731 3 7 (124793525984646) box27686_21_gram1884 box27686_21_gram1887
private theorem box27686_21_gram1883_checked : box27686_21_gram1883.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1882_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1883_run box27686_21_gram1883_left_eq box27686_21_gram1883_right_eq box27686_21_gram1884_checked box27686_21_gram1887_checked

private def box27686_21_gram1888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1882_right.bind (run row27686Orientation.signs 12 0x312032a721a7a271a3212130321021a7a271213032a7a371))).map Grid.toRows)
private def box27686_21_gram1888_run0 : Option (Grid 12) := box27686_21_gram1888_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1888_run0_eq : (box27686_21_gram1882_right.bind (run row27686Orientation.signs 12 0x312032a721a7a271a3212130321021a7a271213032a7a371)) = box27686_21_gram1888_run0 := by decide +kernel

private theorem box27686_21_gram1888_run : box27686_21_gram1882_right.bind (run row27686Orientation.signs 12 0x312032a721a7a271a3212130321021a7a271213032a7a371) = box27686_21_gram1888_run0 :=
  box27686_21_gram1888_run0_eq

def box27686_21_gram1888 : Tree 12 := .close 12 0x312032a721a7a271a3212130321021a7a271213032a7a371
private theorem box27686_21_gram1888_checked : box27686_21_gram1888.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1882_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1888_run (by decide +kernel)

def box27686_21_gram1882 : Tree 12 := .split 0 0x0 1 7 (-39435493881426) box27686_21_gram1883 box27686_21_gram1888
private theorem box27686_21_gram1882_checked : box27686_21_gram1882.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1881_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1882_run box27686_21_gram1882_left_eq box27686_21_gram1882_right_eq box27686_21_gram1883_checked box27686_21_gram1888_checked

private def box27686_21_gram1889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1881_right.bind (run row27686Orientation.signs 32 0xa372a25152312130321032a721a7a273a372a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a32121303210a2712130321032a7a3515341213032a754a1a351))).map Grid.toRows)
private def box27686_21_gram1889_run0 : Option (Grid 12) := box27686_21_gram1889_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1889_run0_eq : (box27686_21_gram1881_right.bind (run row27686Orientation.signs 32 0xa372a25152312130321032a721a7a273a372a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a32121303210a2712130321032a7a3515341213032a754a1a351)) = box27686_21_gram1889_run0 := by decide +kernel

private def box27686_21_gram1889_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1889_run0.bind (run row27686Orientation.signs 6 0xa372a25152312130321032a7))).map Grid.toRows)
private def box27686_21_gram1889_run32 : Option (Grid 12) := box27686_21_gram1889_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1889_run32_eq : (box27686_21_gram1889_run0.bind (run row27686Orientation.signs 6 0xa372a25152312130321032a7)) = box27686_21_gram1889_run32 := by decide +kernel

private theorem box27686_21_gram1889_run : box27686_21_gram1881_right.bind (run row27686Orientation.signs 38 0xa372a25152312130321032a721a7a273a372a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a32121303210a2712130321032a7a3515341213032a754a1a351) = box27686_21_gram1889_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xa372a25152312130321032a721a7a273a372a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a32121303210a2712130321032a7a3515341213032a754a1a351 box27686_21_gram1889_run0_eq (box27686_21_gram1889_run32_eq)

def box27686_21_gram1889 : Tree 12 := .close 38 0xa372a25152312130321032a721a7a273a372a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a32121303210a2712130321032a7a3515341213032a754a1a351
private theorem box27686_21_gram1889_checked : box27686_21_gram1889.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1881_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1889_run (by decide +kernel)

def box27686_21_gram1881 : Tree 12 := .split 5 0x3210a273213032a7a371 1 10 (139263774643868) box27686_21_gram1882 box27686_21_gram1889
private theorem box27686_21_gram1881_checked : box27686_21_gram1881.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1880_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1881_run box27686_21_gram1881_left_eq box27686_21_gram1881_right_eq box27686_21_gram1882_checked box27686_21_gram1889_checked

private def box27686_21_gram1890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1880_right.bind (run row27686Orientation.signs 23 0xa372a2515231a3212130321032a7a3212130321032a7a271a32121303210a2712130321032a7a2732173a3713271))).map Grid.toRows)
private def box27686_21_gram1890_run0 : Option (Grid 12) := box27686_21_gram1890_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1890_run0_eq : (box27686_21_gram1880_right.bind (run row27686Orientation.signs 23 0xa372a2515231a3212130321032a7a3212130321032a7a271a32121303210a2712130321032a7a2732173a3713271)) = box27686_21_gram1890_run0 := by decide +kernel

private theorem box27686_21_gram1890_run : box27686_21_gram1880_right.bind (run row27686Orientation.signs 23 0xa372a2515231a3212130321032a7a3212130321032a7a271a32121303210a2712130321032a7a2732173a3713271) = box27686_21_gram1890_run0 :=
  box27686_21_gram1890_run0_eq

def box27686_21_gram1890 : Tree 12 := .close 23 0xa372a2515231a3212130321032a7a3212130321032a7a271a32121303210a2712130321032a7a2732173a3713271
private theorem box27686_21_gram1890_checked : box27686_21_gram1890.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1880_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1890_run (by decide +kernel)

def box27686_21_gram1880 : Tree 12 := .split 1 0x4371 3 7 (136658976288950) box27686_21_gram1881 box27686_21_gram1890
private theorem box27686_21_gram1880_checked : box27686_21_gram1880.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1878_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1880_run box27686_21_gram1880_left_eq box27686_21_gram1880_right_eq box27686_21_gram1881_checked box27686_21_gram1890_checked

def box27686_21_gram1878 : Tree 12 := .split 0 0x0 1 7 (-53920385570491) box27686_21_gram1879 box27686_21_gram1880
private theorem box27686_21_gram1878_checked : box27686_21_gram1878.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1877_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1878_run box27686_21_gram1878_left_eq box27686_21_gram1878_right_eq box27686_21_gram1879_checked box27686_21_gram1880_checked

private def box27686_21_gram1891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1877_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351))).map Grid.toRows)
private def box27686_21_gram1891_run0 : Option (Grid 12) := box27686_21_gram1891_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1891_run0_eq : (box27686_21_gram1877_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351)) = box27686_21_gram1891_run0 := by decide +kernel

private theorem box27686_21_gram1891_run : box27686_21_gram1877_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351) = box27686_21_gram1891_run0 :=
  box27686_21_gram1891_run0_eq

def box27686_21_gram1891 : Tree 12 := .close 11 0xa372a25152312130321032a7a273213032a7a273a351
private theorem box27686_21_gram1891_checked : box27686_21_gram1891.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1877_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1891_run (by decide +kernel)

def box27686_21_gram1877 : Tree 12 := .split 3 0x3210213032a7 1 10 (162126409134170) box27686_21_gram1878 box27686_21_gram1891
private theorem box27686_21_gram1877_checked : box27686_21_gram1877.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1876_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1877_run box27686_21_gram1877_left_eq box27686_21_gram1877_right_eq box27686_21_gram1878_checked box27686_21_gram1891_checked

private def box27686_21_gram1892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1876_right.bind (run row27686Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27686_21_gram1892_run0 : Option (Grid 12) := box27686_21_gram1892_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1892_run0_eq : (box27686_21_gram1876_right.bind (run row27686Orientation.signs 1 0x7043)) = box27686_21_gram1892_run0 := by decide +kernel

private theorem box27686_21_gram1892_run : box27686_21_gram1876_right.bind (run row27686Orientation.signs 1 0x7043) = box27686_21_gram1892_run0 :=
  box27686_21_gram1892_run0_eq

def box27686_21_gram1892 : Tree 12 := .close 1 0x7043
private theorem box27686_21_gram1892_checked : box27686_21_gram1892.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1876_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1892_run (by decide +kernel)

def box27686_21_gram1876 : Tree 12 := .split 0 0x0 3 7 (160389876897558) box27686_21_gram1877 box27686_21_gram1892
private theorem box27686_21_gram1876_checked : box27686_21_gram1876.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1874_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1876_run box27686_21_gram1876_left_eq box27686_21_gram1876_right_eq box27686_21_gram1877_checked box27686_21_gram1892_checked

def box27686_21_gram1874 : Tree 12 := .split 1 0xa351 1 7 (-82890168948621) box27686_21_gram1875 box27686_21_gram1876
theorem box27686_21_gram1874_checked : box27686_21_gram1874.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1806_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1874_run box27686_21_gram1874_left_eq box27686_21_gram1874_right_eq box27686_21_gram1875_checked box27686_21_gram1876_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
