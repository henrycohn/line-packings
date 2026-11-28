module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14.Bounds

/-! # Gram checks for row 12133 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_14_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram170_right.bind (run row12133Orientation.signs 6 0x904140319184438140818031))).map Grid.toRows)
private def box12133_14_gram184_run0 : Option (Grid 12) := box12133_14_gram184_run0Rows.map Grid.ofRows
private theorem box12133_14_gram184_run0_eq : (box12133_14_gram170_right.bind (run row12133Orientation.signs 6 0x904140319184438140818031)) = box12133_14_gram184_run0 := by decide +kernel

private theorem box12133_14_gram184_run : box12133_14_gram170_right.bind (run row12133Orientation.signs 6 0x904140319184438140818031) = box12133_14_gram184_run0 :=
  box12133_14_gram184_run0_eq

private def box12133_14_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram184_run0 0 0 4 8 (86717954804777) false).map Grid.toRows)
private def box12133_14_gram184_left : Option (Grid 12) := box12133_14_gram184_leftRows.map Grid.ofRows
private theorem box12133_14_gram184_left_eq : splitChild? row12133Orientation.signs box12133_14_gram184_run0 0 0 4 8 (86717954804777) false = box12133_14_gram184_left := by decide +kernel

private def box12133_14_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram184_run0 0 0 4 8 (86717954804777) true).map Grid.toRows)
private def box12133_14_gram184_right : Option (Grid 12) := box12133_14_gram184_rightRows.map Grid.ofRows
private theorem box12133_14_gram184_right_eq : splitChild? row12133Orientation.signs box12133_14_gram184_run0 0 0 4 8 (86717954804777) true = box12133_14_gram184_right := by decide +kernel

private def box12133_14_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram184_left.bind (run row12133Orientation.signs 32 0xb0626032b2312130321021b3b04363b2b23121303210b19821b38143324021304210b38442b3b231324021304210403132404210408343b180314031b198b384814343b1b498b198b38491848143))).map Grid.toRows)
private def box12133_14_gram185_run0 : Option (Grid 12) := box12133_14_gram185_run0Rows.map Grid.ofRows
private theorem box12133_14_gram185_run0_eq : (box12133_14_gram184_left.bind (run row12133Orientation.signs 32 0xb0626032b2312130321021b3b04363b2b23121303210b19821b38143324021304210b38442b3b231324021304210403132404210408343b180314031b198b384814343b1b498b198b38491848143)) = box12133_14_gram185_run0 := by decide +kernel

private def box12133_14_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram185_run0.bind (run row12133Orientation.signs 7 0xb0626032b2312130321021b3b043))).map Grid.toRows)
private def box12133_14_gram185_run32 : Option (Grid 12) := box12133_14_gram185_run32Rows.map Grid.ofRows
private theorem box12133_14_gram185_run32_eq : (box12133_14_gram185_run0.bind (run row12133Orientation.signs 7 0xb0626032b2312130321021b3b043)) = box12133_14_gram185_run32 := by decide +kernel

private theorem box12133_14_gram185_run : box12133_14_gram184_left.bind (run row12133Orientation.signs 39 0xb0626032b2312130321021b3b04363b2b23121303210b19821b38143324021304210b38442b3b231324021304210403132404210408343b180314031b198b384814343b1b498b198b38491848143) = box12133_14_gram185_run32 :=
  run_from_eq row12133Orientation.signs 32 7 0xb0626032b2312130321021b3b04363b2b23121303210b19821b38143324021304210b38442b3b231324021304210403132404210408343b180314031b198b384814343b1b498b198b38491848143 box12133_14_gram185_run0_eq (box12133_14_gram185_run32_eq)

def box12133_14_gram185 : Tree 12 := .close 39 0xb0626032b2312130321021b3b04363b2b23121303210b19821b38143324021304210b38442b3b231324021304210403132404210408343b180314031b198b384814343b1b498b198b38491848143
private theorem box12133_14_gram185_checked : box12133_14_gram185.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram184_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram185_run (by decide +kernel)

private def box12133_14_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram184_right.bind (run row12133Orientation.signs 10 0x4031b580b384b04343b1b38443b1b498b1989184))).map Grid.toRows)
private def box12133_14_gram186_run0 : Option (Grid 12) := box12133_14_gram186_run0Rows.map Grid.ofRows
private theorem box12133_14_gram186_run0_eq : (box12133_14_gram184_right.bind (run row12133Orientation.signs 10 0x4031b580b384b04343b1b38443b1b498b1989184)) = box12133_14_gram186_run0 := by decide +kernel

private theorem box12133_14_gram186_run : box12133_14_gram184_right.bind (run row12133Orientation.signs 10 0x4031b580b384b04343b1b38443b1b498b1989184) = box12133_14_gram186_run0 :=
  box12133_14_gram186_run0_eq

private def box12133_14_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram186_run0 0 0 1 10 (40062803476447) false).map Grid.toRows)
private def box12133_14_gram186_left : Option (Grid 12) := box12133_14_gram186_leftRows.map Grid.ofRows
private theorem box12133_14_gram186_left_eq : splitChild? row12133Orientation.signs box12133_14_gram186_run0 0 0 1 10 (40062803476447) false = box12133_14_gram186_left := by decide +kernel

private def box12133_14_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram186_run0 0 0 1 10 (40062803476447) true).map Grid.toRows)
private def box12133_14_gram186_right : Option (Grid 12) := box12133_14_gram186_rightRows.map Grid.ofRows
private theorem box12133_14_gram186_right_eq : splitChild? row12133Orientation.signs box12133_14_gram186_run0 0 0 1 10 (40062803476447) true = box12133_14_gram186_right := by decide +kernel

private def box12133_14_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram186_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_14_gram187_run0 : Option (Grid 12) := box12133_14_gram187_run0Rows.map Grid.ofRows
private theorem box12133_14_gram187_run0_eq : (box12133_14_gram186_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_14_gram187_run0 := by decide +kernel

private theorem box12133_14_gram187_run : box12133_14_gram186_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_14_gram187_run0 :=
  box12133_14_gram187_run0_eq

private def box12133_14_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram187_run0 0 0 1 8 (198291177810516) false).map Grid.toRows)
private def box12133_14_gram187_left : Option (Grid 12) := box12133_14_gram187_leftRows.map Grid.ofRows
private theorem box12133_14_gram187_left_eq : splitChild? row12133Orientation.signs box12133_14_gram187_run0 0 0 1 8 (198291177810516) false = box12133_14_gram187_left := by decide +kernel

private def box12133_14_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram187_run0 0 0 1 8 (198291177810516) true).map Grid.toRows)
private def box12133_14_gram187_right : Option (Grid 12) := box12133_14_gram187_rightRows.map Grid.ofRows
private theorem box12133_14_gram187_right_eq : splitChild? row12133Orientation.signs box12133_14_gram187_run0 0 0 1 8 (198291177810516) true = box12133_14_gram187_right := by decide +kernel

private def box12133_14_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram187_left.bind (run row12133Orientation.signs 32 0xb062b2312130321021b3607270a132402130421072b6a073a3b1b7a170a1ba51b231324021402130421042b35183a073b043a3b1ba51a0414031324021304210b5985398519842b351839580538032402130b3849384908442b3324042102130329570b3b04343b1a34140319580b280928053985098b3849384908443b1b731b031b198ba8591844081a8418031))).map Grid.toRows)
private def box12133_14_gram188_run0 : Option (Grid 12) := box12133_14_gram188_run0Rows.map Grid.ofRows
private theorem box12133_14_gram188_run0_eq : (box12133_14_gram187_left.bind (run row12133Orientation.signs 32 0xb062b2312130321021b3607270a132402130421072b6a073a3b1b7a170a1ba51b231324021402130421042b35183a073b043a3b1ba51a0414031324021304210b5985398519842b351839580538032402130b3849384908442b3324042102130329570b3b04343b1a34140319580b280928053985098b3849384908443b1b731b031b198ba8591844081a8418031)) = box12133_14_gram188_run0 := by decide +kernel

private def box12133_14_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram188_run0.bind (run row12133Orientation.signs 32 0xb062b2312130321021b3607270a132402130421072b6a073a3b1b7a170a1ba51b231324021402130421042b35183a073b043a3b1ba51a0414031324021304210b5985398519842b3518395805380))).map Grid.toRows)
private def box12133_14_gram188_run32 : Option (Grid 12) := box12133_14_gram188_run32Rows.map Grid.ofRows
private theorem box12133_14_gram188_run32_eq : (box12133_14_gram188_run0.bind (run row12133Orientation.signs 32 0xb062b2312130321021b3607270a132402130421072b6a073a3b1b7a170a1ba51b231324021402130421042b35183a073b043a3b1ba51a0414031324021304210b5985398519842b3518395805380)) = box12133_14_gram188_run32 := by decide +kernel

private def box12133_14_gram188_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram188_run32.bind (run row12133Orientation.signs 7 0xb062b2312130321021b3607270a1))).map Grid.toRows)
private def box12133_14_gram188_run64 : Option (Grid 12) := box12133_14_gram188_run64Rows.map Grid.ofRows
private theorem box12133_14_gram188_run64_eq : (box12133_14_gram188_run32.bind (run row12133Orientation.signs 7 0xb062b2312130321021b3607270a1)) = box12133_14_gram188_run64 := by decide +kernel

private theorem box12133_14_gram188_run : box12133_14_gram187_left.bind (run row12133Orientation.signs 71 0xb062b2312130321021b3607270a132402130421072b6a073a3b1b7a170a1ba51b231324021402130421042b35183a073b043a3b1ba51a0414031324021304210b5985398519842b351839580538032402130b3849384908442b3324042102130329570b3b04343b1a34140319580b280928053985098b3849384908443b1b731b031b198ba8591844081a8418031) = box12133_14_gram188_run64 :=
  run_from_eq row12133Orientation.signs 32 39 0xb062b2312130321021b3607270a132402130421072b6a073a3b1b7a170a1ba51b231324021402130421042b35183a073b043a3b1ba51a0414031324021304210b5985398519842b351839580538032402130b3849384908442b3324042102130329570b3b04343b1a34140319580b280928053985098b3849384908443b1b731b031b198ba8591844081a8418031 box12133_14_gram188_run0_eq (run_from_eq row12133Orientation.signs 32 7 0xb062b2312130321021b3607270a132402130421072b6a073a3b1b7a170a1ba51b231324021402130421042b35183a073b043a3b1ba51a0414031324021304210b5985398519842b3518395805380 box12133_14_gram188_run32_eq (box12133_14_gram188_run64_eq))

def box12133_14_gram188 : Tree 12 := .close 71 0xb062b2312130321021b3607270a132402130421072b6a073a3b1b7a170a1ba51b231324021402130421042b35183a073b043a3b1ba51a0414031324021304210b5985398519842b351839580538032402130b3849384908442b3324042102130329570b3b04343b1a34140319580b280928053985098b3849384908443b1b731b031b198ba8591844081a8418031
private theorem box12133_14_gram188_checked : box12133_14_gram188.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram187_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram188_run (by decide +kernel)

private def box12133_14_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram187_right.bind (run row12133Orientation.signs 32 0x80b440b3b062b2312130321060959085908421b365b2b2314031958032402130421032105098908442b321b3324021304210b38442b343b14031324021304210b38442b343b1b231215032404210b198519850989184908440838031))).map Grid.toRows)
private def box12133_14_gram189_run0 : Option (Grid 12) := box12133_14_gram189_run0Rows.map Grid.ofRows
private theorem box12133_14_gram189_run0_eq : (box12133_14_gram187_right.bind (run row12133Orientation.signs 32 0x80b440b3b062b2312130321060959085908421b365b2b2314031958032402130421032105098908442b321b3324021304210b38442b343b14031324021304210b38442b343b1b231215032404210b198519850989184908440838031)) = box12133_14_gram189_run0 := by decide +kernel

private def box12133_14_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram189_run0.bind (run row12133Orientation.signs 14 0x80b440b3b062b2312130321060959085908421b365b2b23140319580))).map Grid.toRows)
private def box12133_14_gram189_run32 : Option (Grid 12) := box12133_14_gram189_run32Rows.map Grid.ofRows
private theorem box12133_14_gram189_run32_eq : (box12133_14_gram189_run0.bind (run row12133Orientation.signs 14 0x80b440b3b062b2312130321060959085908421b365b2b23140319580)) = box12133_14_gram189_run32 := by decide +kernel

private theorem box12133_14_gram189_run : box12133_14_gram187_right.bind (run row12133Orientation.signs 46 0x80b440b3b062b2312130321060959085908421b365b2b2314031958032402130421032105098908442b321b3324021304210b38442b343b14031324021304210b38442b343b1b231215032404210b198519850989184908440838031) = box12133_14_gram189_run32 :=
  run_from_eq row12133Orientation.signs 32 14 0x80b440b3b062b2312130321060959085908421b365b2b2314031958032402130421032105098908442b321b3324021304210b38442b343b14031324021304210b38442b343b1b231215032404210b198519850989184908440838031 box12133_14_gram189_run0_eq (box12133_14_gram189_run32_eq)

def box12133_14_gram189 : Tree 12 := .close 46 0x80b440b3b062b2312130321060959085908421b365b2b2314031958032402130421032105098908442b321b3324021304210b38442b343b14031324021304210b38442b343b1b231215032404210b198519850989184908440838031
private theorem box12133_14_gram189_checked : box12133_14_gram189.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram187_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram189_run (by decide +kernel)

def box12133_14_gram187 : Tree 12 := .split 1 0x42a1 1 8 (198291177810516) box12133_14_gram188 box12133_14_gram189
private theorem box12133_14_gram187_checked : box12133_14_gram187.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram186_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram187_run box12133_14_gram187_left_eq box12133_14_gram187_right_eq box12133_14_gram188_checked box12133_14_gram189_checked

private theorem box12133_14_gram190_run : box12133_14_gram186_right.bind (run row12133Orientation.signs 0 0x0) = box12133_14_gram186_right :=
  run_from_zero row12133Orientation.signs 0 box12133_14_gram186_right

private def box12133_14_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram186_right 0 0 1 8 (198291177810516) false).map Grid.toRows)
private def box12133_14_gram190_left : Option (Grid 12) := box12133_14_gram190_leftRows.map Grid.ofRows
private theorem box12133_14_gram190_left_eq : splitChild? row12133Orientation.signs box12133_14_gram186_right 0 0 1 8 (198291177810516) false = box12133_14_gram190_left := by decide +kernel

private def box12133_14_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram186_right 0 0 1 8 (198291177810516) true).map Grid.toRows)
private def box12133_14_gram190_right : Option (Grid 12) := box12133_14_gram190_rightRows.map Grid.ofRows
private theorem box12133_14_gram190_right_eq : splitChild? row12133Orientation.signs box12133_14_gram186_right 0 0 1 8 (198291177810516) true = box12133_14_gram190_right := by decide +kernel

private def box12133_14_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram190_left.bind (run row12133Orientation.signs 32 0x95b854b872b6b7a1b5a1b271ba512130519872b6b7a651a43240421096ba95b854b8b7a1b5a1b271ba51a951213051a454b85198a6b772b6b7a6b7a1b5a1ba519280324051a49084421095b854b853985198a6b7b5a151a493844031958054b8908443b1b5a142a15183b2a1ba41403153805398b19851985098ba85ba8493849184908443814081a8418031))).map Grid.toRows)
private def box12133_14_gram191_run0 : Option (Grid 12) := box12133_14_gram191_run0Rows.map Grid.ofRows
private theorem box12133_14_gram191_run0_eq : (box12133_14_gram190_left.bind (run row12133Orientation.signs 32 0x95b854b872b6b7a1b5a1b271ba512130519872b6b7a651a43240421096ba95b854b8b7a1b5a1b271ba51a951213051a454b85198a6b772b6b7a6b7a1b5a1ba519280324051a49084421095b854b853985198a6b7b5a151a493844031958054b8908443b1b5a142a15183b2a1ba41403153805398b19851985098ba85ba8493849184908443814081a8418031)) = box12133_14_gram191_run0 := by decide +kernel

private def box12133_14_gram191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram191_run0.bind (run row12133Orientation.signs 32 0x95b854b872b6b7a1b5a1b271ba512130519872b6b7a651a43240421096ba95b854b8b7a1b5a1b271ba51a951213051a454b85198a6b772b6b7a6b7a1b5a1ba519280324051a49084421095b8))).map Grid.toRows)
private def box12133_14_gram191_run32 : Option (Grid 12) := box12133_14_gram191_run32Rows.map Grid.ofRows
private theorem box12133_14_gram191_run32_eq : (box12133_14_gram191_run0.bind (run row12133Orientation.signs 32 0x95b854b872b6b7a1b5a1b271ba512130519872b6b7a651a43240421096ba95b854b8b7a1b5a1b271ba51a951213051a454b85198a6b772b6b7a6b7a1b5a1ba519280324051a49084421095b8)) = box12133_14_gram191_run32 := by decide +kernel

private def box12133_14_gram191_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram191_run32.bind (run row12133Orientation.signs 6 0x95b854b872b6b7a1b5a1b271))).map Grid.toRows)
private def box12133_14_gram191_run64 : Option (Grid 12) := box12133_14_gram191_run64Rows.map Grid.ofRows
private theorem box12133_14_gram191_run64_eq : (box12133_14_gram191_run32.bind (run row12133Orientation.signs 6 0x95b854b872b6b7a1b5a1b271)) = box12133_14_gram191_run64 := by decide +kernel

private theorem box12133_14_gram191_run : box12133_14_gram190_left.bind (run row12133Orientation.signs 70 0x95b854b872b6b7a1b5a1b271ba512130519872b6b7a651a43240421096ba95b854b8b7a1b5a1b271ba51a951213051a454b85198a6b772b6b7a6b7a1b5a1ba519280324051a49084421095b854b853985198a6b7b5a151a493844031958054b8908443b1b5a142a15183b2a1ba41403153805398b19851985098ba85ba8493849184908443814081a8418031) = box12133_14_gram191_run64 :=
  run_from_eq row12133Orientation.signs 32 38 0x95b854b872b6b7a1b5a1b271ba512130519872b6b7a651a43240421096ba95b854b8b7a1b5a1b271ba51a951213051a454b85198a6b772b6b7a6b7a1b5a1ba519280324051a49084421095b854b853985198a6b7b5a151a493844031958054b8908443b1b5a142a15183b2a1ba41403153805398b19851985098ba85ba8493849184908443814081a8418031 box12133_14_gram191_run0_eq (run_from_eq row12133Orientation.signs 32 6 0x95b854b872b6b7a1b5a1b271ba512130519872b6b7a651a43240421096ba95b854b8b7a1b5a1b271ba51a951213051a454b85198a6b772b6b7a6b7a1b5a1ba519280324051a49084421095b8 box12133_14_gram191_run32_eq (box12133_14_gram191_run64_eq))

private def box12133_14_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram191_run64 0 0 4 8 (95311029166740) false).map Grid.toRows)
private def box12133_14_gram191_left : Option (Grid 12) := box12133_14_gram191_leftRows.map Grid.ofRows
private theorem box12133_14_gram191_left_eq : splitChild? row12133Orientation.signs box12133_14_gram191_run64 0 0 4 8 (95311029166740) false = box12133_14_gram191_left := by decide +kernel

private def box12133_14_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram191_run64 0 0 4 8 (95311029166740) true).map Grid.toRows)
private def box12133_14_gram191_right : Option (Grid 12) := box12133_14_gram191_rightRows.map Grid.ofRows
private theorem box12133_14_gram191_right_eq : splitChild? row12133Orientation.signs box12133_14_gram191_run64 0 0 4 8 (95311029166740) true = box12133_14_gram191_right := by decide +kernel

private def box12133_14_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram191_left.bind (run row12133Orientation.signs 32 0xb062b231b031213060a996b8a6b721b5329586b4a0b451a4b3849384a073b052a3b143b1b5a1a951ba41a941903164ba86b964b954b8b4985398b198519893849184908470b3))).map Grid.toRows)
private def box12133_14_gram192_run0 : Option (Grid 12) := box12133_14_gram192_run0Rows.map Grid.ofRows
private theorem box12133_14_gram192_run0_eq : (box12133_14_gram191_left.bind (run row12133Orientation.signs 32 0xb062b231b031213060a996b8a6b721b5329586b4a0b451a4b3849384a073b052a3b143b1b5a1a951ba41a941903164ba86b964b954b8b4985398b198519893849184908470b3)) = box12133_14_gram192_run0 := by decide +kernel

private def box12133_14_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram192_run0.bind (run row12133Orientation.signs 3 0xb062b231b031))).map Grid.toRows)
private def box12133_14_gram192_run32 : Option (Grid 12) := box12133_14_gram192_run32Rows.map Grid.ofRows
private theorem box12133_14_gram192_run32_eq : (box12133_14_gram192_run0.bind (run row12133Orientation.signs 3 0xb062b231b031)) = box12133_14_gram192_run32 := by decide +kernel

private theorem box12133_14_gram192_run : box12133_14_gram191_left.bind (run row12133Orientation.signs 35 0xb062b231b031213060a996b8a6b721b5329586b4a0b451a4b3849384a073b052a3b143b1b5a1a951ba41a941903164ba86b964b954b8b4985398b198519893849184908470b3) = box12133_14_gram192_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0xb062b231b031213060a996b8a6b721b5329586b4a0b451a4b3849384a073b052a3b143b1b5a1a951ba41a941903164ba86b964b954b8b4985398b198519893849184908470b3 box12133_14_gram192_run0_eq (box12133_14_gram192_run32_eq)

def box12133_14_gram192 : Tree 12 := .close 35 0xb062b231b031213060a996b8a6b721b5329586b4a0b451a4b3849384a073b052a3b143b1b5a1a951ba41a941903164ba86b964b954b8b4985398b198519893849184908470b3
private theorem box12133_14_gram192_checked : box12133_14_gram192.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram191_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram192_run (by decide +kernel)

private def box12133_14_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram191_right.bind (run row12133Orientation.signs 32 0x72b1b76121306120321061a960a996b861b8a6b721b772b6b7a686b4a0b4b1a4a073b052a3b1b7a1b5a1b271ba51a951ba41a941213096ba64ba86b964b9b498b1985198a6b772b6329551a493849184908470b3b271a951))).map Grid.toRows)
private def box12133_14_gram193_run0 : Option (Grid 12) := box12133_14_gram193_run0Rows.map Grid.ofRows
private theorem box12133_14_gram193_run0_eq : (box12133_14_gram191_right.bind (run row12133Orientation.signs 32 0x72b1b76121306120321061a960a996b861b8a6b721b772b6b7a686b4a0b4b1a4a073b052a3b1b7a1b5a1b271ba51a951ba41a941213096ba64ba86b964b9b498b1985198a6b772b6329551a493849184908470b3b271a951)) = box12133_14_gram193_run0 := by decide +kernel

private def box12133_14_gram193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram193_run0.bind (run row12133Orientation.signs 12 0x72b1b76121306120321061a960a996b861b8a6b721b772b6))).map Grid.toRows)
private def box12133_14_gram193_run32 : Option (Grid 12) := box12133_14_gram193_run32Rows.map Grid.ofRows
private theorem box12133_14_gram193_run32_eq : (box12133_14_gram193_run0.bind (run row12133Orientation.signs 12 0x72b1b76121306120321061a960a996b861b8a6b721b772b6)) = box12133_14_gram193_run32 := by decide +kernel

private theorem box12133_14_gram193_run : box12133_14_gram191_right.bind (run row12133Orientation.signs 44 0x72b1b76121306120321061a960a996b861b8a6b721b772b6b7a686b4a0b4b1a4a073b052a3b1b7a1b5a1b271ba51a951ba41a941213096ba64ba86b964b9b498b1985198a6b772b6329551a493849184908470b3b271a951) = box12133_14_gram193_run32 :=
  run_from_eq row12133Orientation.signs 32 12 0x72b1b76121306120321061a960a996b861b8a6b721b772b6b7a686b4a0b4b1a4a073b052a3b1b7a1b5a1b271ba51a951ba41a941213096ba64ba86b964b9b498b1985198a6b772b6329551a493849184908470b3b271a951 box12133_14_gram193_run0_eq (box12133_14_gram193_run32_eq)

def box12133_14_gram193 : Tree 12 := .close 44 0x72b1b76121306120321061a960a996b861b8a6b721b772b6b7a686b4a0b4b1a4a073b052a3b1b7a1b5a1b271ba51a951ba41a941213096ba64ba86b964b9b498b1985198a6b772b6329551a493849184908470b3b271a951
private theorem box12133_14_gram193_checked : box12133_14_gram193.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram191_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram193_run (by decide +kernel)

def box12133_14_gram191 : Tree 12 := .split 70 0x95b854b872b6b7a1b5a1b271ba512130519872b6b7a651a43240421096ba95b854b8b7a1b5a1b271ba51a951213051a454b85198a6b772b6b7a6b7a1b5a1ba519280324051a49084421095b854b853985198a6b7b5a151a493844031958054b8908443b1b5a142a15183b2a1ba41403153805398b19851985098ba85ba8493849184908443814081a8418031 4 8 (95311029166740) box12133_14_gram192 box12133_14_gram193
private theorem box12133_14_gram191_checked : box12133_14_gram191.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram190_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram191_run box12133_14_gram191_left_eq box12133_14_gram191_right_eq box12133_14_gram192_checked box12133_14_gram193_checked

private def box12133_14_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram190_right.bind (run row12133Orientation.signs 32 0xb062b2312130321060a9a6b7b7a6a0b4b1a4908421b3b043b06243b1b7a1ba51a951ba41b231403196a0324021402130421060a95198a6b7b7a69085a0b4b1a4b384908442b3b05243b1b7a1b5a1ba51a951ba414031958032402130421096ba5098b1a451a4908443b14031a950425032402130421054b8b5985198a6b7b7a6ba859085a8b4b1a4b38443b1ba41a941a041b5809580215032404210b19851985098ba85ba84918490844083a8418031))).map Grid.toRows)
private def box12133_14_gram194_run0 : Option (Grid 12) := box12133_14_gram194_run0Rows.map Grid.ofRows
private theorem box12133_14_gram194_run0_eq : (box12133_14_gram190_right.bind (run row12133Orientation.signs 32 0xb062b2312130321060a9a6b7b7a6a0b4b1a4908421b3b043b06243b1b7a1ba51a951ba41b231403196a0324021402130421060a95198a6b7b7a69085a0b4b1a4b384908442b3b05243b1b7a1b5a1ba51a951ba414031958032402130421096ba5098b1a451a4908443b14031a950425032402130421054b8b5985198a6b7b7a6ba859085a8b4b1a4b38443b1ba41a941a041b5809580215032404210b19851985098ba85ba84918490844083a8418031)) = box12133_14_gram194_run0 := by decide +kernel

private def box12133_14_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram194_run0.bind (run row12133Orientation.signs 32 0xb062b2312130321060a9a6b7b7a6a0b4b1a4908421b3b043b06243b1b7a1ba51a951ba41b231403196a0324021402130421060a95198a6b7b7a69085a0b4b1a4b384908442b3b05243b1b7a1b5a1ba51a951ba414031958032402130421096ba5098b1a451a4908443b14031a9504250))).map Grid.toRows)
private def box12133_14_gram194_run32 : Option (Grid 12) := box12133_14_gram194_run32Rows.map Grid.ofRows
private theorem box12133_14_gram194_run32_eq : (box12133_14_gram194_run0.bind (run row12133Orientation.signs 32 0xb062b2312130321060a9a6b7b7a6a0b4b1a4908421b3b043b06243b1b7a1ba51a951ba41b231403196a0324021402130421060a95198a6b7b7a69085a0b4b1a4b384908442b3b05243b1b7a1b5a1ba51a951ba414031958032402130421096ba5098b1a451a4908443b14031a9504250)) = box12133_14_gram194_run32 := by decide +kernel

private def box12133_14_gram194_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram194_run32.bind (run row12133Orientation.signs 24 0xb062b2312130321060a9a6b7b7a6a0b4b1a4908421b3b043b06243b1b7a1ba51a951ba41b231403196a0324021402130))).map Grid.toRows)
private def box12133_14_gram194_run64 : Option (Grid 12) := box12133_14_gram194_run64Rows.map Grid.ofRows
private theorem box12133_14_gram194_run64_eq : (box12133_14_gram194_run32.bind (run row12133Orientation.signs 24 0xb062b2312130321060a9a6b7b7a6a0b4b1a4908421b3b043b06243b1b7a1ba51a951ba41b231403196a0324021402130)) = box12133_14_gram194_run64 := by decide +kernel

private theorem box12133_14_gram194_run : box12133_14_gram190_right.bind (run row12133Orientation.signs 88 0xb062b2312130321060a9a6b7b7a6a0b4b1a4908421b3b043b06243b1b7a1ba51a951ba41b231403196a0324021402130421060a95198a6b7b7a69085a0b4b1a4b384908442b3b05243b1b7a1b5a1ba51a951ba414031958032402130421096ba5098b1a451a4908443b14031a950425032402130421054b8b5985198a6b7b7a6ba859085a8b4b1a4b38443b1ba41a941a041b5809580215032404210b19851985098ba85ba84918490844083a8418031) = box12133_14_gram194_run64 :=
  run_from_eq row12133Orientation.signs 32 56 0xb062b2312130321060a9a6b7b7a6a0b4b1a4908421b3b043b06243b1b7a1ba51a951ba41b231403196a0324021402130421060a95198a6b7b7a69085a0b4b1a4b384908442b3b05243b1b7a1b5a1ba51a951ba414031958032402130421096ba5098b1a451a4908443b14031a950425032402130421054b8b5985198a6b7b7a6ba859085a8b4b1a4b38443b1ba41a941a041b5809580215032404210b19851985098ba85ba84918490844083a8418031 box12133_14_gram194_run0_eq (run_from_eq row12133Orientation.signs 32 24 0xb062b2312130321060a9a6b7b7a6a0b4b1a4908421b3b043b06243b1b7a1ba51a951ba41b231403196a0324021402130421060a95198a6b7b7a69085a0b4b1a4b384908442b3b05243b1b7a1b5a1ba51a951ba414031958032402130421096ba5098b1a451a4908443b14031a9504250 box12133_14_gram194_run32_eq (box12133_14_gram194_run64_eq))

def box12133_14_gram194 : Tree 12 := .close 88 0xb062b2312130321060a9a6b7b7a6a0b4b1a4908421b3b043b06243b1b7a1ba51a951ba41b231403196a0324021402130421060a95198a6b7b7a69085a0b4b1a4b384908442b3b05243b1b7a1b5a1ba51a951ba414031958032402130421096ba5098b1a451a4908443b14031a950425032402130421054b8b5985198a6b7b7a6ba859085a8b4b1a4b38443b1ba41a941a041b5809580215032404210b19851985098ba85ba84918490844083a8418031
private theorem box12133_14_gram194_checked : box12133_14_gram194.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram190_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram194_run (by decide +kernel)

def box12133_14_gram190 : Tree 12 := .split 0 0x0 1 8 (198291177810516) box12133_14_gram191 box12133_14_gram194
private theorem box12133_14_gram190_checked : box12133_14_gram190.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram186_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram190_run box12133_14_gram190_left_eq box12133_14_gram190_right_eq box12133_14_gram191_checked box12133_14_gram194_checked

def box12133_14_gram186 : Tree 12 := .split 10 0x4031b580b384b04343b1b38443b1b498b1989184 1 10 (40062803476447) box12133_14_gram187 box12133_14_gram190
private theorem box12133_14_gram186_checked : box12133_14_gram186.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram184_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram186_run box12133_14_gram186_left_eq box12133_14_gram186_right_eq box12133_14_gram187_checked box12133_14_gram190_checked

def box12133_14_gram184 : Tree 12 := .split 6 0x904140319184438140818031 4 8 (86717954804777) box12133_14_gram185 box12133_14_gram186
theorem box12133_14_gram184_checked : box12133_14_gram184.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram170_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram184_run box12133_14_gram184_left_eq box12133_14_gram184_right_eq box12133_14_gram185_checked box12133_14_gram186_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
