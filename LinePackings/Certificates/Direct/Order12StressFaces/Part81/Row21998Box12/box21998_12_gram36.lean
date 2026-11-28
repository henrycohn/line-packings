module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box12.Bounds

/-! # Gram checks for row 21998 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21998_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram35_left.bind (run row21998Orientation.signs 8 0x91309720b09392839083918081308410))).map Grid.toRows)
private def box21998_12_gram36_run0 : Option (Grid 12) := box21998_12_gram36_run0Rows.map Grid.ofRows
private theorem box21998_12_gram36_run0_eq : (box21998_12_gram35_left.bind (run row21998Orientation.signs 8 0x91309720b09392839083918081308410)) = box21998_12_gram36_run0 := by decide +kernel

private theorem box21998_12_gram36_run : box21998_12_gram35_left.bind (run row21998Orientation.signs 8 0x91309720b09392839083918081308410) = box21998_12_gram36_run0 :=
  box21998_12_gram36_run0_eq

private def box21998_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram36_run0 0 0 2 8 (95018334641481) false).map Grid.toRows)
private def box21998_12_gram36_left : Option (Grid 12) := box21998_12_gram36_leftRows.map Grid.ofRows
private theorem box21998_12_gram36_left_eq : splitChild? row21998Orientation.signs box21998_12_gram36_run0 0 0 2 8 (95018334641481) false = box21998_12_gram36_left := by decide +kernel

private def box21998_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram36_run0 0 0 2 8 (95018334641481) true).map Grid.toRows)
private def box21998_12_gram36_right : Option (Grid 12) := box21998_12_gram36_rightRows.map Grid.ofRows
private theorem box21998_12_gram36_right_eq : splitChild? row21998Orientation.signs box21998_12_gram36_run0 0 0 2 8 (95018334641481) true = box21998_12_gram36_right := by decide +kernel

private def box21998_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram36_left.bind (run row21998Orientation.signs 7 0x7190978171909781719076827082))).map Grid.toRows)
private def box21998_12_gram37_run0 : Option (Grid 12) := box21998_12_gram37_run0Rows.map Grid.ofRows
private theorem box21998_12_gram37_run0_eq : (box21998_12_gram36_left.bind (run row21998Orientation.signs 7 0x7190978171909781719076827082)) = box21998_12_gram37_run0 := by decide +kernel

private theorem box21998_12_gram37_run : box21998_12_gram36_left.bind (run row21998Orientation.signs 7 0x7190978171909781719076827082) = box21998_12_gram37_run0 :=
  box21998_12_gram37_run0_eq

private def box21998_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram37_run0 0 0 0 8 (175227187599351) false).map Grid.toRows)
private def box21998_12_gram37_left : Option (Grid 12) := box21998_12_gram37_leftRows.map Grid.ofRows
private theorem box21998_12_gram37_left_eq : splitChild? row21998Orientation.signs box21998_12_gram37_run0 0 0 0 8 (175227187599351) false = box21998_12_gram37_left := by decide +kernel

private def box21998_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram37_run0 0 0 0 8 (175227187599351) true).map Grid.toRows)
private def box21998_12_gram37_right : Option (Grid 12) := box21998_12_gram37_rightRows.map Grid.ofRows
private theorem box21998_12_gram37_right_eq : splitChild? row21998Orientation.signs box21998_12_gram37_run0 0 0 0 8 (175227187599351) true = box21998_12_gram37_right := by decide +kernel

private def box21998_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram37_left.bind (run row21998Orientation.signs 32 0x74bab732b49074909460b2536072768240919781b05153218690769071909460b1986082b832409197818690719094609130b0939083b2532153738270826082328021808130))).map Grid.toRows)
private def box21998_12_gram38_run0 : Option (Grid 12) := box21998_12_gram38_run0Rows.map Grid.ofRows
private theorem box21998_12_gram38_run0_eq : (box21998_12_gram37_left.bind (run row21998Orientation.signs 32 0x74bab732b49074909460b2536072768240919781b05153218690769071909460b1986082b832409197818690719094609130b0939083b2532153738270826082328021808130)) = box21998_12_gram38_run0 := by decide +kernel

private def box21998_12_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram38_run0.bind (run row21998Orientation.signs 3 0x74bab732b490))).map Grid.toRows)
private def box21998_12_gram38_run32 : Option (Grid 12) := box21998_12_gram38_run32Rows.map Grid.ofRows
private theorem box21998_12_gram38_run32_eq : (box21998_12_gram38_run0.bind (run row21998Orientation.signs 3 0x74bab732b490)) = box21998_12_gram38_run32 := by decide +kernel

private theorem box21998_12_gram38_run : box21998_12_gram37_left.bind (run row21998Orientation.signs 35 0x74bab732b49074909460b2536072768240919781b05153218690769071909460b1986082b832409197818690719094609130b0939083b2532153738270826082328021808130) = box21998_12_gram38_run32 :=
  run_from_eq row21998Orientation.signs 32 3 0x74bab732b49074909460b2536072768240919781b05153218690769071909460b1986082b832409197818690719094609130b0939083b2532153738270826082328021808130 box21998_12_gram38_run0_eq (box21998_12_gram38_run32_eq)

def box21998_12_gram38 : Tree 12 := .close 35 0x74bab732b49074909460b2536072768240919781b05153218690769071909460b1986082b832409197818690719094609130b0939083b2532153738270826082328021808130
private theorem box21998_12_gram38_checked : box21998_12_gram38.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box21998_12_gram38_run (by decide +kernel)

private def box21998_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram37_right.bind (run row21998Orientation.signs 32 0x84214280824021308120321084a7428721877194a8748472a842849174914091978194717190946074baa287428742867194409197818690b49074907190946074baa897607284914091b490946076826072409142318690946076826072409186909460768260724091b05176909460b1986072b832b732769197817190619091309083b253738270829781328021808130))).map Grid.toRows)
private def box21998_12_gram39_run0 : Option (Grid 12) := box21998_12_gram39_run0Rows.map Grid.ofRows
private theorem box21998_12_gram39_run0_eq : (box21998_12_gram37_right.bind (run row21998Orientation.signs 32 0x84214280824021308120321084a7428721877194a8748472a842849174914091978194717190946074baa287428742867194409197818690b49074907190946074baa897607284914091b490946076826072409142318690946076826072409186909460768260724091b05176909460b1986072b832b732769197817190619091309083b253738270829781328021808130)) = box21998_12_gram39_run0 := by decide +kernel

private def box21998_12_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram39_run0.bind (run row21998Orientation.signs 32 0x84214280824021308120321084a7428721877194a8748472a842849174914091978194717190946074baa287428742867194409197818690b49074907190946074baa897607284914091b490946076826072))).map Grid.toRows)
private def box21998_12_gram39_run32 : Option (Grid 12) := box21998_12_gram39_run32Rows.map Grid.ofRows
private theorem box21998_12_gram39_run32_eq : (box21998_12_gram39_run0.bind (run row21998Orientation.signs 32 0x84214280824021308120321084a7428721877194a8748472a842849174914091978194717190946074baa287428742867194409197818690b49074907190946074baa897607284914091b490946076826072)) = box21998_12_gram39_run32 := by decide +kernel

private def box21998_12_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram39_run32.bind (run row21998Orientation.signs 9 0x84214280824021308120321084a742872187))).map Grid.toRows)
private def box21998_12_gram39_run64 : Option (Grid 12) := box21998_12_gram39_run64Rows.map Grid.ofRows
private theorem box21998_12_gram39_run64_eq : (box21998_12_gram39_run32.bind (run row21998Orientation.signs 9 0x84214280824021308120321084a742872187)) = box21998_12_gram39_run64 := by decide +kernel

private theorem box21998_12_gram39_run : box21998_12_gram37_right.bind (run row21998Orientation.signs 73 0x84214280824021308120321084a7428721877194a8748472a842849174914091978194717190946074baa287428742867194409197818690b49074907190946074baa897607284914091b490946076826072409142318690946076826072409186909460768260724091b05176909460b1986072b832b732769197817190619091309083b253738270829781328021808130) = box21998_12_gram39_run64 :=
  run_from_eq row21998Orientation.signs 32 41 0x84214280824021308120321084a7428721877194a8748472a842849174914091978194717190946074baa287428742867194409197818690b49074907190946074baa897607284914091b490946076826072409142318690946076826072409186909460768260724091b05176909460b1986072b832b732769197817190619091309083b253738270829781328021808130 box21998_12_gram39_run0_eq (run_from_eq row21998Orientation.signs 32 9 0x84214280824021308120321084a7428721877194a8748472a842849174914091978194717190946074baa287428742867194409197818690b49074907190946074baa897607284914091b490946076826072 box21998_12_gram39_run32_eq (box21998_12_gram39_run64_eq))

def box21998_12_gram39 : Tree 12 := .close 73 0x84214280824021308120321084a7428721877194a8748472a842849174914091978194717190946074baa287428742867194409197818690b49074907190946074baa897607284914091b490946076826072409142318690946076826072409186909460768260724091b05176909460b1986072b832b732769197817190619091309083b253738270829781328021808130
private theorem box21998_12_gram39_checked : box21998_12_gram39.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram37_right = true :=
  Tree.checkToFrom_close_eq box21998_12_gram39_run (by decide +kernel)

def box21998_12_gram37 : Tree 12 := .split 7 0x7190978171909781719076827082 0 8 (175227187599351) box21998_12_gram38 box21998_12_gram39
private theorem box21998_12_gram37_checked : box21998_12_gram37.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram36_left = true :=
  Tree.checkToFrom_split_eq box21998_12_gram37_run box21998_12_gram37_left_eq box21998_12_gram37_right_eq box21998_12_gram38_checked box21998_12_gram39_checked

private theorem box21998_12_gram40_run : box21998_12_gram36_right.bind (run row21998Orientation.signs 0 0x0) = box21998_12_gram36_right :=
  run_from_zero row21998Orientation.signs 0 box21998_12_gram36_right

private def box21998_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram36_right 0 0 0 8 (175227187599351) false).map Grid.toRows)
private def box21998_12_gram40_left : Option (Grid 12) := box21998_12_gram40_leftRows.map Grid.ofRows
private theorem box21998_12_gram40_left_eq : splitChild? row21998Orientation.signs box21998_12_gram36_right 0 0 0 8 (175227187599351) false = box21998_12_gram40_left := by decide +kernel

private def box21998_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram36_right 0 0 0 8 (175227187599351) true).map Grid.toRows)
private def box21998_12_gram40_right : Option (Grid 12) := box21998_12_gram40_rightRows.map Grid.ofRows
private theorem box21998_12_gram40_right_eq : splitChild? row21998Orientation.signs box21998_12_gram36_right 0 0 0 8 (175227187599351) true = box21998_12_gram40_right := by decide +kernel

private def box21998_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram40_left.bind (run row21998Orientation.signs 32 0x807470648491409184718490749094709460764074ba7185768260528690b49074907190946065926052b7324091b051946095109210b198b253659273826052b132769170914091978165819281b851852153215021869071906190978094609130951092103210b198738571852185b09391839083b25365827082b832b1323251853185215321502121808130))).map Grid.toRows)
private def box21998_12_gram41_run0 : Option (Grid 12) := box21998_12_gram41_run0Rows.map Grid.ofRows
private theorem box21998_12_gram41_run0_eq : (box21998_12_gram40_left.bind (run row21998Orientation.signs 32 0x807470648491409184718490749094709460764074ba7185768260528690b49074907190946065926052b7324091b051946095109210b198b253659273826052b132769170914091978165819281b851852153215021869071906190978094609130951092103210b198738571852185b09391839083b25365827082b832b1323251853185215321502121808130)) = box21998_12_gram41_run0 := by decide +kernel

private def box21998_12_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram41_run0.bind (run row21998Orientation.signs 32 0x807470648491409184718490749094709460764074ba7185768260528690b49074907190946065926052b7324091b051946095109210b198b253659273826052b132769170914091978165819281))).map Grid.toRows)
private def box21998_12_gram41_run32 : Option (Grid 12) := box21998_12_gram41_run32Rows.map Grid.ofRows
private theorem box21998_12_gram41_run32_eq : (box21998_12_gram41_run0.bind (run row21998Orientation.signs 32 0x807470648491409184718490749094709460764074ba7185768260528690b49074907190946065926052b7324091b051946095109210b198b253659273826052b132769170914091978165819281)) = box21998_12_gram41_run32 := by decide +kernel

private def box21998_12_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram41_run32.bind (run row21998Orientation.signs 7 0x8074706484914091847184907490))).map Grid.toRows)
private def box21998_12_gram41_run64 : Option (Grid 12) := box21998_12_gram41_run64Rows.map Grid.ofRows
private theorem box21998_12_gram41_run64_eq : (box21998_12_gram41_run32.bind (run row21998Orientation.signs 7 0x8074706484914091847184907490)) = box21998_12_gram41_run64 := by decide +kernel

private theorem box21998_12_gram41_run : box21998_12_gram40_left.bind (run row21998Orientation.signs 71 0x807470648491409184718490749094709460764074ba7185768260528690b49074907190946065926052b7324091b051946095109210b198b253659273826052b132769170914091978165819281b851852153215021869071906190978094609130951092103210b198738571852185b09391839083b25365827082b832b1323251853185215321502121808130) = box21998_12_gram41_run64 :=
  run_from_eq row21998Orientation.signs 32 39 0x807470648491409184718490749094709460764074ba7185768260528690b49074907190946065926052b7324091b051946095109210b198b253659273826052b132769170914091978165819281b851852153215021869071906190978094609130951092103210b198738571852185b09391839083b25365827082b832b1323251853185215321502121808130 box21998_12_gram41_run0_eq (run_from_eq row21998Orientation.signs 32 7 0x807470648491409184718490749094709460764074ba7185768260528690b49074907190946065926052b7324091b051946095109210b198b253659273826052b132769170914091978165819281 box21998_12_gram41_run32_eq (box21998_12_gram41_run64_eq))

def box21998_12_gram41 : Tree 12 := .close 71 0x807470648491409184718490749094709460764074ba7185768260528690b49074907190946065926052b7324091b051946095109210b198b253659273826052b132769170914091978165819281b851852153215021869071906190978094609130951092103210b198738571852185b09391839083b25365827082b832b1323251853185215321502121808130
private theorem box21998_12_gram41_checked : box21998_12_gram41.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram40_left = true :=
  Tree.checkToFrom_close_eq box21998_12_gram41_run (by decide +kernel)

private def box21998_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram40_right.bind (run row21998Orientation.signs 14 0x76909781913071859083b25371827082852153213280218081308520))).map Grid.toRows)
private def box21998_12_gram42_run0 : Option (Grid 12) := box21998_12_gram42_run0Rows.map Grid.ofRows
private theorem box21998_12_gram42_run0_eq : (box21998_12_gram40_right.bind (run row21998Orientation.signs 14 0x76909781913071859083b25371827082852153213280218081308520)) = box21998_12_gram42_run0 := by decide +kernel

private theorem box21998_12_gram42_run : box21998_12_gram40_right.bind (run row21998Orientation.signs 14 0x76909781913071859083b25371827082852153213280218081308520) = box21998_12_gram42_run0 :=
  box21998_12_gram42_run0_eq

private def box21998_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram42_run0 0 0 2 8 (105279294367967) false).map Grid.toRows)
private def box21998_12_gram42_left : Option (Grid 12) := box21998_12_gram42_leftRows.map Grid.ofRows
private theorem box21998_12_gram42_left_eq : splitChild? row21998Orientation.signs box21998_12_gram42_run0 0 0 2 8 (105279294367967) false = box21998_12_gram42_left := by decide +kernel

private def box21998_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram42_run0 0 0 2 8 (105279294367967) true).map Grid.toRows)
private def box21998_12_gram42_right : Option (Grid 12) := box21998_12_gram42_rightRows.map Grid.ofRows
private theorem box21998_12_gram42_right_eq : splitChild? row21998Orientation.signs box21998_12_gram42_run0 0 0 2 8 (105279294367967) true = box21998_12_gram42_right := by decide +kernel

private def box21998_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram42_left.bind (run row21998Orientation.signs 32 0x9187817471647682847284914291947197414231869074904390719061909460764074ba6072b73274914091b4909460b253215376826072409197815371b051869071909460b19892837682738270826082b8323280))).map Grid.toRows)
private def box21998_12_gram43_run0 : Option (Grid 12) := box21998_12_gram43_run0Rows.map Grid.ofRows
private theorem box21998_12_gram43_run0_eq : (box21998_12_gram42_left.bind (run row21998Orientation.signs 32 0x9187817471647682847284914291947197414231869074904390719061909460764074ba6072b73274914091b4909460b253215376826072409197815371b051869071909460b19892837682738270826082b8323280)) = box21998_12_gram43_run0 := by decide +kernel

private def box21998_12_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram43_run0.bind (run row21998Orientation.signs 11 0x91878174716476828472849142919471974142318690))).map Grid.toRows)
private def box21998_12_gram43_run32 : Option (Grid 12) := box21998_12_gram43_run32Rows.map Grid.ofRows
private theorem box21998_12_gram43_run32_eq : (box21998_12_gram43_run0.bind (run row21998Orientation.signs 11 0x91878174716476828472849142919471974142318690)) = box21998_12_gram43_run32 := by decide +kernel

private theorem box21998_12_gram43_run : box21998_12_gram42_left.bind (run row21998Orientation.signs 43 0x9187817471647682847284914291947197414231869074904390719061909460764074ba6072b73274914091b4909460b253215376826072409197815371b051869071909460b19892837682738270826082b8323280) = box21998_12_gram43_run32 :=
  run_from_eq row21998Orientation.signs 32 11 0x9187817471647682847284914291947197414231869074904390719061909460764074ba6072b73274914091b4909460b253215376826072409197815371b051869071909460b19892837682738270826082b8323280 box21998_12_gram43_run0_eq (box21998_12_gram43_run32_eq)

def box21998_12_gram43 : Tree 12 := .close 43 0x9187817471647682847284914291947197414231869074904390719061909460764074ba6072b73274914091b4909460b253215376826072409197815371b051869071909460b19892837682738270826082b8323280
private theorem box21998_12_gram43_checked : box21998_12_gram43.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram42_left = true :=
  Tree.checkToFrom_close_eq box21998_12_gram43_run (by decide +kernel)

private def box21998_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram42_right.bind (run row21998Orientation.signs 32 0x8471842074ba428771a4a1747164a182849140914281a841b490749084709460764074baa182b73284914091b49074907190619094603210a28773852185b253607275324091b051852153219460b198a89776827382b83240919781869071909460321071852185b2536072768270828521532121808520))).map Grid.toRows)
private def box21998_12_gram44_run0 : Option (Grid 12) := box21998_12_gram44_run0Rows.map Grid.ofRows
private theorem box21998_12_gram44_run0_eq : (box21998_12_gram42_right.bind (run row21998Orientation.signs 32 0x8471842074ba428771a4a1747164a182849140914281a841b490749084709460764074baa182b73284914091b49074907190619094603210a28773852185b253607275324091b051852153219460b198a89776827382b83240919781869071909460321071852185b2536072768270828521532121808520)) = box21998_12_gram44_run0 := by decide +kernel

private def box21998_12_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram44_run0.bind (run row21998Orientation.signs 28 0x8471842074ba428771a4a1747164a182849140914281a841b490749084709460764074baa182b73284914091b49074907190619094603210))).map Grid.toRows)
private def box21998_12_gram44_run32 : Option (Grid 12) := box21998_12_gram44_run32Rows.map Grid.ofRows
private theorem box21998_12_gram44_run32_eq : (box21998_12_gram44_run0.bind (run row21998Orientation.signs 28 0x8471842074ba428771a4a1747164a182849140914281a841b490749084709460764074baa182b73284914091b49074907190619094603210)) = box21998_12_gram44_run32 := by decide +kernel

private theorem box21998_12_gram44_run : box21998_12_gram42_right.bind (run row21998Orientation.signs 60 0x8471842074ba428771a4a1747164a182849140914281a841b490749084709460764074baa182b73284914091b49074907190619094603210a28773852185b253607275324091b051852153219460b198a89776827382b83240919781869071909460321071852185b2536072768270828521532121808520) = box21998_12_gram44_run32 :=
  run_from_eq row21998Orientation.signs 32 28 0x8471842074ba428771a4a1747164a182849140914281a841b490749084709460764074baa182b73284914091b49074907190619094603210a28773852185b253607275324091b051852153219460b198a89776827382b83240919781869071909460321071852185b2536072768270828521532121808520 box21998_12_gram44_run0_eq (box21998_12_gram44_run32_eq)

def box21998_12_gram44 : Tree 12 := .close 60 0x8471842074ba428771a4a1747164a182849140914281a841b490749084709460764074baa182b73284914091b49074907190619094603210a28773852185b253607275324091b051852153219460b198a89776827382b83240919781869071909460321071852185b2536072768270828521532121808520
private theorem box21998_12_gram44_checked : box21998_12_gram44.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram42_right = true :=
  Tree.checkToFrom_close_eq box21998_12_gram44_run (by decide +kernel)

def box21998_12_gram42 : Tree 12 := .split 14 0x76909781913071859083b25371827082852153213280218081308520 2 8 (105279294367967) box21998_12_gram43 box21998_12_gram44
private theorem box21998_12_gram42_checked : box21998_12_gram42.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram40_right = true :=
  Tree.checkToFrom_split_eq box21998_12_gram42_run box21998_12_gram42_left_eq box21998_12_gram42_right_eq box21998_12_gram43_checked box21998_12_gram44_checked

def box21998_12_gram40 : Tree 12 := .split 0 0x0 0 8 (175227187599351) box21998_12_gram41 box21998_12_gram42
private theorem box21998_12_gram40_checked : box21998_12_gram40.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram36_right = true :=
  Tree.checkToFrom_split_eq box21998_12_gram40_run box21998_12_gram40_left_eq box21998_12_gram40_right_eq box21998_12_gram41_checked box21998_12_gram42_checked

def box21998_12_gram36 : Tree 12 := .split 8 0x91309720b09392839083918081308410 2 8 (95018334641481) box21998_12_gram37 box21998_12_gram40
theorem box21998_12_gram36_checked : box21998_12_gram36.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram35_left = true :=
  Tree.checkToFrom_split_eq box21998_12_gram36_run box21998_12_gram36_left_eq box21998_12_gram36_right_eq box21998_12_gram37_checked box21998_12_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
