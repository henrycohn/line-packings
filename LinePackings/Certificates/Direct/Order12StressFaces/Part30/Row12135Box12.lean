module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12135Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12135Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12135 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12135_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12135Pattern row12135Cuts (208221114021707, 208959985835573)))).map Grid.toRows)
private def box12135_12_start : Option (Grid 12) := box12135_12_startRows.map Grid.ofRows
private theorem box12135_12_start_eq : (some (angleStart row12135Pattern row12135Cuts (208221114021707, 208959985835573))) = box12135_12_start := by decide +kernel

private def box12135_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_12_start.bind (run row12135Orientation.signs 32 0x65b87598649796b592b5b865b76595b865b87598b5869586b28696b586b5b865b26595b865b86387b786b58686b582b5b385b8652130321065b8b5869586b28696b586b5b865917465824371))).map Grid.toRows)
private def box12135_12_gram0_run0 : Option (Grid 12) := box12135_12_gram0_run0Rows.map Grid.ofRows
private theorem box12135_12_gram0_run0_eq : (box12135_12_start.bind (run row12135Orientation.signs 32 0x65b87598649796b592b5b865b76595b865b87598b5869586b28696b586b5b865b26595b865b86387b786b58686b582b5b385b8652130321065b8b5869586b28696b586b5b865917465824371)) = box12135_12_gram0_run0 := by decide +kernel

private def box12135_12_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_12_gram0_run0.bind (run row12135Orientation.signs 6 0x65b87598649796b592b5b865))).map Grid.toRows)
private def box12135_12_gram0_run32 : Option (Grid 12) := box12135_12_gram0_run32Rows.map Grid.ofRows
private theorem box12135_12_gram0_run32_eq : (box12135_12_gram0_run0.bind (run row12135Orientation.signs 6 0x65b87598649796b592b5b865)) = box12135_12_gram0_run32 := by decide +kernel

private theorem box12135_12_gram0_run : box12135_12_start.bind (run row12135Orientation.signs 38 0x65b87598649796b592b5b865b76595b865b87598b5869586b28696b586b5b865b26595b865b86387b786b58686b582b5b385b8652130321065b8b5869586b28696b586b5b865917465824371) = box12135_12_gram0_run32 :=
  run_from_eq row12135Orientation.signs 32 6 0x65b87598649796b592b5b865b76595b865b87598b5869586b28696b586b5b865b26595b865b86387b786b58686b582b5b385b8652130321065b8b5869586b28696b586b5b865917465824371 box12135_12_gram0_run0_eq (box12135_12_gram0_run32_eq)

private def box12135_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_12_gram0_run32 0 0 7 11 (130736812429972) false).map Grid.toRows)
private def box12135_12_gram0_left : Option (Grid 12) := box12135_12_gram0_leftRows.map Grid.ofRows
private theorem box12135_12_gram0_left_eq : splitChild? row12135Orientation.signs box12135_12_gram0_run32 0 0 7 11 (130736812429972) false = box12135_12_gram0_left := by decide +kernel

private def box12135_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_12_gram0_run32 0 0 7 11 (130736812429972) true).map Grid.toRows)
private def box12135_12_gram0_right : Option (Grid 12) := box12135_12_gram0_rightRows.map Grid.ofRows
private theorem box12135_12_gram0_right_eq : splitChild? row12135Orientation.signs box12135_12_gram0_run32 0 0 7 11 (130736812429972) true = box12135_12_gram0_right := by decide +kernel

private def box12135_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_12_gram0_left.bind (run row12135Orientation.signs 32 0x5483847354737543431040b85486b086846560844031b4806480431040b8b08643a5b47584656084b062b2714031648021304310321064ba72ba21b75486408643a5b4758465b1946084b2714031648021304310321064ba72ba548643a5b47584656084b2714031648021304310321021b754868465b19460844031648021304310321064ba43a5b49584656084b1a3403164baa6b754b743a5b495b375b765846575ba72ba54b7548775b672b6))).map Grid.toRows)
private def box12135_12_gram1_run0 : Option (Grid 12) := box12135_12_gram1_run0Rows.map Grid.ofRows
private theorem box12135_12_gram1_run0_eq : (box12135_12_gram0_left.bind (run row12135Orientation.signs 32 0x5483847354737543431040b85486b086846560844031b4806480431040b8b08643a5b47584656084b062b2714031648021304310321064ba72ba21b75486408643a5b4758465b1946084b2714031648021304310321064ba72ba548643a5b47584656084b2714031648021304310321021b754868465b19460844031648021304310321064ba43a5b49584656084b1a3403164baa6b754b743a5b495b375b765846575ba72ba54b7548775b672b6)) = box12135_12_gram1_run0 := by decide +kernel

private def box12135_12_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_12_gram1_run0.bind (run row12135Orientation.signs 32 0x5483847354737543431040b85486b086846560844031b4806480431040b8b08643a5b47584656084b062b2714031648021304310321064ba72ba21b75486408643a5b4758465b1946084b2714031648021304310321064ba72ba548643a5b47584656084b2714031648021304310))).map Grid.toRows)
private def box12135_12_gram1_run32 : Option (Grid 12) := box12135_12_gram1_run32Rows.map Grid.ofRows
private theorem box12135_12_gram1_run32_eq : (box12135_12_gram1_run0.bind (run row12135Orientation.signs 32 0x5483847354737543431040b85486b086846560844031b4806480431040b8b08643a5b47584656084b062b2714031648021304310321064ba72ba21b75486408643a5b4758465b1946084b2714031648021304310321064ba72ba548643a5b47584656084b2714031648021304310)) = box12135_12_gram1_run32 := by decide +kernel

private def box12135_12_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_12_gram1_run32.bind (run row12135Orientation.signs 23 0x5483847354737543431040b85486b086846560844031b4806480431040b8b08643a5b47584656084b062b2714031))).map Grid.toRows)
private def box12135_12_gram1_run64 : Option (Grid 12) := box12135_12_gram1_run64Rows.map Grid.ofRows
private theorem box12135_12_gram1_run64_eq : (box12135_12_gram1_run32.bind (run row12135Orientation.signs 23 0x5483847354737543431040b85486b086846560844031b4806480431040b8b08643a5b47584656084b062b2714031)) = box12135_12_gram1_run64 := by decide +kernel

private theorem box12135_12_gram1_run : box12135_12_gram0_left.bind (run row12135Orientation.signs 87 0x5483847354737543431040b85486b086846560844031b4806480431040b8b08643a5b47584656084b062b2714031648021304310321064ba72ba21b75486408643a5b4758465b1946084b2714031648021304310321064ba72ba548643a5b47584656084b2714031648021304310321021b754868465b19460844031648021304310321064ba43a5b49584656084b1a3403164baa6b754b743a5b495b375b765846575ba72ba54b7548775b672b6) = box12135_12_gram1_run64 :=
  run_from_eq row12135Orientation.signs 32 55 0x5483847354737543431040b85486b086846560844031b4806480431040b8b08643a5b47584656084b062b2714031648021304310321064ba72ba21b75486408643a5b4758465b1946084b2714031648021304310321064ba72ba548643a5b47584656084b2714031648021304310321021b754868465b19460844031648021304310321064ba43a5b49584656084b1a3403164baa6b754b743a5b495b375b765846575ba72ba54b7548775b672b6 box12135_12_gram1_run0_eq (run_from_eq row12135Orientation.signs 32 23 0x5483847354737543431040b85486b086846560844031b4806480431040b8b08643a5b47584656084b062b2714031648021304310321064ba72ba21b75486408643a5b4758465b1946084b2714031648021304310321064ba72ba548643a5b47584656084b2714031648021304310 box12135_12_gram1_run32_eq (box12135_12_gram1_run64_eq))

def box12135_12_gram1 : Tree 12 := .close 87 0x5483847354737543431040b85486b086846560844031b4806480431040b8b08643a5b47584656084b062b2714031648021304310321064ba72ba21b75486408643a5b4758465b1946084b2714031648021304310321064ba72ba548643a5b47584656084b2714031648021304310321021b754868465b19460844031648021304310321064ba43a5b49584656084b1a3403164baa6b754b743a5b495b375b765846575ba72ba54b7548775b672b6
private theorem box12135_12_gram1_checked : box12135_12_gram1.checkToFrom row12135Orientation.signs (fun _ => false) box12135_12_gram0_left = true :=
  Tree.checkToFrom_close_eq box12135_12_gram1_run (by decide +kernel)

private def box12135_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_12_gram0_right.bind (run row12135Orientation.signs 1 0xb497))).map Grid.toRows)
private def box12135_12_gram2_run0 : Option (Grid 12) := box12135_12_gram2_run0Rows.map Grid.ofRows
private theorem box12135_12_gram2_run0_eq : (box12135_12_gram0_right.bind (run row12135Orientation.signs 1 0xb497)) = box12135_12_gram2_run0 := by decide +kernel

private theorem box12135_12_gram2_run : box12135_12_gram0_right.bind (run row12135Orientation.signs 1 0xb497) = box12135_12_gram2_run0 :=
  box12135_12_gram2_run0_eq

private def box12135_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_12_gram2_run0 0 0 7 11 (165739559725121) false).map Grid.toRows)
private def box12135_12_gram2_left : Option (Grid 12) := box12135_12_gram2_leftRows.map Grid.ofRows
private theorem box12135_12_gram2_left_eq : splitChild? row12135Orientation.signs box12135_12_gram2_run0 0 0 7 11 (165739559725121) false = box12135_12_gram2_left := by decide +kernel

private def box12135_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_12_gram2_run0 0 0 7 11 (165739559725121) true).map Grid.toRows)
private def box12135_12_gram2_right : Option (Grid 12) := box12135_12_gram2_rightRows.map Grid.ofRows
private theorem box12135_12_gram2_right_eq : splitChild? row12135Orientation.signs box12135_12_gram2_run0 0 0 7 11 (165739559725121) true = box12135_12_gram2_right := by decide +kernel

private def box12135_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_12_gram2_left.bind (run row12135Orientation.signs 25 0x427172412130321042b721b742a7429772b6b1949174b27192712130321074ba21b7b476b194b174917474ba64baa6b772b6))).map Grid.toRows)
private def box12135_12_gram3_run0 : Option (Grid 12) := box12135_12_gram3_run0Rows.map Grid.ofRows
private theorem box12135_12_gram3_run0_eq : (box12135_12_gram2_left.bind (run row12135Orientation.signs 25 0x427172412130321042b721b742a7429772b6b1949174b27192712130321074ba21b7b476b194b174917474ba64baa6b772b6)) = box12135_12_gram3_run0 := by decide +kernel

private theorem box12135_12_gram3_run : box12135_12_gram2_left.bind (run row12135Orientation.signs 25 0x427172412130321042b721b742a7429772b6b1949174b27192712130321074ba21b7b476b194b174917474ba64baa6b772b6) = box12135_12_gram3_run0 :=
  box12135_12_gram3_run0_eq

def box12135_12_gram3 : Tree 12 := .close 25 0x427172412130321042b721b742a7429772b6b1949174b27192712130321074ba21b7b476b194b174917474ba64baa6b772b6
private theorem box12135_12_gram3_checked : box12135_12_gram3.checkToFrom row12135Orientation.signs (fun _ => false) box12135_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box12135_12_gram3_run (by decide +kernel)

private def box12135_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_12_gram2_right.bind (run row12135Orientation.signs 32 0x4031431043ba40b8a387b086b876a865b08460848064b0624031431064ba43ba86a7b097a6876587b376637560849041403143ba84b964b997b896b875b8a8b7a6b7b497b387b876))).map Grid.toRows)
private def box12135_12_gram4_run0 : Option (Grid 12) := box12135_12_gram4_run0Rows.map Grid.ofRows
private theorem box12135_12_gram4_run0_eq : (box12135_12_gram2_right.bind (run row12135Orientation.signs 32 0x4031431043ba40b8a387b086b876a865b08460848064b0624031431064ba43ba86a7b097a6876587b376637560849041403143ba84b964b997b896b875b8a8b7a6b7b497b387b876)) = box12135_12_gram4_run0 := by decide +kernel

private def box12135_12_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_12_gram4_run0.bind (run row12135Orientation.signs 4 0x4031431043ba40b8))).map Grid.toRows)
private def box12135_12_gram4_run32 : Option (Grid 12) := box12135_12_gram4_run32Rows.map Grid.ofRows
private theorem box12135_12_gram4_run32_eq : (box12135_12_gram4_run0.bind (run row12135Orientation.signs 4 0x4031431043ba40b8)) = box12135_12_gram4_run32 := by decide +kernel

private theorem box12135_12_gram4_run : box12135_12_gram2_right.bind (run row12135Orientation.signs 36 0x4031431043ba40b8a387b086b876a865b08460848064b0624031431064ba43ba86a7b097a6876587b376637560849041403143ba84b964b997b896b875b8a8b7a6b7b497b387b876) = box12135_12_gram4_run32 :=
  run_from_eq row12135Orientation.signs 32 4 0x4031431043ba40b8a387b086b876a865b08460848064b0624031431064ba43ba86a7b097a6876587b376637560849041403143ba84b964b997b896b875b8a8b7a6b7b497b387b876 box12135_12_gram4_run0_eq (box12135_12_gram4_run32_eq)

def box12135_12_gram4 : Tree 12 := .close 36 0x4031431043ba40b8a387b086b876a865b08460848064b0624031431064ba43ba86a7b097a6876587b376637560849041403143ba84b964b997b896b875b8a8b7a6b7b497b387b876
private theorem box12135_12_gram4_checked : box12135_12_gram4.checkToFrom row12135Orientation.signs (fun _ => false) box12135_12_gram2_right = true :=
  Tree.checkToFrom_close_eq box12135_12_gram4_run (by decide +kernel)

def box12135_12_gram2 : Tree 12 := .split 1 0xb497 7 11 (165739559725121) box12135_12_gram3 box12135_12_gram4
private theorem box12135_12_gram2_checked : box12135_12_gram2.checkToFrom row12135Orientation.signs (fun _ => false) box12135_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box12135_12_gram2_run box12135_12_gram2_left_eq box12135_12_gram2_right_eq box12135_12_gram3_checked box12135_12_gram4_checked

def box12135_12_gram0 : Tree 12 := .split 38 0x65b87598649796b592b5b865b76595b865b87598b5869586b28696b586b5b865b26595b865b86387b786b58686b582b5b385b8652130321065b8b5869586b28696b586b5b865917465824371 7 11 (130736812429972) box12135_12_gram1 box12135_12_gram2
private theorem box12135_12_gram0_checked : box12135_12_gram0.checkToFrom row12135Orientation.signs (fun _ => false) box12135_12_start = true :=
  Tree.checkToFrom_split_eq box12135_12_gram0_run box12135_12_gram0_left_eq box12135_12_gram0_right_eq box12135_12_gram1_checked box12135_12_gram2_checked

def box12135_12 : CoherenceTree 12 := .box box12135_12_gram0

theorem box12135_12_checked : box12135_12.withAngles row12135Pattern row12135Orientation.signs row12135Cuts
    (fun _ _ => false) (208221114021707, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12135Pattern) (s := row12135Orientation.signs) (cuts := row12135Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208959985835573)) (t := box12135_12_gram0)
    box12135_12_start_eq box12135_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
