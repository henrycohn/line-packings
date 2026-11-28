module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30376 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30376_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30376Pattern row30376Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box30376_12_start : Option (Grid 12) := box30376_12_startRows.map Grid.ofRows
private theorem box30376_12_start_eq : (some (angleStart row30376Pattern row30376Cuts (208959985835573, 209329421742506))) = box30376_12_start := by decide +kernel

private def box30376_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_12_start.bind (run row30376Orientation.signs 8 0x3286a2767263706363a763977286a083))).map Grid.toRows)
private def box30376_12_gram0_run0 : Option (Grid 12) := box30376_12_gram0_run0Rows.map Grid.ofRows
private theorem box30376_12_gram0_run0_eq : (box30376_12_start.bind (run row30376Orientation.signs 8 0x3286a2767263706363a763977286a083)) = box30376_12_gram0_run0 := by decide +kernel

private theorem box30376_12_gram0_run : box30376_12_start.bind (run row30376Orientation.signs 8 0x3286a2767263706363a763977286a083) = box30376_12_gram0_run0 :=
  box30376_12_gram0_run0_eq

private def box30376_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_12_gram0_run0 0 0 5 6 (88192927845661) false).map Grid.toRows)
private def box30376_12_gram0_left : Option (Grid 12) := box30376_12_gram0_leftRows.map Grid.ofRows
private theorem box30376_12_gram0_left_eq : splitChild? row30376Orientation.signs box30376_12_gram0_run0 0 0 5 6 (88192927845661) false = box30376_12_gram0_left := by decide +kernel

private def box30376_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_12_gram0_run0 0 0 5 6 (88192927845661) true).map Grid.toRows)
private def box30376_12_gram0_right : Option (Grid 12) := box30376_12_gram0_rightRows.map Grid.ofRows
private theorem box30376_12_gram0_right_eq : splitChild? row30376Orientation.signs box30376_12_gram0_run0 0 0 5 6 (88192927845661) true = box30376_12_gram0_right := by decide +kernel

private def box30376_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_12_gram0_left.bind (run row30376Orientation.signs 5 0xb375538670a3a0636082))).map Grid.toRows)
private def box30376_12_gram1_run0 : Option (Grid 12) := box30376_12_gram1_run0Rows.map Grid.ofRows
private theorem box30376_12_gram1_run0_eq : (box30376_12_gram0_left.bind (run row30376Orientation.signs 5 0xb375538670a3a0636082)) = box30376_12_gram1_run0 := by decide +kernel

private theorem box30376_12_gram1_run : box30376_12_gram0_left.bind (run row30376Orientation.signs 5 0xb375538670a3a0636082) = box30376_12_gram1_run0 :=
  box30376_12_gram1_run0_eq

private def box30376_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_12_gram1_run0 0 0 5 6 (58485645052185) false).map Grid.toRows)
private def box30376_12_gram1_left : Option (Grid 12) := box30376_12_gram1_leftRows.map Grid.ofRows
private theorem box30376_12_gram1_left_eq : splitChild? row30376Orientation.signs box30376_12_gram1_run0 0 0 5 6 (58485645052185) false = box30376_12_gram1_left := by decide +kernel

private def box30376_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_12_gram1_run0 0 0 5 6 (58485645052185) true).map Grid.toRows)
private def box30376_12_gram1_right : Option (Grid 12) := box30376_12_gram1_rightRows.map Grid.ofRows
private theorem box30376_12_gram1_right_eq : splitChild? row30376Orientation.signs box30376_12_gram1_run0 0 0 5 6 (58485645052185) true = box30376_12_gram1_right := by decide +kernel

private def box30376_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_12_gram1_left.bind (run row30376Orientation.signs 1 0xb652))).map Grid.toRows)
private def box30376_12_gram2_run0 : Option (Grid 12) := box30376_12_gram2_run0Rows.map Grid.ofRows
private theorem box30376_12_gram2_run0_eq : (box30376_12_gram1_left.bind (run row30376Orientation.signs 1 0xb652)) = box30376_12_gram2_run0 := by decide +kernel

private theorem box30376_12_gram2_run : box30376_12_gram1_left.bind (run row30376Orientation.signs 1 0xb652) = box30376_12_gram2_run0 :=
  box30376_12_gram2_run0_eq

def box30376_12_gram2 : Tree 12 := .close 1 0xb652
private theorem box30376_12_gram2_checked : box30376_12_gram2.checkToFrom row30376Orientation.signs (fun _ => false) box30376_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box30376_12_gram2_run (by decide +kernel)

private def box30376_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_12_gram1_right.bind (run row30376Orientation.signs 32 0x608271b0712095b770a3a06380639753b0a26082215050a895b7a06380639753608295b7a2768063ba5397536082b76295b742a7728682b5b375b8655073b853b36275a8a5865386b265a563))).map Grid.toRows)
private def box30376_12_gram3_run0 : Option (Grid 12) := box30376_12_gram3_run0Rows.map Grid.ofRows
private theorem box30376_12_gram3_run0_eq : (box30376_12_gram1_right.bind (run row30376Orientation.signs 32 0x608271b0712095b770a3a06380639753b0a26082215050a895b7a06380639753608295b7a2768063ba5397536082b76295b742a7728682b5b375b8655073b853b36275a8a5865386b265a563)) = box30376_12_gram3_run0 := by decide +kernel

private def box30376_12_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_12_gram3_run0.bind (run row30376Orientation.signs 6 0x608271b0712095b770a3a063))).map Grid.toRows)
private def box30376_12_gram3_run32 : Option (Grid 12) := box30376_12_gram3_run32Rows.map Grid.ofRows
private theorem box30376_12_gram3_run32_eq : (box30376_12_gram3_run0.bind (run row30376Orientation.signs 6 0x608271b0712095b770a3a063)) = box30376_12_gram3_run32 := by decide +kernel

private theorem box30376_12_gram3_run : box30376_12_gram1_right.bind (run row30376Orientation.signs 38 0x608271b0712095b770a3a06380639753b0a26082215050a895b7a06380639753608295b7a2768063ba5397536082b76295b742a7728682b5b375b8655073b853b36275a8a5865386b265a563) = box30376_12_gram3_run32 :=
  run_from_eq row30376Orientation.signs 32 6 0x608271b0712095b770a3a06380639753b0a26082215050a895b7a06380639753608295b7a2768063ba5397536082b76295b742a7728682b5b375b8655073b853b36275a8a5865386b265a563 box30376_12_gram3_run0_eq (box30376_12_gram3_run32_eq)

private def box30376_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_12_gram3_run32 0 0 5 6 (73339286448923) false).map Grid.toRows)
private def box30376_12_gram3_left : Option (Grid 12) := box30376_12_gram3_leftRows.map Grid.ofRows
private theorem box30376_12_gram3_left_eq : splitChild? row30376Orientation.signs box30376_12_gram3_run32 0 0 5 6 (73339286448923) false = box30376_12_gram3_left := by decide +kernel

private def box30376_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_12_gram3_run32 0 0 5 6 (73339286448923) true).map Grid.toRows)
private def box30376_12_gram3_right : Option (Grid 12) := box30376_12_gram3_rightRows.map Grid.ofRows
private theorem box30376_12_gram3_right_eq : splitChild? row30376Orientation.signs box30376_12_gram3_run32 0 0 5 6 (73339286448923) true = box30376_12_gram3_right := by decide +kernel

private def box30376_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_12_gram3_left.bind (run row30376Orientation.signs 19 0x504140ba54b7b4977586a0635063975365b2b0a26082ba62b7625386a286728682b5b865b265))).map Grid.toRows)
private def box30376_12_gram4_run0 : Option (Grid 12) := box30376_12_gram4_run0Rows.map Grid.ofRows
private theorem box30376_12_gram4_run0_eq : (box30376_12_gram3_left.bind (run row30376Orientation.signs 19 0x504140ba54b7b4977586a0635063975365b2b0a26082ba62b7625386a286728682b5b865b265)) = box30376_12_gram4_run0 := by decide +kernel

private theorem box30376_12_gram4_run : box30376_12_gram3_left.bind (run row30376Orientation.signs 19 0x504140ba54b7b4977586a0635063975365b2b0a26082ba62b7625386a286728682b5b865b265) = box30376_12_gram4_run0 :=
  box30376_12_gram4_run0_eq

def box30376_12_gram4 : Tree 12 := .close 19 0x504140ba54b7b4977586a0635063975365b2b0a26082ba62b7625386a286728682b5b865b265
private theorem box30376_12_gram4_checked : box30376_12_gram4.checkToFrom row30376Orientation.signs (fun _ => false) box30376_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box30376_12_gram4_run (by decide +kernel)

private def box30376_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_12_gram3_right.bind (run row30376Orientation.signs 32 0x109790b67195917571b491a4b0a490a4ba94957470a360a3a063a95397539653904343a2b0a26082b47154714251a0514051a1207120541074ba42ba40ba43b995b7b4975497a27671a5b765a19470a35073a06380637063a9539753b0a26082b3624051215075a895b754b791b7b497ba86a586758653867286328682b5b865b765b265a06380639753536250626052))).map Grid.toRows)
private def box30376_12_gram5_run0 : Option (Grid 12) := box30376_12_gram5_run0Rows.map Grid.ofRows
private theorem box30376_12_gram5_run0_eq : (box30376_12_gram3_right.bind (run row30376Orientation.signs 32 0x109790b67195917571b491a4b0a490a4ba94957470a360a3a063a95397539653904343a2b0a26082b47154714251a0514051a1207120541074ba42ba40ba43b995b7b4975497a27671a5b765a19470a35073a06380637063a9539753b0a26082b3624051215075a895b754b791b7b497ba86a586758653867286328682b5b865b765b265a06380639753536250626052)) = box30376_12_gram5_run0 := by decide +kernel

private def box30376_12_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_12_gram5_run0.bind (run row30376Orientation.signs 32 0x109790b67195917571b491a4b0a490a4ba94957470a360a3a063a95397539653904343a2b0a26082b47154714251a0514051a1207120541074ba42ba40ba43b995b7b4975497a27671a5b765a19470a3))).map Grid.toRows)
private def box30376_12_gram5_run32 : Option (Grid 12) := box30376_12_gram5_run32Rows.map Grid.ofRows
private theorem box30376_12_gram5_run32_eq : (box30376_12_gram5_run0.bind (run row30376Orientation.signs 32 0x109790b67195917571b491a4b0a490a4ba94957470a360a3a063a95397539653904343a2b0a26082b47154714251a0514051a1207120541074ba42ba40ba43b995b7b4975497a27671a5b765a19470a3)) = box30376_12_gram5_run32 := by decide +kernel

private def box30376_12_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_12_gram5_run32.bind (run row30376Orientation.signs 8 0x109790b67195917571b491a4b0a490a4))).map Grid.toRows)
private def box30376_12_gram5_run64 : Option (Grid 12) := box30376_12_gram5_run64Rows.map Grid.ofRows
private theorem box30376_12_gram5_run64_eq : (box30376_12_gram5_run32.bind (run row30376Orientation.signs 8 0x109790b67195917571b491a4b0a490a4)) = box30376_12_gram5_run64 := by decide +kernel

private theorem box30376_12_gram5_run : box30376_12_gram3_right.bind (run row30376Orientation.signs 72 0x109790b67195917571b491a4b0a490a4ba94957470a360a3a063a95397539653904343a2b0a26082b47154714251a0514051a1207120541074ba42ba40ba43b995b7b4975497a27671a5b765a19470a35073a06380637063a9539753b0a26082b3624051215075a895b754b791b7b497ba86a586758653867286328682b5b865b765b265a06380639753536250626052) = box30376_12_gram5_run64 :=
  run_from_eq row30376Orientation.signs 32 40 0x109790b67195917571b491a4b0a490a4ba94957470a360a3a063a95397539653904343a2b0a26082b47154714251a0514051a1207120541074ba42ba40ba43b995b7b4975497a27671a5b765a19470a35073a06380637063a9539753b0a26082b3624051215075a895b754b791b7b497ba86a586758653867286328682b5b865b765b265a06380639753536250626052 box30376_12_gram5_run0_eq (run_from_eq row30376Orientation.signs 32 8 0x109790b67195917571b491a4b0a490a4ba94957470a360a3a063a95397539653904343a2b0a26082b47154714251a0514051a1207120541074ba42ba40ba43b995b7b4975497a27671a5b765a19470a3 box30376_12_gram5_run32_eq (box30376_12_gram5_run64_eq))

def box30376_12_gram5 : Tree 12 := .close 72 0x109790b67195917571b491a4b0a490a4ba94957470a360a3a063a95397539653904343a2b0a26082b47154714251a0514051a1207120541074ba42ba40ba43b995b7b4975497a27671a5b765a19470a35073a06380637063a9539753b0a26082b3624051215075a895b754b791b7b497ba86a586758653867286328682b5b865b765b265a06380639753536250626052
private theorem box30376_12_gram5_checked : box30376_12_gram5.checkToFrom row30376Orientation.signs (fun _ => false) box30376_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box30376_12_gram5_run (by decide +kernel)

def box30376_12_gram3 : Tree 12 := .split 38 0x608271b0712095b770a3a06380639753b0a26082215050a895b7a06380639753608295b7a2768063ba5397536082b76295b742a7728682b5b375b8655073b853b36275a8a5865386b265a563 5 6 (73339286448923) box30376_12_gram4 box30376_12_gram5
private theorem box30376_12_gram3_checked : box30376_12_gram3.checkToFrom row30376Orientation.signs (fun _ => false) box30376_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box30376_12_gram3_run box30376_12_gram3_left_eq box30376_12_gram3_right_eq box30376_12_gram4_checked box30376_12_gram5_checked

def box30376_12_gram1 : Tree 12 := .split 5 0xb375538670a3a0636082 5 6 (58485645052185) box30376_12_gram2 box30376_12_gram3
private theorem box30376_12_gram1_checked : box30376_12_gram1.checkToFrom row30376Orientation.signs (fun _ => false) box30376_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box30376_12_gram1_run box30376_12_gram1_left_eq box30376_12_gram1_right_eq box30376_12_gram2_checked box30376_12_gram3_checked

private def box30376_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_12_gram0_right.bind (run row30376Orientation.signs 3 0x658321535362))).map Grid.toRows)
private def box30376_12_gram6_run0 : Option (Grid 12) := box30376_12_gram6_run0Rows.map Grid.ofRows
private theorem box30376_12_gram6_run0_eq : (box30376_12_gram0_right.bind (run row30376Orientation.signs 3 0x658321535362)) = box30376_12_gram6_run0 := by decide +kernel

private theorem box30376_12_gram6_run : box30376_12_gram0_right.bind (run row30376Orientation.signs 3 0x658321535362) = box30376_12_gram6_run0 :=
  box30376_12_gram6_run0_eq

private def box30376_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_12_gram6_run0 0 0 5 6 (113968323724940) false).map Grid.toRows)
private def box30376_12_gram6_left : Option (Grid 12) := box30376_12_gram6_leftRows.map Grid.ofRows
private theorem box30376_12_gram6_left_eq : splitChild? row30376Orientation.signs box30376_12_gram6_run0 0 0 5 6 (113968323724940) false = box30376_12_gram6_left := by decide +kernel

private def box30376_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_12_gram6_run0 0 0 5 6 (113968323724940) true).map Grid.toRows)
private def box30376_12_gram6_right : Option (Grid 12) := box30376_12_gram6_rightRows.map Grid.ofRows
private theorem box30376_12_gram6_right_eq : splitChild? row30376Orientation.signs box30376_12_gram6_run0 0 0 5 6 (113968323724940) true = box30376_12_gram6_right := by decide +kernel

private def box30376_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_12_gram6_left.bind (run row30376Orientation.signs 18 0xb47171202150506270a3a06360828063608295b77586a276758380636082538672868265))).map Grid.toRows)
private def box30376_12_gram7_run0 : Option (Grid 12) := box30376_12_gram7_run0Rows.map Grid.ofRows
private theorem box30376_12_gram7_run0_eq : (box30376_12_gram6_left.bind (run row30376Orientation.signs 18 0xb47171202150506270a3a06360828063608295b77586a276758380636082538672868265)) = box30376_12_gram7_run0 := by decide +kernel

private theorem box30376_12_gram7_run : box30376_12_gram6_left.bind (run row30376Orientation.signs 18 0xb47171202150506270a3a06360828063608295b77586a276758380636082538672868265) = box30376_12_gram7_run0 :=
  box30376_12_gram7_run0_eq

private def box30376_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_12_gram7_run0 0 0 5 6 (101080625785300) false).map Grid.toRows)
private def box30376_12_gram7_left : Option (Grid 12) := box30376_12_gram7_leftRows.map Grid.ofRows
private theorem box30376_12_gram7_left_eq : splitChild? row30376Orientation.signs box30376_12_gram7_run0 0 0 5 6 (101080625785300) false = box30376_12_gram7_left := by decide +kernel

private def box30376_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_12_gram7_run0 0 0 5 6 (101080625785300) true).map Grid.toRows)
private def box30376_12_gram7_right : Option (Grid 12) := box30376_12_gram7_rightRows.map Grid.ofRows
private theorem box30376_12_gram7_right_eq : splitChild? row30376Orientation.signs box30376_12_gram7_run0 0 0 5 6 (101080625785300) true = box30376_12_gram7_right := by decide +kernel

private def box30376_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_12_gram7_left.bind (run row30376Orientation.signs 21 0x31b991b791a4a9539753b362a152215095b7a58675865386a28632865086b765b26582653165a5636152))).map Grid.toRows)
private def box30376_12_gram8_run0 : Option (Grid 12) := box30376_12_gram8_run0Rows.map Grid.ofRows
private theorem box30376_12_gram8_run0_eq : (box30376_12_gram7_left.bind (run row30376Orientation.signs 21 0x31b991b791a4a9539753b362a152215095b7a58675865386a28632865086b765b26582653165a5636152)) = box30376_12_gram8_run0 := by decide +kernel

private theorem box30376_12_gram8_run : box30376_12_gram7_left.bind (run row30376Orientation.signs 21 0x31b991b791a4a9539753b362a152215095b7a58675865386a28632865086b765b26582653165a5636152) = box30376_12_gram8_run0 :=
  box30376_12_gram8_run0_eq

def box30376_12_gram8 : Tree 12 := .close 21 0x31b991b791a4a9539753b362a152215095b7a58675865386a28632865086b765b26582653165a5636152
private theorem box30376_12_gram8_checked : box30376_12_gram8.checkToFrom row30376Orientation.signs (fun _ => false) box30376_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box30376_12_gram8_run (by decide +kernel)

private def box30376_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_12_gram7_right.bind (run row30376Orientation.signs 32 0x319696b5917595a491a4a19454a3a163a95396536153a942a93254714231215043b995b792b742b791b742a7b497a5867586538692b5b765b365b26571653165a563536250626152))).map Grid.toRows)
private def box30376_12_gram9_run0 : Option (Grid 12) := box30376_12_gram9_run0Rows.map Grid.ofRows
private theorem box30376_12_gram9_run0_eq : (box30376_12_gram7_right.bind (run row30376Orientation.signs 32 0x319696b5917595a491a4a19454a3a163a95396536153a942a93254714231215043b995b792b742b791b742a7b497a5867586538692b5b765b365b26571653165a563536250626152)) = box30376_12_gram9_run0 := by decide +kernel

private def box30376_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_12_gram9_run0.bind (run row30376Orientation.signs 4 0x319696b5917595a4))).map Grid.toRows)
private def box30376_12_gram9_run32 : Option (Grid 12) := box30376_12_gram9_run32Rows.map Grid.ofRows
private theorem box30376_12_gram9_run32_eq : (box30376_12_gram9_run0.bind (run row30376Orientation.signs 4 0x319696b5917595a4)) = box30376_12_gram9_run32 := by decide +kernel

private theorem box30376_12_gram9_run : box30376_12_gram7_right.bind (run row30376Orientation.signs 36 0x319696b5917595a491a4a19454a3a163a95396536153a942a93254714231215043b995b792b742b791b742a7b497a5867586538692b5b765b365b26571653165a563536250626152) = box30376_12_gram9_run32 :=
  run_from_eq row30376Orientation.signs 32 4 0x319696b5917595a491a4a19454a3a163a95396536153a942a93254714231215043b995b792b742b791b742a7b497a5867586538692b5b765b365b26571653165a563536250626152 box30376_12_gram9_run0_eq (box30376_12_gram9_run32_eq)

def box30376_12_gram9 : Tree 12 := .close 36 0x319696b5917595a491a4a19454a3a163a95396536153a942a93254714231215043b995b792b742b791b742a7b497a5867586538692b5b765b365b26571653165a563536250626152
private theorem box30376_12_gram9_checked : box30376_12_gram9.checkToFrom row30376Orientation.signs (fun _ => false) box30376_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box30376_12_gram9_run (by decide +kernel)

def box30376_12_gram7 : Tree 12 := .split 18 0xb47171202150506270a3a06360828063608295b77586a276758380636082538672868265 5 6 (101080625785300) box30376_12_gram8 box30376_12_gram9
private theorem box30376_12_gram7_checked : box30376_12_gram7.checkToFrom row30376Orientation.signs (fun _ => false) box30376_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box30376_12_gram7_run box30376_12_gram7_left_eq box30376_12_gram7_right_eq box30376_12_gram8_checked box30376_12_gram9_checked

private def box30376_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_12_gram6_right.bind (run row30376Orientation.signs 22 0x31b991b7b365b16591a46583a1637163a95361536152536195b7a58653866185318581657165215353626152))).map Grid.toRows)
private def box30376_12_gram10_run0 : Option (Grid 12) := box30376_12_gram10_run0Rows.map Grid.ofRows
private theorem box30376_12_gram10_run0_eq : (box30376_12_gram6_right.bind (run row30376Orientation.signs 22 0x31b991b7b365b16591a46583a1637163a95361536152536195b7a58653866185318581657165215353626152)) = box30376_12_gram10_run0 := by decide +kernel

private theorem box30376_12_gram10_run : box30376_12_gram6_right.bind (run row30376Orientation.signs 22 0x31b991b7b365b16591a46583a1637163a95361536152536195b7a58653866185318581657165215353626152) = box30376_12_gram10_run0 :=
  box30376_12_gram10_run0_eq

def box30376_12_gram10 : Tree 12 := .close 22 0x31b991b7b365b16591a46583a1637163a95361536152536195b7a58653866185318581657165215353626152
private theorem box30376_12_gram10_checked : box30376_12_gram10.checkToFrom row30376Orientation.signs (fun _ => false) box30376_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box30376_12_gram10_run (by decide +kernel)

def box30376_12_gram6 : Tree 12 := .split 3 0x658321535362 5 6 (113968323724940) box30376_12_gram7 box30376_12_gram10
private theorem box30376_12_gram6_checked : box30376_12_gram6.checkToFrom row30376Orientation.signs (fun _ => false) box30376_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box30376_12_gram6_run box30376_12_gram6_left_eq box30376_12_gram6_right_eq box30376_12_gram7_checked box30376_12_gram10_checked

def box30376_12_gram0 : Tree 12 := .split 8 0x3286a2767263706363a763977286a083 5 6 (88192927845661) box30376_12_gram1 box30376_12_gram6
private theorem box30376_12_gram0_checked : box30376_12_gram0.checkToFrom row30376Orientation.signs (fun _ => false) box30376_12_start = true :=
  Tree.checkToFrom_split_eq box30376_12_gram0_run box30376_12_gram0_left_eq box30376_12_gram0_right_eq box30376_12_gram1_checked box30376_12_gram6_checked

def box30376_12 : CoherenceTree 12 := .box box30376_12_gram0

theorem box30376_12_checked : box30376_12.withAngles row30376Pattern row30376Orientation.signs row30376Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30376Pattern) (s := row30376Orientation.signs) (cuts := row30376Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box30376_12_gram0)
    box30376_12_start_eq box30376_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
