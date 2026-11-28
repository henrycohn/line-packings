module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box08.Bounds

/-! # Gram checks for row 27654 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27654_8_gram2_run : box27654_8_gram1_left.bind (run row27654Orientation.signs 0 0x0) = box27654_8_gram1_left :=
  run_from_zero row27654Orientation.signs 0 box27654_8_gram1_left

private def box27654_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram1_left 0 0 0 7 (71478005935787) false).map Grid.toRows)
private def box27654_8_gram2_left : Option (Grid 12) := box27654_8_gram2_leftRows.map Grid.ofRows
private theorem box27654_8_gram2_left_eq : splitChild? row27654Orientation.signs box27654_8_gram1_left 0 0 0 7 (71478005935787) false = box27654_8_gram2_left := by decide +kernel

private def box27654_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram1_left 0 0 0 7 (71478005935787) true).map Grid.toRows)
private def box27654_8_gram2_right : Option (Grid 12) := box27654_8_gram2_rightRows.map Grid.ofRows
private theorem box27654_8_gram2_right_eq : splitChild? row27654Orientation.signs box27654_8_gram1_left 0 0 0 7 (71478005935787) true = box27654_8_gram2_right := by decide +kernel

private def box27654_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram2_left.bind (run row27654Orientation.signs 23 0x875187418541849054808470872085b7b5a271827082807250218790849098708720708280728790987097408720))).map Grid.toRows)
private def box27654_8_gram3_run0 : Option (Grid 12) := box27654_8_gram3_run0Rows.map Grid.ofRows
private theorem box27654_8_gram3_run0_eq : (box27654_8_gram2_left.bind (run row27654Orientation.signs 23 0x875187418541849054808470872085b7b5a271827082807250218790849098708720708280728790987097408720)) = box27654_8_gram3_run0 := by decide +kernel

private theorem box27654_8_gram3_run : box27654_8_gram2_left.bind (run row27654Orientation.signs 23 0x875187418541849054808470872085b7b5a271827082807250218790849098708720708280728790987097408720) = box27654_8_gram3_run0 :=
  box27654_8_gram3_run0_eq

def box27654_8_gram3 : Tree 12 := .close 23 0x875187418541849054808470872085b7b5a271827082807250218790849098708720708280728790987097408720
private theorem box27654_8_gram3_checked : box27654_8_gram3.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box27654_8_gram3_run (by decide +kernel)

private def box27654_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram2_right.bind (run row27654Orientation.signs 1 0xb074))).map Grid.toRows)
private def box27654_8_gram4_run0 : Option (Grid 12) := box27654_8_gram4_run0Rows.map Grid.ofRows
private theorem box27654_8_gram4_run0_eq : (box27654_8_gram2_right.bind (run row27654Orientation.signs 1 0xb074)) = box27654_8_gram4_run0 := by decide +kernel

private theorem box27654_8_gram4_run : box27654_8_gram2_right.bind (run row27654Orientation.signs 1 0xb074) = box27654_8_gram4_run0 :=
  box27654_8_gram4_run0_eq

private def box27654_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram4_run0 0 0 1 7 (-138200442872082) false).map Grid.toRows)
private def box27654_8_gram4_left : Option (Grid 12) := box27654_8_gram4_leftRows.map Grid.ofRows
private theorem box27654_8_gram4_left_eq : splitChild? row27654Orientation.signs box27654_8_gram4_run0 0 0 1 7 (-138200442872082) false = box27654_8_gram4_left := by decide +kernel

private def box27654_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram4_run0 0 0 1 7 (-138200442872082) true).map Grid.toRows)
private def box27654_8_gram4_right : Option (Grid 12) := box27654_8_gram4_rightRows.map Grid.ofRows
private theorem box27654_8_gram4_right_eq : splitChild? row27654Orientation.signs box27654_8_gram4_run0 0 0 1 7 (-138200442872082) true = box27654_8_gram4_right := by decide +kernel

private def box27654_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram4_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_8_gram5_run0 : Option (Grid 12) := box27654_8_gram5_run0Rows.map Grid.ofRows
private theorem box27654_8_gram5_run0_eq : (box27654_8_gram4_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_8_gram5_run0 := by decide +kernel

private theorem box27654_8_gram5_run : box27654_8_gram4_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_8_gram5_run0 :=
  box27654_8_gram5_run0_eq

def box27654_8_gram5 : Tree 12 := .close 1 0x7210
private theorem box27654_8_gram5_checked : box27654_8_gram5.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box27654_8_gram5_run (by decide +kernel)

private def box27654_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram4_right.bind (run row27654Orientation.signs 2 0x95415471))).map Grid.toRows)
private def box27654_8_gram6_run0 : Option (Grid 12) := box27654_8_gram6_run0Rows.map Grid.ofRows
private theorem box27654_8_gram6_run0_eq : (box27654_8_gram4_right.bind (run row27654Orientation.signs 2 0x95415471)) = box27654_8_gram6_run0 := by decide +kernel

private theorem box27654_8_gram6_run : box27654_8_gram4_right.bind (run row27654Orientation.signs 2 0x95415471) = box27654_8_gram6_run0 :=
  box27654_8_gram6_run0_eq

private def box27654_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram6_run0 0 0 0 7 (93628302151457) false).map Grid.toRows)
private def box27654_8_gram6_left : Option (Grid 12) := box27654_8_gram6_leftRows.map Grid.ofRows
private theorem box27654_8_gram6_left_eq : splitChild? row27654Orientation.signs box27654_8_gram6_run0 0 0 0 7 (93628302151457) false = box27654_8_gram6_left := by decide +kernel

private def box27654_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram6_run0 0 0 0 7 (93628302151457) true).map Grid.toRows)
private def box27654_8_gram6_right : Option (Grid 12) := box27654_8_gram6_rightRows.map Grid.ofRows
private theorem box27654_8_gram6_right_eq : splitChild? row27654Orientation.signs box27654_8_gram6_run0 0 0 0 7 (93628302151457) true = box27654_8_gram6_right := by decide +kernel

private def box27654_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram6_left.bind (run row27654Orientation.signs 2 0x80722170))).map Grid.toRows)
private def box27654_8_gram7_run0 : Option (Grid 12) := box27654_8_gram7_run0Rows.map Grid.ofRows
private theorem box27654_8_gram7_run0_eq : (box27654_8_gram6_left.bind (run row27654Orientation.signs 2 0x80722170)) = box27654_8_gram7_run0 := by decide +kernel

private theorem box27654_8_gram7_run : box27654_8_gram6_left.bind (run row27654Orientation.signs 2 0x80722170) = box27654_8_gram7_run0 :=
  box27654_8_gram7_run0_eq

private def box27654_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram7_run0 0 0 1 7 (-118872208126417) false).map Grid.toRows)
private def box27654_8_gram7_left : Option (Grid 12) := box27654_8_gram7_leftRows.map Grid.ofRows
private theorem box27654_8_gram7_left_eq : splitChild? row27654Orientation.signs box27654_8_gram7_run0 0 0 1 7 (-118872208126417) false = box27654_8_gram7_left := by decide +kernel

private def box27654_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram7_run0 0 0 1 7 (-118872208126417) true).map Grid.toRows)
private def box27654_8_gram7_right : Option (Grid 12) := box27654_8_gram7_rightRows.map Grid.ofRows
private theorem box27654_8_gram7_right_eq : splitChild? row27654Orientation.signs box27654_8_gram7_run0 0 0 1 7 (-118872208126417) true = box27654_8_gram7_right := by decide +kernel

private def box27654_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram7_left.bind (run row27654Orientation.signs 32 0x70b8b09880b780b4b0a4b084b98384528571b071a4518721b321879084909870a4703270a170b94085b721b7b0a5a095b175a094b974b05484938072b542a45142517341504187909870435097409540b287a175547150719741872121707310))).map Grid.toRows)
private def box27654_8_gram8_run0 : Option (Grid 12) := box27654_8_gram8_run0Rows.map Grid.ofRows
private theorem box27654_8_gram8_run0_eq : (box27654_8_gram7_left.bind (run row27654Orientation.signs 32 0x70b8b09880b780b4b0a4b084b98384528571b071a4518721b321879084909870a4703270a170b94085b721b7b0a5a095b175a094b974b05484938072b542a45142517341504187909870435097409540b287a175547150719741872121707310)) = box27654_8_gram8_run0 := by decide +kernel

private def box27654_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram8_run0.bind (run row27654Orientation.signs 16 0x70b8b09880b780b4b0a4b084b98384528571b071a4518721b321879084909870))).map Grid.toRows)
private def box27654_8_gram8_run32 : Option (Grid 12) := box27654_8_gram8_run32Rows.map Grid.ofRows
private theorem box27654_8_gram8_run32_eq : (box27654_8_gram8_run0.bind (run row27654Orientation.signs 16 0x70b8b09880b780b4b0a4b084b98384528571b071a4518721b321879084909870)) = box27654_8_gram8_run32 := by decide +kernel

private theorem box27654_8_gram8_run : box27654_8_gram7_left.bind (run row27654Orientation.signs 48 0x70b8b09880b780b4b0a4b084b98384528571b071a4518721b321879084909870a4703270a170b94085b721b7b0a5a095b175a094b974b05484938072b542a45142517341504187909870435097409540b287a175547150719741872121707310) = box27654_8_gram8_run32 :=
  run_from_eq row27654Orientation.signs 32 16 0x70b8b09880b780b4b0a4b084b98384528571b071a4518721b321879084909870a4703270a170b94085b721b7b0a5a095b175a094b974b05484938072b542a45142517341504187909870435097409540b287a175547150719741872121707310 box27654_8_gram8_run0_eq (box27654_8_gram8_run32_eq)

def box27654_8_gram8 : Tree 12 := .close 48 0x70b8b09880b780b4b0a4b084b98384528571b071a4518721b321879084909870a4703270a170b94085b721b7b0a5a095b175a094b974b05484938072b542a45142517341504187909870435097409540b287a175547150719741872121707310
private theorem box27654_8_gram8_checked : box27654_8_gram8.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box27654_8_gram8_run (by decide +kernel)

private def box27654_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram7_right.bind (run row27654Orientation.signs 4 0xb287872154719741))).map Grid.toRows)
private def box27654_8_gram9_run0 : Option (Grid 12) := box27654_8_gram9_run0Rows.map Grid.ofRows
private theorem box27654_8_gram9_run0_eq : (box27654_8_gram7_right.bind (run row27654Orientation.signs 4 0xb287872154719741)) = box27654_8_gram9_run0 := by decide +kernel

private theorem box27654_8_gram9_run : box27654_8_gram7_right.bind (run row27654Orientation.signs 4 0xb287872154719741) = box27654_8_gram9_run0 :=
  box27654_8_gram9_run0_eq

private def box27654_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram9_run0 0 0 0 7 (82553154043622) false).map Grid.toRows)
private def box27654_8_gram9_left : Option (Grid 12) := box27654_8_gram9_leftRows.map Grid.ofRows
private theorem box27654_8_gram9_left_eq : splitChild? row27654Orientation.signs box27654_8_gram9_run0 0 0 0 7 (82553154043622) false = box27654_8_gram9_left := by decide +kernel

private def box27654_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram9_run0 0 0 0 7 (82553154043622) true).map Grid.toRows)
private def box27654_8_gram9_right : Option (Grid 12) := box27654_8_gram9_rightRows.map Grid.ofRows
private theorem box27654_8_gram9_right_eq : splitChild? row27654Orientation.signs box27654_8_gram9_run0 0 0 0 7 (82553154043622) true = box27654_8_gram9_right := by decide +kernel

private def box27654_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram9_left.bind (run row27654Orientation.signs 21 0x8154548184518490845085b780728541879084909870b5408720b0728072847150218790987021709740))).map Grid.toRows)
private def box27654_8_gram10_run0 : Option (Grid 12) := box27654_8_gram10_run0Rows.map Grid.ofRows
private theorem box27654_8_gram10_run0_eq : (box27654_8_gram9_left.bind (run row27654Orientation.signs 21 0x8154548184518490845085b780728541879084909870b5408720b0728072847150218790987021709740)) = box27654_8_gram10_run0 := by decide +kernel

private theorem box27654_8_gram10_run : box27654_8_gram9_left.bind (run row27654Orientation.signs 21 0x8154548184518490845085b780728541879084909870b5408720b0728072847150218790987021709740) = box27654_8_gram10_run0 :=
  box27654_8_gram10_run0_eq

def box27654_8_gram10 : Tree 12 := .close 21 0x8154548184518490845085b780728541879084909870b5408720b0728072847150218790987021709740
private theorem box27654_8_gram10_checked : box27654_8_gram10.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box27654_8_gram10_run (by decide +kernel)

private def box27654_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram9_right.bind (run row27654Orientation.signs 3 0xb175b0725071))).map Grid.toRows)
private def box27654_8_gram11_run0 : Option (Grid 12) := box27654_8_gram11_run0Rows.map Grid.ofRows
private theorem box27654_8_gram11_run0_eq : (box27654_8_gram9_right.bind (run row27654Orientation.signs 3 0xb175b0725071)) = box27654_8_gram11_run0 := by decide +kernel

private theorem box27654_8_gram11_run : box27654_8_gram9_right.bind (run row27654Orientation.signs 3 0xb175b0725071) = box27654_8_gram11_run0 :=
  box27654_8_gram11_run0_eq

private def box27654_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram11_run0 0 0 1 7 (-109208090753585) false).map Grid.toRows)
private def box27654_8_gram11_left : Option (Grid 12) := box27654_8_gram11_leftRows.map Grid.ofRows
private theorem box27654_8_gram11_left_eq : splitChild? row27654Orientation.signs box27654_8_gram11_run0 0 0 1 7 (-109208090753585) false = box27654_8_gram11_left := by decide +kernel

private def box27654_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram11_run0 0 0 1 7 (-109208090753585) true).map Grid.toRows)
private def box27654_8_gram11_right : Option (Grid 12) := box27654_8_gram11_rightRows.map Grid.ofRows
private theorem box27654_8_gram11_right_eq : splitChild? row27654Orientation.signs box27654_8_gram11_run0 0 0 1 7 (-109208090753585) true = box27654_8_gram11_right := by decide +kernel

private def box27654_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram11_left.bind (run row27654Orientation.signs 32 0x98539852958092705270954050a985b7a095a0b4a0948593a052b071a451534150418790987043509740b5409540b175a1755471b07150719741b5418721b1702170))).map Grid.toRows)
private def box27654_8_gram12_run0 : Option (Grid 12) := box27654_8_gram12_run0Rows.map Grid.ofRows
private theorem box27654_8_gram12_run0_eq : (box27654_8_gram11_left.bind (run row27654Orientation.signs 32 0x98539852958092705270954050a985b7a095a0b4a0948593a052b071a451534150418790987043509740b5409540b175a1755471b07150719741b5418721b1702170)) = box27654_8_gram12_run0 := by decide +kernel

private def box27654_8_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram12_run0.bind (run row27654Orientation.signs 1 0x9853))).map Grid.toRows)
private def box27654_8_gram12_run32 : Option (Grid 12) := box27654_8_gram12_run32Rows.map Grid.ofRows
private theorem box27654_8_gram12_run32_eq : (box27654_8_gram12_run0.bind (run row27654Orientation.signs 1 0x9853)) = box27654_8_gram12_run32 := by decide +kernel

private theorem box27654_8_gram12_run : box27654_8_gram11_left.bind (run row27654Orientation.signs 33 0x98539852958092705270954050a985b7a095a0b4a0948593a052b071a451534150418790987043509740b5409540b175a1755471b07150719741b5418721b1702170) = box27654_8_gram12_run32 :=
  run_from_eq row27654Orientation.signs 32 1 0x98539852958092705270954050a985b7a095a0b4a0948593a052b071a451534150418790987043509740b5409540b175a1755471b07150719741b5418721b1702170 box27654_8_gram12_run0_eq (box27654_8_gram12_run32_eq)

def box27654_8_gram12 : Tree 12 := .close 33 0x98539852958092705270954050a985b7a095a0b4a0948593a052b071a451534150418790987043509740b5409540b175a1755471b07150719741b5418721b1702170
private theorem box27654_8_gram12_checked : box27654_8_gram12.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box27654_8_gram12_run (by decide +kernel)

private def box27654_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram11_right.bind (run row27654Orientation.signs 32 0x80b780b4b084b07280728471b071874184909870845085b7b287847585938493872187909870b54085b721b7b287b175b072807253418721879098704350b540954021b7b287b1758072b0718721879098709740b54021b7b175547150719741b540))).map Grid.toRows)
private def box27654_8_gram13_run0 : Option (Grid 12) := box27654_8_gram13_run0Rows.map Grid.ofRows
private theorem box27654_8_gram13_run0_eq : (box27654_8_gram11_right.bind (run row27654Orientation.signs 32 0x80b780b4b084b07280728471b071874184909870845085b7b287847585938493872187909870b54085b721b7b287b175b072807253418721879098704350b540954021b7b287b1758072b0718721879098709740b54021b7b175547150719741b540)) = box27654_8_gram13_run0 := by decide +kernel

private def box27654_8_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram13_run0.bind (run row27654Orientation.signs 17 0x80b780b4b084b07280728471b071874184909870845085b7b2878475859384938721))).map Grid.toRows)
private def box27654_8_gram13_run32 : Option (Grid 12) := box27654_8_gram13_run32Rows.map Grid.ofRows
private theorem box27654_8_gram13_run32_eq : (box27654_8_gram13_run0.bind (run row27654Orientation.signs 17 0x80b780b4b084b07280728471b071874184909870845085b7b2878475859384938721)) = box27654_8_gram13_run32 := by decide +kernel

private theorem box27654_8_gram13_run : box27654_8_gram11_right.bind (run row27654Orientation.signs 49 0x80b780b4b084b07280728471b071874184909870845085b7b287847585938493872187909870b54085b721b7b287b175b072807253418721879098704350b540954021b7b287b1758072b0718721879098709740b54021b7b175547150719741b540) = box27654_8_gram13_run32 :=
  run_from_eq row27654Orientation.signs 32 17 0x80b780b4b084b07280728471b071874184909870845085b7b287847585938493872187909870b54085b721b7b287b175b072807253418721879098704350b540954021b7b287b1758072b0718721879098709740b54021b7b175547150719741b540 box27654_8_gram13_run0_eq (box27654_8_gram13_run32_eq)

def box27654_8_gram13 : Tree 12 := .close 49 0x80b780b4b084b07280728471b071874184909870845085b7b287847585938493872187909870b54085b721b7b287b175b072807253418721879098704350b540954021b7b287b1758072b0718721879098709740b54021b7b175547150719741b540
private theorem box27654_8_gram13_checked : box27654_8_gram13.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box27654_8_gram13_run (by decide +kernel)

def box27654_8_gram11 : Tree 12 := .split 3 0xb175b0725071 1 7 (-109208090753585) box27654_8_gram12 box27654_8_gram13
private theorem box27654_8_gram11_checked : box27654_8_gram11.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram9_right = true :=
  Tree.checkToFrom_split_eq box27654_8_gram11_run box27654_8_gram11_left_eq box27654_8_gram11_right_eq box27654_8_gram12_checked box27654_8_gram13_checked

def box27654_8_gram9 : Tree 12 := .split 4 0xb287872154719741 0 7 (82553154043622) box27654_8_gram10 box27654_8_gram11
private theorem box27654_8_gram9_checked : box27654_8_gram9.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box27654_8_gram9_run box27654_8_gram9_left_eq box27654_8_gram9_right_eq box27654_8_gram10_checked box27654_8_gram11_checked

def box27654_8_gram7 : Tree 12 := .split 2 0x80722170 1 7 (-118872208126417) box27654_8_gram8 box27654_8_gram9
private theorem box27654_8_gram7_checked : box27654_8_gram7.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box27654_8_gram7_run box27654_8_gram7_left_eq box27654_8_gram7_right_eq box27654_8_gram8_checked box27654_8_gram9_checked

private def box27654_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram6_right.bind (run row27654Orientation.signs 4 0xb072b28787212170))).map Grid.toRows)
private def box27654_8_gram14_run0 : Option (Grid 12) := box27654_8_gram14_run0Rows.map Grid.ofRows
private theorem box27654_8_gram14_run0_eq : (box27654_8_gram6_right.bind (run row27654Orientation.signs 4 0xb072b28787212170)) = box27654_8_gram14_run0 := by decide +kernel

private theorem box27654_8_gram14_run : box27654_8_gram6_right.bind (run row27654Orientation.signs 4 0xb072b28787212170) = box27654_8_gram14_run0 :=
  box27654_8_gram14_run0_eq

private def box27654_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram14_run0 0 0 1 7 (-118872208126417) false).map Grid.toRows)
private def box27654_8_gram14_left : Option (Grid 12) := box27654_8_gram14_leftRows.map Grid.ofRows
private theorem box27654_8_gram14_left_eq : splitChild? row27654Orientation.signs box27654_8_gram14_run0 0 0 1 7 (-118872208126417) false = box27654_8_gram14_left := by decide +kernel

private def box27654_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram14_run0 0 0 1 7 (-118872208126417) true).map Grid.toRows)
private def box27654_8_gram14_right : Option (Grid 12) := box27654_8_gram14_rightRows.map Grid.ofRows
private theorem box27654_8_gram14_right_eq : splitChild? row27654Orientation.signs box27654_8_gram14_run0 0 0 1 7 (-118872208126417) true = box27654_8_gram14_right := by decide +kernel

private def box27654_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram14_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_8_gram15_run0 : Option (Grid 12) := box27654_8_gram15_run0Rows.map Grid.ofRows
private theorem box27654_8_gram15_run0_eq : (box27654_8_gram14_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_8_gram15_run0 := by decide +kernel

private theorem box27654_8_gram15_run : box27654_8_gram14_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_8_gram15_run0 :=
  box27654_8_gram15_run0_eq

def box27654_8_gram15 : Tree 12 := .close 1 0x7210
private theorem box27654_8_gram15_checked : box27654_8_gram15.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box27654_8_gram15_run (by decide +kernel)

private def box27654_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram14_right.bind (run row27654Orientation.signs 8 0x97537341534143509540b17554715071))).map Grid.toRows)
private def box27654_8_gram16_run0 : Option (Grid 12) := box27654_8_gram16_run0Rows.map Grid.ofRows
private theorem box27654_8_gram16_run0_eq : (box27654_8_gram14_right.bind (run row27654Orientation.signs 8 0x97537341534143509540b17554715071)) = box27654_8_gram16_run0 := by decide +kernel

private theorem box27654_8_gram16_run : box27654_8_gram14_right.bind (run row27654Orientation.signs 8 0x97537341534143509540b17554715071) = box27654_8_gram16_run0 :=
  box27654_8_gram16_run0_eq

private def box27654_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram16_run0 0 0 0 7 (104703450259292) false).map Grid.toRows)
private def box27654_8_gram16_left : Option (Grid 12) := box27654_8_gram16_leftRows.map Grid.ofRows
private theorem box27654_8_gram16_left_eq : splitChild? row27654Orientation.signs box27654_8_gram16_run0 0 0 0 7 (104703450259292) false = box27654_8_gram16_left := by decide +kernel

private def box27654_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram16_run0 0 0 0 7 (104703450259292) true).map Grid.toRows)
private def box27654_8_gram16_right : Option (Grid 12) := box27654_8_gram16_rightRows.map Grid.ofRows
private theorem box27654_8_gram16_right_eq : splitChild? row27654Orientation.signs box27654_8_gram16_run0 0 0 0 7 (104703450259292) true = box27654_8_gram16_right := by decide +kernel

private def box27654_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram16_left.bind (run row27654Orientation.signs 4 0x9870b07280729740))).map Grid.toRows)
private def box27654_8_gram17_run0 : Option (Grid 12) := box27654_8_gram17_run0Rows.map Grid.ofRows
private theorem box27654_8_gram17_run0_eq : (box27654_8_gram16_left.bind (run row27654Orientation.signs 4 0x9870b07280729740)) = box27654_8_gram17_run0 := by decide +kernel

private theorem box27654_8_gram17_run : box27654_8_gram16_left.bind (run row27654Orientation.signs 4 0x9870b07280729740) = box27654_8_gram17_run0 :=
  box27654_8_gram17_run0_eq

private def box27654_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram17_run0 0 0 1 7 (-109208090753585) false).map Grid.toRows)
private def box27654_8_gram17_left : Option (Grid 12) := box27654_8_gram17_leftRows.map Grid.ofRows
private theorem box27654_8_gram17_left_eq : splitChild? row27654Orientation.signs box27654_8_gram17_run0 0 0 1 7 (-109208090753585) false = box27654_8_gram17_left := by decide +kernel

private def box27654_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram17_run0 0 0 1 7 (-109208090753585) true).map Grid.toRows)
private def box27654_8_gram17_right : Option (Grid 12) := box27654_8_gram17_rightRows.map Grid.ofRows
private theorem box27654_8_gram17_right_eq : splitChild? row27654Orientation.signs box27654_8_gram17_run0 0 0 1 7 (-109208090753585) true = box27654_8_gram17_right := by decide +kernel

private def box27654_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram17_left.bind (run row27654Orientation.signs 14 0x8541845085b787938493857154714371b54173418721b17021707310))).map Grid.toRows)
private def box27654_8_gram18_run0 : Option (Grid 12) := box27654_8_gram18_run0Rows.map Grid.ofRows
private theorem box27654_8_gram18_run0_eq : (box27654_8_gram17_left.bind (run row27654Orientation.signs 14 0x8541845085b787938493857154714371b54173418721b17021707310)) = box27654_8_gram18_run0 := by decide +kernel

private theorem box27654_8_gram18_run : box27654_8_gram17_left.bind (run row27654Orientation.signs 14 0x8541845085b787938493857154714371b54173418721b17021707310) = box27654_8_gram18_run0 :=
  box27654_8_gram18_run0_eq

def box27654_8_gram18 : Tree 12 := .close 14 0x8541845085b787938493857154714371b54173418721b17021707310
private theorem box27654_8_gram18_checked : box27654_8_gram18.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box27654_8_gram18_run (by decide +kernel)

private def box27654_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram17_right.bind (run row27654Orientation.signs 32 0xa0b4b071954085baa097b17592539053a8b28541b970b5409540b974849390538432b271b071327097409540b1759053a451734153415041b54095405471b0715071))).map Grid.toRows)
private def box27654_8_gram19_run0 : Option (Grid 12) := box27654_8_gram19_run0Rows.map Grid.ofRows
private theorem box27654_8_gram19_run0_eq : (box27654_8_gram17_right.bind (run row27654Orientation.signs 32 0xa0b4b071954085baa097b17592539053a8b28541b970b5409540b974849390538432b271b071327097409540b1759053a451734153415041b54095405471b0715071)) = box27654_8_gram19_run0 := by decide +kernel

private def box27654_8_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram19_run0.bind (run row27654Orientation.signs 1 0xa0b4))).map Grid.toRows)
private def box27654_8_gram19_run32 : Option (Grid 12) := box27654_8_gram19_run32Rows.map Grid.ofRows
private theorem box27654_8_gram19_run32_eq : (box27654_8_gram19_run0.bind (run row27654Orientation.signs 1 0xa0b4)) = box27654_8_gram19_run32 := by decide +kernel

private theorem box27654_8_gram19_run : box27654_8_gram17_right.bind (run row27654Orientation.signs 33 0xa0b4b071954085baa097b17592539053a8b28541b970b5409540b974849390538432b271b071327097409540b1759053a451734153415041b54095405471b0715071) = box27654_8_gram19_run32 :=
  run_from_eq row27654Orientation.signs 32 1 0xa0b4b071954085baa097b17592539053a8b28541b970b5409540b974849390538432b271b071327097409540b1759053a451734153415041b54095405471b0715071 box27654_8_gram19_run0_eq (box27654_8_gram19_run32_eq)

private def box27654_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram19_run32 0 0 0 7 (99165876205374) false).map Grid.toRows)
private def box27654_8_gram19_left : Option (Grid 12) := box27654_8_gram19_leftRows.map Grid.ofRows
private theorem box27654_8_gram19_left_eq : splitChild? row27654Orientation.signs box27654_8_gram19_run32 0 0 0 7 (99165876205374) false = box27654_8_gram19_left := by decide +kernel

private def box27654_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram19_run32 0 0 0 7 (99165876205374) true).map Grid.toRows)
private def box27654_8_gram19_right : Option (Grid 12) := box27654_8_gram19_rightRows.map Grid.ofRows
private theorem box27654_8_gram19_right_eq : splitChild? row27654Orientation.signs box27654_8_gram19_run32 0 0 0 7 (99165876205374) true = box27654_8_gram19_right := by decide +kernel

private def box27654_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram19_left.bind (run row27654Orientation.signs 25 0x9174978387b1b1707350b0a950a991b8b9a5a095b175b983b9709870b170b540a097b0728072b35287213270217097407310))).map Grid.toRows)
private def box27654_8_gram20_run0 : Option (Grid 12) := box27654_8_gram20_run0Rows.map Grid.ofRows
private theorem box27654_8_gram20_run0_eq : (box27654_8_gram19_left.bind (run row27654Orientation.signs 25 0x9174978387b1b1707350b0a950a991b8b9a5a095b175b983b9709870b170b540a097b0728072b35287213270217097407310)) = box27654_8_gram20_run0 := by decide +kernel

private theorem box27654_8_gram20_run : box27654_8_gram19_left.bind (run row27654Orientation.signs 25 0x9174978387b1b1707350b0a950a991b8b9a5a095b175b983b9709870b170b540a097b0728072b35287213270217097407310) = box27654_8_gram20_run0 :=
  box27654_8_gram20_run0_eq

def box27654_8_gram20 : Tree 12 := .close 25 0x9174978387b1b1707350b0a950a991b8b9a5a095b175b983b9709870b170b540a097b0728072b35287213270217097407310
private theorem box27654_8_gram20_checked : box27654_8_gram20.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box27654_8_gram20_run (by decide +kernel)

private def box27654_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram19_right.bind (run row27654Orientation.signs 24 0x90b8b09880b7b9a5b0a5a095b08487938493b98390539852843243715071b5414231b32192703270b170217097407310))).map Grid.toRows)
private def box27654_8_gram21_run0 : Option (Grid 12) := box27654_8_gram21_run0Rows.map Grid.ofRows
private theorem box27654_8_gram21_run0_eq : (box27654_8_gram19_right.bind (run row27654Orientation.signs 24 0x90b8b09880b7b9a5b0a5a095b08487938493b98390539852843243715071b5414231b32192703270b170217097407310)) = box27654_8_gram21_run0 := by decide +kernel

private theorem box27654_8_gram21_run : box27654_8_gram19_right.bind (run row27654Orientation.signs 24 0x90b8b09880b7b9a5b0a5a095b08487938493b98390539852843243715071b5414231b32192703270b170217097407310) = box27654_8_gram21_run0 :=
  box27654_8_gram21_run0_eq

def box27654_8_gram21 : Tree 12 := .close 24 0x90b8b09880b7b9a5b0a5a095b08487938493b98390539852843243715071b5414231b32192703270b170217097407310
private theorem box27654_8_gram21_checked : box27654_8_gram21.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box27654_8_gram21_run (by decide +kernel)

def box27654_8_gram19 : Tree 12 := .split 33 0xa0b4b071954085baa097b17592539053a8b28541b970b5409540b974849390538432b271b071327097409540b1759053a451734153415041b54095405471b0715071 0 7 (99165876205374) box27654_8_gram20 box27654_8_gram21
private theorem box27654_8_gram19_checked : box27654_8_gram19.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram17_right = true :=
  Tree.checkToFrom_split_eq box27654_8_gram19_run box27654_8_gram19_left_eq box27654_8_gram19_right_eq box27654_8_gram20_checked box27654_8_gram21_checked

def box27654_8_gram17 : Tree 12 := .split 4 0x9870b07280729740 1 7 (-109208090753585) box27654_8_gram18 box27654_8_gram19
private theorem box27654_8_gram17_checked : box27654_8_gram17.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box27654_8_gram17_run box27654_8_gram17_left_eq box27654_8_gram17_right_eq box27654_8_gram18_checked box27654_8_gram19_checked

private def box27654_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram16_right.bind (run row27654Orientation.signs 15 0xa950953050a990a5a0b4b071a4519540b175a15250714071b541b1702170))).map Grid.toRows)
private def box27654_8_gram22_run0 : Option (Grid 12) := box27654_8_gram22_run0Rows.map Grid.ofRows
private theorem box27654_8_gram22_run0_eq : (box27654_8_gram16_right.bind (run row27654Orientation.signs 15 0xa950953050a990a5a0b4b071a4519540b175a15250714071b541b1702170)) = box27654_8_gram22_run0 := by decide +kernel

private theorem box27654_8_gram22_run : box27654_8_gram16_right.bind (run row27654Orientation.signs 15 0xa950953050a990a5a0b4b071a4519540b175a15250714071b541b1702170) = box27654_8_gram22_run0 :=
  box27654_8_gram22_run0_eq

def box27654_8_gram22 : Tree 12 := .close 15 0xa950953050a990a5a0b4b071a4519540b175a15250714071b541b1702170
private theorem box27654_8_gram22_checked : box27654_8_gram22.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box27654_8_gram22_run (by decide +kernel)

def box27654_8_gram16 : Tree 12 := .split 8 0x97537341534143509540b17554715071 0 7 (104703450259292) box27654_8_gram17 box27654_8_gram22
private theorem box27654_8_gram16_checked : box27654_8_gram16.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box27654_8_gram16_run box27654_8_gram16_left_eq box27654_8_gram16_right_eq box27654_8_gram17_checked box27654_8_gram22_checked

def box27654_8_gram14 : Tree 12 := .split 4 0xb072b28787212170 1 7 (-118872208126417) box27654_8_gram15 box27654_8_gram16
private theorem box27654_8_gram14_checked : box27654_8_gram14.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box27654_8_gram14_run box27654_8_gram14_left_eq box27654_8_gram14_right_eq box27654_8_gram15_checked box27654_8_gram16_checked

def box27654_8_gram6 : Tree 12 := .split 2 0x95415471 0 7 (93628302151457) box27654_8_gram7 box27654_8_gram14
private theorem box27654_8_gram6_checked : box27654_8_gram6.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box27654_8_gram6_run box27654_8_gram6_left_eq box27654_8_gram6_right_eq box27654_8_gram7_checked box27654_8_gram14_checked

def box27654_8_gram4 : Tree 12 := .split 1 0xb074 1 7 (-138200442872082) box27654_8_gram5 box27654_8_gram6
private theorem box27654_8_gram4_checked : box27654_8_gram4.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box27654_8_gram4_run box27654_8_gram4_left_eq box27654_8_gram4_right_eq box27654_8_gram5_checked box27654_8_gram6_checked

def box27654_8_gram2 : Tree 12 := .split 0 0x0 0 7 (71478005935787) box27654_8_gram3 box27654_8_gram4
theorem box27654_8_gram2_checked : box27654_8_gram2.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box27654_8_gram2_run box27654_8_gram2_left_eq box27654_8_gram2_right_eq box27654_8_gram3_checked box27654_8_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
