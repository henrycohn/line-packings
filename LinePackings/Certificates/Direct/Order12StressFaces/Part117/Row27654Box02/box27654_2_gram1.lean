module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box02.Bounds

/-! # Gram checks for row 27654 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27654_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram0_left.bind (run row27654Orientation.signs 1 0x8072))).map Grid.toRows)
private def box27654_2_gram1_run0 : Option (Grid 12) := box27654_2_gram1_run0Rows.map Grid.ofRows
private theorem box27654_2_gram1_run0_eq : (box27654_2_gram0_left.bind (run row27654Orientation.signs 1 0x8072)) = box27654_2_gram1_run0 := by decide +kernel

private theorem box27654_2_gram1_run : box27654_2_gram0_left.bind (run row27654Orientation.signs 1 0x8072) = box27654_2_gram1_run0 :=
  box27654_2_gram1_run0_eq

private def box27654_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram1_run0 0 0 1 7 (-101566519638333) false).map Grid.toRows)
private def box27654_2_gram1_left : Option (Grid 12) := box27654_2_gram1_leftRows.map Grid.ofRows
private theorem box27654_2_gram1_left_eq : splitChild? row27654Orientation.signs box27654_2_gram1_run0 0 0 1 7 (-101566519638333) false = box27654_2_gram1_left := by decide +kernel

private def box27654_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram1_run0 0 0 1 7 (-101566519638333) true).map Grid.toRows)
private def box27654_2_gram1_right : Option (Grid 12) := box27654_2_gram1_rightRows.map Grid.ofRows
private theorem box27654_2_gram1_right_eq : splitChild? row27654Orientation.signs box27654_2_gram1_run0 0 0 1 7 (-101566519638333) true = box27654_2_gram1_right := by decide +kernel

private def box27654_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram1_left.bind (run row27654Orientation.signs 1 0xa175))).map Grid.toRows)
private def box27654_2_gram2_run0 : Option (Grid 12) := box27654_2_gram2_run0Rows.map Grid.ofRows
private theorem box27654_2_gram2_run0_eq : (box27654_2_gram1_left.bind (run row27654Orientation.signs 1 0xa175)) = box27654_2_gram2_run0 := by decide +kernel

private theorem box27654_2_gram2_run : box27654_2_gram1_left.bind (run row27654Orientation.signs 1 0xa175) = box27654_2_gram2_run0 :=
  box27654_2_gram2_run0_eq

private def box27654_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram2_run0 0 0 0 7 (63039195157742) false).map Grid.toRows)
private def box27654_2_gram2_left : Option (Grid 12) := box27654_2_gram2_leftRows.map Grid.ofRows
private theorem box27654_2_gram2_left_eq : splitChild? row27654Orientation.signs box27654_2_gram2_run0 0 0 0 7 (63039195157742) false = box27654_2_gram2_left := by decide +kernel

private def box27654_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram2_run0 0 0 0 7 (63039195157742) true).map Grid.toRows)
private def box27654_2_gram2_right : Option (Grid 12) := box27654_2_gram2_rightRows.map Grid.ofRows
private theorem box27654_2_gram2_right_eq : splitChild? row27654Orientation.signs box27654_2_gram2_run0 0 0 0 7 (63039195157742) true = box27654_2_gram2_right := by decide +kernel

private def box27654_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram2_left.bind (run row27654Orientation.signs 23 0xb084b074b0827082807282a1a281a25187908490218098702197b287a175849371828072a7908790987097408720))).map Grid.toRows)
private def box27654_2_gram3_run0 : Option (Grid 12) := box27654_2_gram3_run0Rows.map Grid.ofRows
private theorem box27654_2_gram3_run0_eq : (box27654_2_gram2_left.bind (run row27654Orientation.signs 23 0xb084b074b0827082807282a1a281a25187908490218098702197b287a175849371828072a7908790987097408720)) = box27654_2_gram3_run0 := by decide +kernel

private theorem box27654_2_gram3_run : box27654_2_gram2_left.bind (run row27654Orientation.signs 23 0xb084b074b0827082807282a1a281a25187908490218098702197b287a175849371828072a7908790987097408720) = box27654_2_gram3_run0 :=
  box27654_2_gram3_run0_eq

def box27654_2_gram3 : Tree 12 := .close 23 0xb084b074b0827082807282a1a281a25187908490218098702197b287a175849371828072a7908790987097408720
private theorem box27654_2_gram3_checked : box27654_2_gram3.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box27654_2_gram3_run (by decide +kernel)

private def box27654_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram2_right.bind (run row27654Orientation.signs 1 0xb074))).map Grid.toRows)
private def box27654_2_gram4_run0 : Option (Grid 12) := box27654_2_gram4_run0Rows.map Grid.ofRows
private theorem box27654_2_gram4_run0_eq : (box27654_2_gram2_right.bind (run row27654Orientation.signs 1 0xb074)) = box27654_2_gram4_run0 := by decide +kernel

private theorem box27654_2_gram4_run : box27654_2_gram2_right.bind (run row27654Orientation.signs 1 0xb074) = box27654_2_gram4_run0 :=
  box27654_2_gram4_run0_eq

private def box27654_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram4_run0 0 0 1 7 (-144473014495557) false).map Grid.toRows)
private def box27654_2_gram4_left : Option (Grid 12) := box27654_2_gram4_leftRows.map Grid.ofRows
private theorem box27654_2_gram4_left_eq : splitChild? row27654Orientation.signs box27654_2_gram4_run0 0 0 1 7 (-144473014495557) false = box27654_2_gram4_left := by decide +kernel

private def box27654_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram4_run0 0 0 1 7 (-144473014495557) true).map Grid.toRows)
private def box27654_2_gram4_right : Option (Grid 12) := box27654_2_gram4_rightRows.map Grid.ofRows
private theorem box27654_2_gram4_right_eq : splitChild? row27654Orientation.signs box27654_2_gram4_run0 0 0 1 7 (-144473014495557) true = box27654_2_gram4_right := by decide +kernel

private def box27654_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram4_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_2_gram5_run0 : Option (Grid 12) := box27654_2_gram5_run0Rows.map Grid.ofRows
private theorem box27654_2_gram5_run0_eq : (box27654_2_gram4_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_2_gram5_run0 := by decide +kernel

private theorem box27654_2_gram5_run : box27654_2_gram4_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_2_gram5_run0 :=
  box27654_2_gram5_run0_eq

def box27654_2_gram5 : Tree 12 := .close 1 0x7210
private theorem box27654_2_gram5_checked : box27654_2_gram5.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box27654_2_gram5_run (by decide +kernel)

private def box27654_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram4_right.bind (run row27654Orientation.signs 2 0x95415471))).map Grid.toRows)
private def box27654_2_gram6_run0 : Option (Grid 12) := box27654_2_gram6_run0Rows.map Grid.ofRows
private theorem box27654_2_gram6_run0_eq : (box27654_2_gram4_right.bind (run row27654Orientation.signs 2 0x95415471)) = box27654_2_gram6_run0 := by decide +kernel

private theorem box27654_2_gram6_run : box27654_2_gram4_right.bind (run row27654Orientation.signs 2 0x95415471) = box27654_2_gram6_run0 :=
  box27654_2_gram6_run0_eq

private def box27654_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram6_run0 0 0 0 7 (86682027774670) false).map Grid.toRows)
private def box27654_2_gram6_left : Option (Grid 12) := box27654_2_gram6_leftRows.map Grid.ofRows
private theorem box27654_2_gram6_left_eq : splitChild? row27654Orientation.signs box27654_2_gram6_run0 0 0 0 7 (86682027774670) false = box27654_2_gram6_left := by decide +kernel

private def box27654_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram6_run0 0 0 0 7 (86682027774670) true).map Grid.toRows)
private def box27654_2_gram6_right : Option (Grid 12) := box27654_2_gram6_rightRows.map Grid.ofRows
private theorem box27654_2_gram6_right_eq : splitChild? row27654Orientation.signs box27654_2_gram6_run0 0 0 0 7 (86682027774670) true = box27654_2_gram6_right := by decide +kernel

private def box27654_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram6_left.bind (run row27654Orientation.signs 32 0x85415480845085b7847584909870b5408540508185b7807287215021879084909870b54021b7b287b175b0728072b071872150218790b54021b7b287b175b072807287215021879021809870b540b287b072807250218790218098708720b2878072879080728790987084938072879098708072872121709740))).map Grid.toRows)
private def box27654_2_gram7_run0 : Option (Grid 12) := box27654_2_gram7_run0Rows.map Grid.ofRows
private theorem box27654_2_gram7_run0_eq : (box27654_2_gram6_left.bind (run row27654Orientation.signs 32 0x85415480845085b7847584909870b5408540508185b7807287215021879084909870b54021b7b287b175b0728072b071872150218790b54021b7b287b175b072807287215021879021809870b540b287b072807250218790218098708720b2878072879080728790987084938072879098708072872121709740)) = box27654_2_gram7_run0 := by decide +kernel

private def box27654_2_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram7_run0.bind (run row27654Orientation.signs 29 0x85415480845085b7847584909870b5408540508185b7807287215021879084909870b54021b7b287b175b0728072b071872150218790b54021b7))).map Grid.toRows)
private def box27654_2_gram7_run32 : Option (Grid 12) := box27654_2_gram7_run32Rows.map Grid.ofRows
private theorem box27654_2_gram7_run32_eq : (box27654_2_gram7_run0.bind (run row27654Orientation.signs 29 0x85415480845085b7847584909870b5408540508185b7807287215021879084909870b54021b7b287b175b0728072b071872150218790b54021b7)) = box27654_2_gram7_run32 := by decide +kernel

private theorem box27654_2_gram7_run : box27654_2_gram6_left.bind (run row27654Orientation.signs 61 0x85415480845085b7847584909870b5408540508185b7807287215021879084909870b54021b7b287b175b0728072b071872150218790b54021b7b287b175b072807287215021879021809870b540b287b072807250218790218098708720b2878072879080728790987084938072879098708072872121709740) = box27654_2_gram7_run32 :=
  run_from_eq row27654Orientation.signs 32 29 0x85415480845085b7847584909870b5408540508185b7807287215021879084909870b54021b7b287b175b0728072b071872150218790b54021b7b287b175b072807287215021879021809870b540b287b072807250218790218098708720b2878072879080728790987084938072879098708072872121709740 box27654_2_gram7_run0_eq (box27654_2_gram7_run32_eq)

def box27654_2_gram7 : Tree 12 := .close 61 0x85415480845085b7847584909870b5408540508185b7807287215021879084909870b54021b7b287b175b0728072b071872150218790b54021b7b287b175b072807287215021879021809870b540b287b072807250218790218098708720b2878072879080728790987084938072879098708072872121709740
private theorem box27654_2_gram7_checked : box27654_2_gram7.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box27654_2_gram7_run (by decide +kernel)

private theorem box27654_2_gram8_run : box27654_2_gram6_right.bind (run row27654Orientation.signs 0 0x0) = box27654_2_gram6_right :=
  run_from_zero row27654Orientation.signs 0 box27654_2_gram6_right

private def box27654_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram6_right 0 0 1 7 (-123019767066945) false).map Grid.toRows)
private def box27654_2_gram8_left : Option (Grid 12) := box27654_2_gram8_leftRows.map Grid.ofRows
private theorem box27654_2_gram8_left_eq : splitChild? row27654Orientation.signs box27654_2_gram6_right 0 0 1 7 (-123019767066945) false = box27654_2_gram8_left := by decide +kernel

private def box27654_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram6_right 0 0 1 7 (-123019767066945) true).map Grid.toRows)
private def box27654_2_gram8_right : Option (Grid 12) := box27654_2_gram8_rightRows.map Grid.ofRows
private theorem box27654_2_gram8_right_eq : splitChild? row27654Orientation.signs box27654_2_gram6_right 0 0 1 7 (-123019767066945) true = box27654_2_gram8_right := by decide +kernel

private def box27654_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram8_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_2_gram9_run0 : Option (Grid 12) := box27654_2_gram9_run0Rows.map Grid.ofRows
private theorem box27654_2_gram9_run0_eq : (box27654_2_gram8_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_2_gram9_run0 := by decide +kernel

private theorem box27654_2_gram9_run : box27654_2_gram8_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_2_gram9_run0 :=
  box27654_2_gram9_run0_eq

def box27654_2_gram9 : Tree 12 := .close 1 0x7210
private theorem box27654_2_gram9_checked : box27654_2_gram9.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box27654_2_gram9_run (by decide +kernel)

private def box27654_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram8_right.bind (run row27654Orientation.signs 12 0x73415341435095409753a451734150414350954054715071))).map Grid.toRows)
private def box27654_2_gram10_run0 : Option (Grid 12) := box27654_2_gram10_run0Rows.map Grid.ofRows
private theorem box27654_2_gram10_run0_eq : (box27654_2_gram8_right.bind (run row27654Orientation.signs 12 0x73415341435095409753a451734150414350954054715071)) = box27654_2_gram10_run0 := by decide +kernel

private theorem box27654_2_gram10_run : box27654_2_gram8_right.bind (run row27654Orientation.signs 12 0x73415341435095409753a451734150414350954054715071) = box27654_2_gram10_run0 :=
  box27654_2_gram10_run0_eq

private def box27654_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram10_run0 0 0 0 7 (98503444083134) false).map Grid.toRows)
private def box27654_2_gram10_left : Option (Grid 12) := box27654_2_gram10_leftRows.map Grid.ofRows
private theorem box27654_2_gram10_left_eq : splitChild? row27654Orientation.signs box27654_2_gram10_run0 0 0 0 7 (98503444083134) false = box27654_2_gram10_left := by decide +kernel

private def box27654_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram10_run0 0 0 0 7 (98503444083134) true).map Grid.toRows)
private def box27654_2_gram10_right : Option (Grid 12) := box27654_2_gram10_rightRows.map Grid.ofRows
private theorem box27654_2_gram10_right_eq : splitChild? row27654Orientation.signs box27654_2_gram10_run0 0 0 0 7 (98503444083134) true = box27654_2_gram10_right := by decide +kernel

private def box27654_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram10_left.bind (run row27654Orientation.signs 26 0xb1758072b532b2818790b287b1758072b352b53287908072b35287909870b170a097b287b0728072872192703270217097407310))).map Grid.toRows)
private def box27654_2_gram11_run0 : Option (Grid 12) := box27654_2_gram11_run0Rows.map Grid.ofRows
private theorem box27654_2_gram11_run0_eq : (box27654_2_gram10_left.bind (run row27654Orientation.signs 26 0xb1758072b532b2818790b287b1758072b352b53287908072b35287909870b170a097b287b0728072872192703270217097407310)) = box27654_2_gram11_run0 := by decide +kernel

private theorem box27654_2_gram11_run : box27654_2_gram10_left.bind (run row27654Orientation.signs 26 0xb1758072b532b2818790b287b1758072b352b53287908072b35287909870b170a097b287b0728072872192703270217097407310) = box27654_2_gram11_run0 :=
  box27654_2_gram11_run0_eq

private def box27654_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram11_run0 0 0 1 7 (-112293143352639) false).map Grid.toRows)
private def box27654_2_gram11_left : Option (Grid 12) := box27654_2_gram11_leftRows.map Grid.ofRows
private theorem box27654_2_gram11_left_eq : splitChild? row27654Orientation.signs box27654_2_gram11_run0 0 0 1 7 (-112293143352639) false = box27654_2_gram11_left := by decide +kernel

private def box27654_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram11_run0 0 0 1 7 (-112293143352639) true).map Grid.toRows)
private def box27654_2_gram11_right : Option (Grid 12) := box27654_2_gram11_rightRows.map Grid.ofRows
private theorem box27654_2_gram11_right_eq : splitChild? row27654Orientation.signs box27654_2_gram11_run0 0 0 1 7 (-112293143352639) true = box27654_2_gram11_right := by decide +kernel

private def box27654_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram11_left.bind (run row27654Orientation.signs 8 0x82b78793b28173419870437021707310))).map Grid.toRows)
private def box27654_2_gram12_run0 : Option (Grid 12) := box27654_2_gram12_run0Rows.map Grid.ofRows
private theorem box27654_2_gram12_run0_eq : (box27654_2_gram11_left.bind (run row27654Orientation.signs 8 0x82b78793b28173419870437021707310)) = box27654_2_gram12_run0 := by decide +kernel

private theorem box27654_2_gram12_run : box27654_2_gram11_left.bind (run row27654Orientation.signs 8 0x82b78793b28173419870437021707310) = box27654_2_gram12_run0 :=
  box27654_2_gram12_run0_eq

def box27654_2_gram12 : Tree 12 := .close 8 0x82b78793b28173419870437021707310
private theorem box27654_2_gram12_checked : box27654_2_gram12.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box27654_2_gram12_run (by decide +kernel)

private def box27654_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram11_right.bind (run row27654Orientation.signs 31 0xb0a4b094a094b98390539852b3528532b281a4514051534150413270b17073504350a150b5409540b0a950a985b721b7b287a095b175b983547150717341))).map Grid.toRows)
private def box27654_2_gram13_run0 : Option (Grid 12) := box27654_2_gram13_run0Rows.map Grid.ofRows
private theorem box27654_2_gram13_run0_eq : (box27654_2_gram11_right.bind (run row27654Orientation.signs 31 0xb0a4b094a094b98390539852b3528532b281a4514051534150413270b17073504350a150b5409540b0a950a985b721b7b287a095b175b983547150717341)) = box27654_2_gram13_run0 := by decide +kernel

private theorem box27654_2_gram13_run : box27654_2_gram11_right.bind (run row27654Orientation.signs 31 0xb0a4b094a094b98390539852b3528532b281a4514051534150413270b17073504350a150b5409540b0a950a985b721b7b287a095b175b983547150717341) = box27654_2_gram13_run0 :=
  box27654_2_gram13_run0_eq

def box27654_2_gram13 : Tree 12 := .close 31 0xb0a4b094a094b98390539852b3528532b281a4514051534150413270b17073504350a150b5409540b0a950a985b721b7b287a095b175b983547150717341
private theorem box27654_2_gram13_checked : box27654_2_gram13.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box27654_2_gram13_run (by decide +kernel)

def box27654_2_gram11 : Tree 12 := .split 26 0xb1758072b532b2818790b287b1758072b352b53287908072b35287909870b170a097b287b0728072872192703270217097407310 1 7 (-112293143352639) box27654_2_gram12 box27654_2_gram13
private theorem box27654_2_gram11_checked : box27654_2_gram11.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram10_left = true :=
  Tree.checkToFrom_split_eq box27654_2_gram11_run box27654_2_gram11_left_eq box27654_2_gram11_right_eq box27654_2_gram12_checked box27654_2_gram13_checked

private def box27654_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram10_right.bind (run row27654Orientation.signs 21 0xa95050a9a0b4b072b281b170b175b072b532534143509540a097b287b352507187213270217097407310))).map Grid.toRows)
private def box27654_2_gram14_run0 : Option (Grid 12) := box27654_2_gram14_run0Rows.map Grid.ofRows
private theorem box27654_2_gram14_run0_eq : (box27654_2_gram10_right.bind (run row27654Orientation.signs 21 0xa95050a9a0b4b072b281b170b175b072b532534143509540a097b287b352507187213270217097407310)) = box27654_2_gram14_run0 := by decide +kernel

private theorem box27654_2_gram14_run : box27654_2_gram10_right.bind (run row27654Orientation.signs 21 0xa95050a9a0b4b072b281b170b175b072b532534143509540a097b287b352507187213270217097407310) = box27654_2_gram14_run0 :=
  box27654_2_gram14_run0_eq

def box27654_2_gram14 : Tree 12 := .close 21 0xa95050a9a0b4b072b281b170b175b072b532534143509540a097b287b352507187213270217097407310
private theorem box27654_2_gram14_checked : box27654_2_gram14.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box27654_2_gram14_run (by decide +kernel)

def box27654_2_gram10 : Tree 12 := .split 12 0x73415341435095409753a451734150414350954054715071 0 7 (98503444083134) box27654_2_gram11 box27654_2_gram14
private theorem box27654_2_gram10_checked : box27654_2_gram10.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram8_right = true :=
  Tree.checkToFrom_split_eq box27654_2_gram10_run box27654_2_gram10_left_eq box27654_2_gram10_right_eq box27654_2_gram11_checked box27654_2_gram14_checked

def box27654_2_gram8 : Tree 12 := .split 0 0x0 1 7 (-123019767066945) box27654_2_gram9 box27654_2_gram10
private theorem box27654_2_gram8_checked : box27654_2_gram8.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box27654_2_gram8_run box27654_2_gram8_left_eq box27654_2_gram8_right_eq box27654_2_gram9_checked box27654_2_gram10_checked

def box27654_2_gram6 : Tree 12 := .split 2 0x95415471 0 7 (86682027774670) box27654_2_gram7 box27654_2_gram8
private theorem box27654_2_gram6_checked : box27654_2_gram6.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box27654_2_gram6_run box27654_2_gram6_left_eq box27654_2_gram6_right_eq box27654_2_gram7_checked box27654_2_gram8_checked

def box27654_2_gram4 : Tree 12 := .split 1 0xb074 1 7 (-144473014495557) box27654_2_gram5 box27654_2_gram6
private theorem box27654_2_gram4_checked : box27654_2_gram4.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box27654_2_gram4_run box27654_2_gram4_left_eq box27654_2_gram4_right_eq box27654_2_gram5_checked box27654_2_gram6_checked

def box27654_2_gram2 : Tree 12 := .split 1 0xa175 0 7 (63039195157742) box27654_2_gram3 box27654_2_gram4
private theorem box27654_2_gram2_checked : box27654_2_gram2.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box27654_2_gram2_run box27654_2_gram2_left_eq box27654_2_gram2_right_eq box27654_2_gram3_checked box27654_2_gram4_checked

private def box27654_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram1_right.bind (run row27654Orientation.signs 2 0x95415471))).map Grid.toRows)
private def box27654_2_gram15_run0 : Option (Grid 12) := box27654_2_gram15_run0Rows.map Grid.ofRows
private theorem box27654_2_gram15_run0_eq : (box27654_2_gram1_right.bind (run row27654Orientation.signs 2 0x95415471)) = box27654_2_gram15_run0 := by decide +kernel

private theorem box27654_2_gram15_run : box27654_2_gram1_right.bind (run row27654Orientation.signs 2 0x95415471) = box27654_2_gram15_run0 :=
  box27654_2_gram15_run0_eq

private def box27654_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram15_run0 0 0 0 7 (63039195157742) false).map Grid.toRows)
private def box27654_2_gram15_left : Option (Grid 12) := box27654_2_gram15_leftRows.map Grid.ofRows
private theorem box27654_2_gram15_left_eq : splitChild? row27654Orientation.signs box27654_2_gram15_run0 0 0 0 7 (63039195157742) false = box27654_2_gram15_left := by decide +kernel

private def box27654_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram15_run0 0 0 0 7 (63039195157742) true).map Grid.toRows)
private def box27654_2_gram15_right : Option (Grid 12) := box27654_2_gram15_rightRows.map Grid.ofRows
private theorem box27654_2_gram15_right_eq : splitChild? row27654Orientation.signs box27654_2_gram15_run0 0 0 0 7 (63039195157742) true = box27654_2_gram15_right := by decide +kernel

private def box27654_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram15_left.bind (run row27654Orientation.signs 14 0xb084b082408180718490847082708710807287908490987097408720))).map Grid.toRows)
private def box27654_2_gram16_run0 : Option (Grid 12) := box27654_2_gram16_run0Rows.map Grid.ofRows
private theorem box27654_2_gram16_run0_eq : (box27654_2_gram15_left.bind (run row27654Orientation.signs 14 0xb084b082408180718490847082708710807287908490987097408720)) = box27654_2_gram16_run0 := by decide +kernel

private theorem box27654_2_gram16_run : box27654_2_gram15_left.bind (run row27654Orientation.signs 14 0xb084b082408180718490847082708710807287908490987097408720) = box27654_2_gram16_run0 :=
  box27654_2_gram16_run0_eq

def box27654_2_gram16 : Tree 12 := .close 14 0xb084b082408180718490847082708710807287908490987097408720
private theorem box27654_2_gram16_checked : box27654_2_gram16.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram15_left = true :=
  Tree.checkToFrom_close_eq box27654_2_gram16_run (by decide +kernel)

private theorem box27654_2_gram17_run : box27654_2_gram15_right.bind (run row27654Orientation.signs 0 0x0) = box27654_2_gram15_right :=
  run_from_zero row27654Orientation.signs 0 box27654_2_gram15_right

private def box27654_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram15_right 0 0 1 7 (-58660024781110) false).map Grid.toRows)
private def box27654_2_gram17_left : Option (Grid 12) := box27654_2_gram17_leftRows.map Grid.ofRows
private theorem box27654_2_gram17_left_eq : splitChild? row27654Orientation.signs box27654_2_gram15_right 0 0 1 7 (-58660024781110) false = box27654_2_gram17_left := by decide +kernel

private def box27654_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram15_right 0 0 1 7 (-58660024781110) true).map Grid.toRows)
private def box27654_2_gram17_right : Option (Grid 12) := box27654_2_gram17_rightRows.map Grid.ofRows
private theorem box27654_2_gram17_right_eq : splitChild? row27654Orientation.signs box27654_2_gram15_right 0 0 1 7 (-58660024781110) true = box27654_2_gram17_right := by decide +kernel

private def box27654_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram17_left.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_2_gram18_run0 : Option (Grid 12) := box27654_2_gram18_run0Rows.map Grid.ofRows
private theorem box27654_2_gram18_run0_eq : (box27654_2_gram17_left.bind (run row27654Orientation.signs 1 0x5471)) = box27654_2_gram18_run0 := by decide +kernel

private theorem box27654_2_gram18_run : box27654_2_gram17_left.bind (run row27654Orientation.signs 1 0x5471) = box27654_2_gram18_run0 :=
  box27654_2_gram18_run0_eq

private def box27654_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram18_run0 0 0 0 7 (86682027774670) false).map Grid.toRows)
private def box27654_2_gram18_left : Option (Grid 12) := box27654_2_gram18_leftRows.map Grid.ofRows
private theorem box27654_2_gram18_left_eq : splitChild? row27654Orientation.signs box27654_2_gram18_run0 0 0 0 7 (86682027774670) false = box27654_2_gram18_left := by decide +kernel

private def box27654_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram18_run0 0 0 0 7 (86682027774670) true).map Grid.toRows)
private def box27654_2_gram18_right : Option (Grid 12) := box27654_2_gram18_rightRows.map Grid.ofRows
private theorem box27654_2_gram18_right_eq : splitChild? row27654Orientation.signs box27654_2_gram18_run0 0 0 0 7 (86682027774670) true = box27654_2_gram18_right := by decide +kernel

private def box27654_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram18_left.bind (run row27654Orientation.signs 32 0xb482b2814281845184b084908470872085b782b78475b175b0728072b532b2818521532187908490987021308720321085b7b287b175b572b172807287909870217021308720b28780728790987032708720731073b884938072b3528790987080728790328098708720b2878072879080729740))).map Grid.toRows)
private def box27654_2_gram19_run0 : Option (Grid 12) := box27654_2_gram19_run0Rows.map Grid.ofRows
private theorem box27654_2_gram19_run0_eq : (box27654_2_gram18_left.bind (run row27654Orientation.signs 32 0xb482b2814281845184b084908470872085b782b78475b175b0728072b532b2818521532187908490987021308720321085b7b287b175b572b172807287909870217021308720b28780728790987032708720731073b884938072b3528790987080728790328098708720b2878072879080729740)) = box27654_2_gram19_run0 := by decide +kernel

private def box27654_2_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram19_run0.bind (run row27654Orientation.signs 26 0xb482b2814281845184b084908470872085b782b78475b175b0728072b532b2818521532187908490987021308720321085b7b287))).map Grid.toRows)
private def box27654_2_gram19_run32 : Option (Grid 12) := box27654_2_gram19_run32Rows.map Grid.ofRows
private theorem box27654_2_gram19_run32_eq : (box27654_2_gram19_run0.bind (run row27654Orientation.signs 26 0xb482b2814281845184b084908470872085b782b78475b175b0728072b532b2818521532187908490987021308720321085b7b287)) = box27654_2_gram19_run32 := by decide +kernel

private theorem box27654_2_gram19_run : box27654_2_gram18_left.bind (run row27654Orientation.signs 58 0xb482b2814281845184b084908470872085b782b78475b175b0728072b532b2818521532187908490987021308720321085b7b287b175b572b172807287909870217021308720b28780728790987032708720731073b884938072b3528790987080728790328098708720b2878072879080729740) = box27654_2_gram19_run32 :=
  run_from_eq row27654Orientation.signs 32 26 0xb482b2814281845184b084908470872085b782b78475b175b0728072b532b2818521532187908490987021308720321085b7b287b175b572b172807287909870217021308720b28780728790987032708720731073b884938072b3528790987080728790328098708720b2878072879080729740 box27654_2_gram19_run0_eq (box27654_2_gram19_run32_eq)

def box27654_2_gram19 : Tree 12 := .close 58 0xb482b2814281845184b084908470872085b782b78475b175b0728072b532b2818521532187908490987021308720321085b7b287b175b572b172807287909870217021308720b28780728790987032708720731073b884938072b3528790987080728790328098708720b2878072879080729740
private theorem box27654_2_gram19_checked : box27654_2_gram19.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram18_left = true :=
  Tree.checkToFrom_close_eq box27654_2_gram19_run (by decide +kernel)

private theorem box27654_2_gram20_run : box27654_2_gram18_right.bind (run row27654Orientation.signs 0 0x0) = box27654_2_gram18_right :=
  run_from_zero row27654Orientation.signs 0 box27654_2_gram18_right

private def box27654_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram18_right 0 0 1 7 (-80113272209722) false).map Grid.toRows)
private def box27654_2_gram20_left : Option (Grid 12) := box27654_2_gram20_leftRows.map Grid.ofRows
private theorem box27654_2_gram20_left_eq : splitChild? row27654Orientation.signs box27654_2_gram18_right 0 0 1 7 (-80113272209722) false = box27654_2_gram20_left := by decide +kernel

private def box27654_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram18_right 0 0 1 7 (-80113272209722) true).map Grid.toRows)
private def box27654_2_gram20_right : Option (Grid 12) := box27654_2_gram20_rightRows.map Grid.ofRows
private theorem box27654_2_gram20_right_eq : splitChild? row27654Orientation.signs box27654_2_gram18_right 0 0 1 7 (-80113272209722) true = box27654_2_gram20_right := by decide +kernel

private def box27654_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram20_left.bind (run row27654Orientation.signs 3 0x547150719741))).map Grid.toRows)
private def box27654_2_gram21_run0 : Option (Grid 12) := box27654_2_gram21_run0Rows.map Grid.ofRows
private theorem box27654_2_gram21_run0_eq : (box27654_2_gram20_left.bind (run row27654Orientation.signs 3 0x547150719741)) = box27654_2_gram21_run0 := by decide +kernel

private theorem box27654_2_gram21_run : box27654_2_gram20_left.bind (run row27654Orientation.signs 3 0x547150719741) = box27654_2_gram21_run0 :=
  box27654_2_gram21_run0_eq

private def box27654_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram21_run0 0 0 0 7 (98503444083134) false).map Grid.toRows)
private def box27654_2_gram21_left : Option (Grid 12) := box27654_2_gram21_leftRows.map Grid.ofRows
private theorem box27654_2_gram21_left_eq : splitChild? row27654Orientation.signs box27654_2_gram21_run0 0 0 0 7 (98503444083134) false = box27654_2_gram21_left := by decide +kernel

private def box27654_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram21_run0 0 0 0 7 (98503444083134) true).map Grid.toRows)
private def box27654_2_gram21_right : Option (Grid 12) := box27654_2_gram21_rightRows.map Grid.ofRows
private theorem box27654_2_gram21_right_eq : splitChild? row27654Orientation.signs box27654_2_gram21_run0 0 0 0 7 (98503444083134) true = box27654_2_gram21_right := by decide +kernel

private def box27654_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram21_left.bind (run row27654Orientation.signs 32 0x90b880b7b986b09480728790b97098708720b6a9b0a980b7b986b094807287909870b940b6a9b0a9b986b0728072b28187909870b170b940b6a9b0a9b986b175807287909870b940b540b6a9b0a9b986807287909870b940b6a9b0a9b9868072987187218790b940b6a9b0a9a0952174b9838072b35298718790427032709170b9404297a097b9749174b0728072987173419270974095409140b287b07450744071872121707310))).map Grid.toRows)
private def box27654_2_gram22_run0 : Option (Grid 12) := box27654_2_gram22_run0Rows.map Grid.ofRows
private theorem box27654_2_gram22_run0_eq : (box27654_2_gram21_left.bind (run row27654Orientation.signs 32 0x90b880b7b986b09480728790b97098708720b6a9b0a980b7b986b094807287909870b940b6a9b0a9b986b0728072b28187909870b170b940b6a9b0a9b986b175807287909870b940b540b6a9b0a9b986807287909870b940b6a9b0a9b9868072987187218790b940b6a9b0a9a0952174b9838072b35298718790427032709170b9404297a097b9749174b0728072987173419270974095409140b287b07450744071872121707310)) = box27654_2_gram22_run0 := by decide +kernel

private def box27654_2_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram22_run0.bind (run row27654Orientation.signs 32 0x90b880b7b986b09480728790b97098708720b6a9b0a980b7b986b094807287909870b940b6a9b0a9b986b0728072b28187909870b170b940b6a9b0a9b986b175807287909870b940b540b6a9b0a9b986807287909870b940b6a9b0a9b9868072987187218790b940))).map Grid.toRows)
private def box27654_2_gram22_run32 : Option (Grid 12) := box27654_2_gram22_run32Rows.map Grid.ofRows
private theorem box27654_2_gram22_run32_eq : (box27654_2_gram22_run0.bind (run row27654Orientation.signs 32 0x90b880b7b986b09480728790b97098708720b6a9b0a980b7b986b094807287909870b940b6a9b0a9b986b0728072b28187909870b170b940b6a9b0a9b986b175807287909870b940b540b6a9b0a9b986807287909870b940b6a9b0a9b9868072987187218790b940)) = box27654_2_gram22_run32 := by decide +kernel

private def box27654_2_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram22_run32.bind (run row27654Orientation.signs 20 0x90b880b7b986b09480728790b97098708720b6a9b0a980b7b986b094807287909870b940b6a9b0a9))).map Grid.toRows)
private def box27654_2_gram22_run64 : Option (Grid 12) := box27654_2_gram22_run64Rows.map Grid.ofRows
private theorem box27654_2_gram22_run64_eq : (box27654_2_gram22_run32.bind (run row27654Orientation.signs 20 0x90b880b7b986b09480728790b97098708720b6a9b0a980b7b986b094807287909870b940b6a9b0a9)) = box27654_2_gram22_run64 := by decide +kernel

private theorem box27654_2_gram22_run : box27654_2_gram21_left.bind (run row27654Orientation.signs 84 0x90b880b7b986b09480728790b97098708720b6a9b0a980b7b986b094807287909870b940b6a9b0a9b986b0728072b28187909870b170b940b6a9b0a9b986b175807287909870b940b540b6a9b0a9b986807287909870b940b6a9b0a9b9868072987187218790b940b6a9b0a9a0952174b9838072b35298718790427032709170b9404297a097b9749174b0728072987173419270974095409140b287b07450744071872121707310) = box27654_2_gram22_run64 :=
  run_from_eq row27654Orientation.signs 32 52 0x90b880b7b986b09480728790b97098708720b6a9b0a980b7b986b094807287909870b940b6a9b0a9b986b0728072b28187909870b170b940b6a9b0a9b986b175807287909870b940b540b6a9b0a9b986807287909870b940b6a9b0a9b9868072987187218790b940b6a9b0a9a0952174b9838072b35298718790427032709170b9404297a097b9749174b0728072987173419270974095409140b287b07450744071872121707310 box27654_2_gram22_run0_eq (run_from_eq row27654Orientation.signs 32 20 0x90b880b7b986b09480728790b97098708720b6a9b0a980b7b986b094807287909870b940b6a9b0a9b986b0728072b28187909870b170b940b6a9b0a9b986b175807287909870b940b540b6a9b0a9b986807287909870b940b6a9b0a9b9868072987187218790b940 box27654_2_gram22_run32_eq (box27654_2_gram22_run64_eq))

def box27654_2_gram22 : Tree 12 := .close 84 0x90b880b7b986b09480728790b97098708720b6a9b0a980b7b986b094807287909870b940b6a9b0a9b986b0728072b28187909870b170b940b6a9b0a9b986b175807287909870b940b540b6a9b0a9b986807287909870b940b6a9b0a9b9868072987187218790b940b6a9b0a9a0952174b9838072b35298718790427032709170b9404297a097b9749174b0728072987173419270974095409140b287b07450744071872121707310
private theorem box27654_2_gram22_checked : box27654_2_gram22.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram21_left = true :=
  Tree.checkToFrom_close_eq box27654_2_gram22_run (by decide +kernel)

private def box27654_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram21_right.bind (run row27654Orientation.signs 1 0xb170))).map Grid.toRows)
private def box27654_2_gram23_run0 : Option (Grid 12) := box27654_2_gram23_run0Rows.map Grid.ofRows
private theorem box27654_2_gram23_run0_eq : (box27654_2_gram21_right.bind (run row27654Orientation.signs 1 0xb170)) = box27654_2_gram23_run0 := by decide +kernel

private theorem box27654_2_gram23_run : box27654_2_gram21_right.bind (run row27654Orientation.signs 1 0xb170) = box27654_2_gram23_run0 :=
  box27654_2_gram23_run0_eq

private def box27654_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram23_run0 0 0 1 7 (-90839895924028) false).map Grid.toRows)
private def box27654_2_gram23_left : Option (Grid 12) := box27654_2_gram23_leftRows.map Grid.ofRows
private theorem box27654_2_gram23_left_eq : splitChild? row27654Orientation.signs box27654_2_gram23_run0 0 0 1 7 (-90839895924028) false = box27654_2_gram23_left := by decide +kernel

private def box27654_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram23_run0 0 0 1 7 (-90839895924028) true).map Grid.toRows)
private def box27654_2_gram23_right : Option (Grid 12) := box27654_2_gram23_rightRows.map Grid.ofRows
private theorem box27654_2_gram23_right_eq : splitChild? row27654Orientation.signs box27654_2_gram23_run0 0 0 1 7 (-90839895924028) true = box27654_2_gram23_right := by decide +kernel

private def box27654_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram23_left.bind (run row27654Orientation.signs 32 0xb750b540b0a950a9a095a0b4b094b974b98390539852b3529270954085baa09792539053a8b2b532b2819871b0713270b17097409540b17597539053b352b532a45173415341327043509540b287547150717341872121707310))).map Grid.toRows)
private def box27654_2_gram24_run0 : Option (Grid 12) := box27654_2_gram24_run0Rows.map Grid.ofRows
private theorem box27654_2_gram24_run0_eq : (box27654_2_gram23_left.bind (run row27654Orientation.signs 32 0xb750b540b0a950a9a095a0b4b094b974b98390539852b3529270954085baa09792539053a8b2b532b2819871b0713270b17097409540b17597539053b352b532a45173415341327043509540b287547150717341872121707310)) = box27654_2_gram24_run0 := by decide +kernel

private def box27654_2_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram24_run0.bind (run row27654Orientation.signs 13 0xb750b540b0a950a9a095a0b4b094b974b98390539852b3529270))).map Grid.toRows)
private def box27654_2_gram24_run32 : Option (Grid 12) := box27654_2_gram24_run32Rows.map Grid.ofRows
private theorem box27654_2_gram24_run32_eq : (box27654_2_gram24_run0.bind (run row27654Orientation.signs 13 0xb750b540b0a950a9a095a0b4b094b974b98390539852b3529270)) = box27654_2_gram24_run32 := by decide +kernel

private theorem box27654_2_gram24_run : box27654_2_gram23_left.bind (run row27654Orientation.signs 45 0xb750b540b0a950a9a095a0b4b094b974b98390539852b3529270954085baa09792539053a8b2b532b2819871b0713270b17097409540b17597539053b352b532a45173415341327043509540b287547150717341872121707310) = box27654_2_gram24_run32 :=
  run_from_eq row27654Orientation.signs 32 13 0xb750b540b0a950a9a095a0b4b094b974b98390539852b3529270954085baa09792539053a8b2b532b2819871b0713270b17097409540b17597539053b352b532a45173415341327043509540b287547150717341872121707310 box27654_2_gram24_run0_eq (box27654_2_gram24_run32_eq)

def box27654_2_gram24 : Tree 12 := .close 45 0xb750b540b0a950a9a095a0b4b094b974b98390539852b3529270954085baa09792539053a8b2b532b2819871b0713270b17097409540b17597539053b352b532a45173415341327043509540b287547150717341872121707310
private theorem box27654_2_gram24_checked : box27654_2_gram24.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram23_left = true :=
  Tree.checkToFrom_close_eq box27654_2_gram24_run (by decide +kernel)

private def box27654_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram23_right.bind (run row27654Orientation.signs 29 0x50a9a095a0b4b08484938073b0728432b28198714371872132707310a097917421747341427043504250974095404310b1745074547150714071))).map Grid.toRows)
private def box27654_2_gram25_run0 : Option (Grid 12) := box27654_2_gram25_run0Rows.map Grid.ofRows
private theorem box27654_2_gram25_run0_eq : (box27654_2_gram23_right.bind (run row27654Orientation.signs 29 0x50a9a095a0b4b08484938073b0728432b28198714371872132707310a097917421747341427043504250974095404310b1745074547150714071)) = box27654_2_gram25_run0 := by decide +kernel

private theorem box27654_2_gram25_run : box27654_2_gram23_right.bind (run row27654Orientation.signs 29 0x50a9a095a0b4b08484938073b0728432b28198714371872132707310a097917421747341427043504250974095404310b1745074547150714071) = box27654_2_gram25_run0 :=
  box27654_2_gram25_run0_eq

def box27654_2_gram25 : Tree 12 := .close 29 0x50a9a095a0b4b08484938073b0728432b28198714371872132707310a097917421747341427043504250974095404310b1745074547150714071
private theorem box27654_2_gram25_checked : box27654_2_gram25.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram23_right = true :=
  Tree.checkToFrom_close_eq box27654_2_gram25_run (by decide +kernel)

def box27654_2_gram23 : Tree 12 := .split 1 0xb170 1 7 (-90839895924028) box27654_2_gram24 box27654_2_gram25
private theorem box27654_2_gram23_checked : box27654_2_gram23.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram21_right = true :=
  Tree.checkToFrom_split_eq box27654_2_gram23_run box27654_2_gram23_left_eq box27654_2_gram23_right_eq box27654_2_gram24_checked box27654_2_gram25_checked

def box27654_2_gram21 : Tree 12 := .split 3 0x547150719741 0 7 (98503444083134) box27654_2_gram22 box27654_2_gram23
private theorem box27654_2_gram21_checked : box27654_2_gram21.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram20_left = true :=
  Tree.checkToFrom_split_eq box27654_2_gram21_run box27654_2_gram21_left_eq box27654_2_gram21_right_eq box27654_2_gram22_checked box27654_2_gram23_checked

private def box27654_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram20_right.bind (run row27654Orientation.signs 8 0xb974974097419140b174547140717351))).map Grid.toRows)
private def box27654_2_gram26_run0 : Option (Grid 12) := box27654_2_gram26_run0Rows.map Grid.ofRows
private theorem box27654_2_gram26_run0_eq : (box27654_2_gram20_right.bind (run row27654Orientation.signs 8 0xb974974097419140b174547140717351)) = box27654_2_gram26_run0 := by decide +kernel

private theorem box27654_2_gram26_run : box27654_2_gram20_right.bind (run row27654Orientation.signs 8 0xb974974097419140b174547140717351) = box27654_2_gram26_run0 :=
  box27654_2_gram26_run0_eq

private def box27654_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram26_run0 0 0 0 7 (98503444083134) false).map Grid.toRows)
private def box27654_2_gram26_left : Option (Grid 12) := box27654_2_gram26_leftRows.map Grid.ofRows
private theorem box27654_2_gram26_left_eq : splitChild? row27654Orientation.signs box27654_2_gram26_run0 0 0 0 7 (98503444083134) false = box27654_2_gram26_left := by decide +kernel

private def box27654_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram26_run0 0 0 0 7 (98503444083134) true).map Grid.toRows)
private def box27654_2_gram26_right : Option (Grid 12) := box27654_2_gram26_rightRows.map Grid.ofRows
private theorem box27654_2_gram26_right_eq : splitChild? row27654Orientation.signs box27654_2_gram26_run0 0 0 0 7 (98503444083134) true = box27654_2_gram26_right := by decide +kernel

private def box27654_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram26_left.bind (run row27654Orientation.signs 15 0xb983b372b2819870b170b940974021308720b074b0738073407132707310))).map Grid.toRows)
private def box27654_2_gram27_run0 : Option (Grid 12) := box27654_2_gram27_run0Rows.map Grid.ofRows
private theorem box27654_2_gram27_run0_eq : (box27654_2_gram26_left.bind (run row27654Orientation.signs 15 0xb983b372b2819870b170b940974021308720b074b0738073407132707310)) = box27654_2_gram27_run0 := by decide +kernel

private theorem box27654_2_gram27_run : box27654_2_gram26_left.bind (run row27654Orientation.signs 15 0xb983b372b2819870b170b940974021308720b074b0738073407132707310) = box27654_2_gram27_run0 :=
  box27654_2_gram27_run0_eq

def box27654_2_gram27 : Tree 12 := .close 15 0xb983b372b2819870b170b940974021308720b074b0738073407132707310
private theorem box27654_2_gram27_checked : box27654_2_gram27.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram26_left = true :=
  Tree.checkToFrom_close_eq box27654_2_gram27_run (by decide +kernel)

private def box27654_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram26_right.bind (run row27654Orientation.signs 24 0x80b7b084b072b28184909870b170b0a5a09584718721842180212170a097217442709740954042975074507140719270))).map Grid.toRows)
private def box27654_2_gram28_run0 : Option (Grid 12) := box27654_2_gram28_run0Rows.map Grid.ofRows
private theorem box27654_2_gram28_run0_eq : (box27654_2_gram26_right.bind (run row27654Orientation.signs 24 0x80b7b084b072b28184909870b170b0a5a09584718721842180212170a097217442709740954042975074507140719270)) = box27654_2_gram28_run0 := by decide +kernel

private theorem box27654_2_gram28_run : box27654_2_gram26_right.bind (run row27654Orientation.signs 24 0x80b7b084b072b28184909870b170b0a5a09584718721842180212170a097217442709740954042975074507140719270) = box27654_2_gram28_run0 :=
  box27654_2_gram28_run0_eq

def box27654_2_gram28 : Tree 12 := .close 24 0x80b7b084b072b28184909870b170b0a5a09584718721842180212170a097217442709740954042975074507140719270
private theorem box27654_2_gram28_checked : box27654_2_gram28.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram26_right = true :=
  Tree.checkToFrom_close_eq box27654_2_gram28_run (by decide +kernel)

def box27654_2_gram26 : Tree 12 := .split 8 0xb974974097419140b174547140717351 0 7 (98503444083134) box27654_2_gram27 box27654_2_gram28
private theorem box27654_2_gram26_checked : box27654_2_gram26.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram20_right = true :=
  Tree.checkToFrom_split_eq box27654_2_gram26_run box27654_2_gram26_left_eq box27654_2_gram26_right_eq box27654_2_gram27_checked box27654_2_gram28_checked

def box27654_2_gram20 : Tree 12 := .split 0 0x0 1 7 (-80113272209722) box27654_2_gram21 box27654_2_gram26
private theorem box27654_2_gram20_checked : box27654_2_gram20.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram18_right = true :=
  Tree.checkToFrom_split_eq box27654_2_gram20_run box27654_2_gram20_left_eq box27654_2_gram20_right_eq box27654_2_gram21_checked box27654_2_gram26_checked

def box27654_2_gram18 : Tree 12 := .split 1 0x5471 0 7 (86682027774670) box27654_2_gram19 box27654_2_gram20
private theorem box27654_2_gram18_checked : box27654_2_gram18.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram17_left = true :=
  Tree.checkToFrom_split_eq box27654_2_gram18_run box27654_2_gram18_left_eq box27654_2_gram18_right_eq box27654_2_gram19_checked box27654_2_gram20_checked

private def box27654_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram17_right.bind (run row27654Orientation.signs 2 0x51745471))).map Grid.toRows)
private def box27654_2_gram29_run0 : Option (Grid 12) := box27654_2_gram29_run0Rows.map Grid.ofRows
private theorem box27654_2_gram29_run0_eq : (box27654_2_gram17_right.bind (run row27654Orientation.signs 2 0x51745471)) = box27654_2_gram29_run0 := by decide +kernel

private theorem box27654_2_gram29_run : box27654_2_gram17_right.bind (run row27654Orientation.signs 2 0x51745471) = box27654_2_gram29_run0 :=
  box27654_2_gram29_run0_eq

def box27654_2_gram29 : Tree 12 := .close 2 0x51745471
private theorem box27654_2_gram29_checked : box27654_2_gram29.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram17_right = true :=
  Tree.checkToFrom_close_eq box27654_2_gram29_run (by decide +kernel)

def box27654_2_gram17 : Tree 12 := .split 0 0x0 1 7 (-58660024781110) box27654_2_gram18 box27654_2_gram29
private theorem box27654_2_gram17_checked : box27654_2_gram17.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram15_right = true :=
  Tree.checkToFrom_split_eq box27654_2_gram17_run box27654_2_gram17_left_eq box27654_2_gram17_right_eq box27654_2_gram18_checked box27654_2_gram29_checked

def box27654_2_gram15 : Tree 12 := .split 2 0x95415471 0 7 (63039195157742) box27654_2_gram16 box27654_2_gram17
private theorem box27654_2_gram15_checked : box27654_2_gram15.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box27654_2_gram15_run box27654_2_gram15_left_eq box27654_2_gram15_right_eq box27654_2_gram16_checked box27654_2_gram17_checked

def box27654_2_gram1 : Tree 12 := .split 1 0x8072 1 7 (-101566519638333) box27654_2_gram2 box27654_2_gram15
theorem box27654_2_gram1_checked : box27654_2_gram1.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27654_2_gram1_run box27654_2_gram1_left_eq box27654_2_gram1_right_eq box27654_2_gram2_checked box27654_2_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
