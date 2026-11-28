module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_8_gram137_run : box27686_8_gram123_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram123_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram123_right

private def box27686_8_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram123_right 0 0 1 7 (-135120817922786) false).map Grid.toRows)
private def box27686_8_gram137_left : Option (Grid 12) := box27686_8_gram137_leftRows.map Grid.ofRows
private theorem box27686_8_gram137_left_eq : splitChild? row27686Orientation.signs box27686_8_gram123_right 0 0 1 7 (-135120817922786) false = box27686_8_gram137_left := by decide +kernel

private def box27686_8_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram123_right 0 0 1 7 (-135120817922786) true).map Grid.toRows)
private def box27686_8_gram137_right : Option (Grid 12) := box27686_8_gram137_rightRows.map Grid.ofRows
private theorem box27686_8_gram137_right_eq : splitChild? row27686Orientation.signs box27686_8_gram123_right 0 0 1 7 (-135120817922786) true = box27686_8_gram137_right := by decide +kernel

private def box27686_8_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram137_left.bind (run row27686Orientation.signs 10 0x40314371954197404375a9745073547197417031))).map Grid.toRows)
private def box27686_8_gram138_run0 : Option (Grid 12) := box27686_8_gram138_run0Rows.map Grid.ofRows
private theorem box27686_8_gram138_run0_eq : (box27686_8_gram137_left.bind (run row27686Orientation.signs 10 0x40314371954197404375a9745073547197417031)) = box27686_8_gram138_run0 := by decide +kernel

private theorem box27686_8_gram138_run : box27686_8_gram137_left.bind (run row27686Orientation.signs 10 0x40314371954197404375a9745073547197417031) = box27686_8_gram138_run0 :=
  box27686_8_gram138_run0_eq

private def box27686_8_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram138_run0 0 0 1 10 (135120817922785) false).map Grid.toRows)
private def box27686_8_gram138_left : Option (Grid 12) := box27686_8_gram138_leftRows.map Grid.ofRows
private theorem box27686_8_gram138_left_eq : splitChild? row27686Orientation.signs box27686_8_gram138_run0 0 0 1 10 (135120817922785) false = box27686_8_gram138_left := by decide +kernel

private def box27686_8_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram138_run0 0 0 1 10 (135120817922785) true).map Grid.toRows)
private def box27686_8_gram138_right : Option (Grid 12) := box27686_8_gram138_rightRows.map Grid.ofRows
private theorem box27686_8_gram138_right_eq : splitChild? row27686Orientation.signs box27686_8_gram138_run0 0 0 1 10 (135120817922785) true = box27686_8_gram138_right := by decide +kernel

private def box27686_8_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram138_left.bind (run row27686Orientation.signs 5 0x87a3a341a041a471a051))).map Grid.toRows)
private def box27686_8_gram139_run0 : Option (Grid 12) := box27686_8_gram139_run0Rows.map Grid.ofRows
private theorem box27686_8_gram139_run0_eq : (box27686_8_gram138_left.bind (run row27686Orientation.signs 5 0x87a3a341a041a471a051)) = box27686_8_gram139_run0 := by decide +kernel

private theorem box27686_8_gram139_run : box27686_8_gram138_left.bind (run row27686Orientation.signs 5 0x87a3a341a041a471a051) = box27686_8_gram139_run0 :=
  box27686_8_gram139_run0_eq

private def box27686_8_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram139_run0 0 0 3 7 (613663746450) false).map Grid.toRows)
private def box27686_8_gram139_left : Option (Grid 12) := box27686_8_gram139_leftRows.map Grid.ofRows
private theorem box27686_8_gram139_left_eq : splitChild? row27686Orientation.signs box27686_8_gram139_run0 0 0 3 7 (613663746450) false = box27686_8_gram139_left := by decide +kernel

private def box27686_8_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram139_run0 0 0 3 7 (613663746450) true).map Grid.toRows)
private def box27686_8_gram139_right : Option (Grid 12) := box27686_8_gram139_rightRows.map Grid.ofRows
private theorem box27686_8_gram139_right_eq : splitChild? row27686Orientation.signs box27686_8_gram139_run0 0 0 3 7 (613663746450) true = box27686_8_gram139_right := by decide +kernel

private def box27686_8_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram139_left.bind (run row27686Orientation.signs 20 0x73a88793a341a4909870a94087a38793a98390738073a3419870974087a380a39073a37143717031))).map Grid.toRows)
private def box27686_8_gram140_run0 : Option (Grid 12) := box27686_8_gram140_run0Rows.map Grid.ofRows
private theorem box27686_8_gram140_run0_eq : (box27686_8_gram139_left.bind (run row27686Orientation.signs 20 0x73a88793a341a4909870a94087a38793a98390738073a3419870974087a380a39073a37143717031)) = box27686_8_gram140_run0 := by decide +kernel

private theorem box27686_8_gram140_run : box27686_8_gram139_left.bind (run row27686Orientation.signs 20 0x73a88793a341a4909870a94087a38793a98390738073a3419870974087a380a39073a37143717031) = box27686_8_gram140_run0 :=
  box27686_8_gram140_run0_eq

def box27686_8_gram140 : Tree 12 := .close 20 0x73a88793a341a4909870a94087a38793a98390738073a3419870974087a380a39073a37143717031
private theorem box27686_8_gram140_checked : box27686_8_gram140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram139_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram140_run (by decide +kernel)

private def box27686_8_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram139_right.bind (run row27686Orientation.signs 21 0xa094a983a073a341a490a983a341a4909870a9408793a983907380739870974087a390738073a3717031))).map Grid.toRows)
private def box27686_8_gram141_run0 : Option (Grid 12) := box27686_8_gram141_run0Rows.map Grid.ofRows
private theorem box27686_8_gram141_run0_eq : (box27686_8_gram139_right.bind (run row27686Orientation.signs 21 0xa094a983a073a341a490a983a341a4909870a9408793a983907380739870974087a390738073a3717031)) = box27686_8_gram141_run0 := by decide +kernel

private theorem box27686_8_gram141_run : box27686_8_gram139_right.bind (run row27686Orientation.signs 21 0xa094a983a073a341a490a983a341a4909870a9408793a983907380739870974087a390738073a3717031) = box27686_8_gram141_run0 :=
  box27686_8_gram141_run0_eq

def box27686_8_gram141 : Tree 12 := .close 21 0xa094a983a073a341a490a983a341a4909870a9408793a983907380739870974087a390738073a3717031
private theorem box27686_8_gram141_checked : box27686_8_gram141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram139_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram141_run (by decide +kernel)

def box27686_8_gram139 : Tree 12 := .split 5 0x87a3a341a041a471a051 3 7 (613663746450) box27686_8_gram140 box27686_8_gram141
private theorem box27686_8_gram139_checked : box27686_8_gram139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram138_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram139_run box27686_8_gram139_left_eq box27686_8_gram139_right_eq box27686_8_gram140_checked box27686_8_gram141_checked

private def box27686_8_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram138_right.bind (run row27686Orientation.signs 8 0x80a3a341a04187a375a1a471a351a051))).map Grid.toRows)
private def box27686_8_gram142_run0 : Option (Grid 12) := box27686_8_gram142_run0Rows.map Grid.ofRows
private theorem box27686_8_gram142_run0_eq : (box27686_8_gram138_right.bind (run row27686Orientation.signs 8 0x80a3a341a04187a375a1a471a351a051)) = box27686_8_gram142_run0 := by decide +kernel

private theorem box27686_8_gram142_run : box27686_8_gram138_right.bind (run row27686Orientation.signs 8 0x80a3a341a04187a375a1a471a351a051) = box27686_8_gram142_run0 :=
  box27686_8_gram142_run0_eq

private def box27686_8_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram142_run0 0 0 3 7 (613663746450) false).map Grid.toRows)
private def box27686_8_gram142_left : Option (Grid 12) := box27686_8_gram142_leftRows.map Grid.ofRows
private theorem box27686_8_gram142_left_eq : splitChild? row27686Orientation.signs box27686_8_gram142_run0 0 0 3 7 (613663746450) false = box27686_8_gram142_left := by decide +kernel

private def box27686_8_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram142_run0 0 0 3 7 (613663746450) true).map Grid.toRows)
private def box27686_8_gram142_right : Option (Grid 12) := box27686_8_gram142_rightRows.map Grid.ofRows
private theorem box27686_8_gram142_right_eq : splitChild? row27686Orientation.signs box27686_8_gram142_run0 0 0 3 7 (613663746450) true = box27686_8_gram142_right := by decide +kernel

private def box27686_8_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram142_left.bind (run row27686Orientation.signs 8 0x87939870974087a38793907370319870))).map Grid.toRows)
private def box27686_8_gram143_run0 : Option (Grid 12) := box27686_8_gram143_run0Rows.map Grid.ofRows
private theorem box27686_8_gram143_run0_eq : (box27686_8_gram142_left.bind (run row27686Orientation.signs 8 0x87939870974087a38793907370319870)) = box27686_8_gram143_run0 := by decide +kernel

private theorem box27686_8_gram143_run : box27686_8_gram142_left.bind (run row27686Orientation.signs 8 0x87939870974087a38793907370319870) = box27686_8_gram143_run0 :=
  box27686_8_gram143_run0_eq

private def box27686_8_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram143_run0 0 0 1 7 (-146842405722274) false).map Grid.toRows)
private def box27686_8_gram143_left : Option (Grid 12) := box27686_8_gram143_leftRows.map Grid.ofRows
private theorem box27686_8_gram143_left_eq : splitChild? row27686Orientation.signs box27686_8_gram143_run0 0 0 1 7 (-146842405722274) false = box27686_8_gram143_left := by decide +kernel

private def box27686_8_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram143_run0 0 0 1 7 (-146842405722274) true).map Grid.toRows)
private def box27686_8_gram143_right : Option (Grid 12) := box27686_8_gram143_rightRows.map Grid.ofRows
private theorem box27686_8_gram143_right_eq : splitChild? row27686Orientation.signs box27686_8_gram143_run0 0 0 1 7 (-146842405722274) true = box27686_8_gram143_right := by decide +kernel

private def box27686_8_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram143_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531))).map Grid.toRows)
private def box27686_8_gram144_run0 : Option (Grid 12) := box27686_8_gram144_run0Rows.map Grid.ofRows
private theorem box27686_8_gram144_run0_eq : (box27686_8_gram143_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531)) = box27686_8_gram144_run0 := by decide +kernel

private theorem box27686_8_gram144_run : box27686_8_gram143_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531) = box27686_8_gram144_run0 :=
  box27686_8_gram144_run0_eq

def box27686_8_gram144 : Tree 12 := .close 5 0x73a8a37575a153717531
private theorem box27686_8_gram144_checked : box27686_8_gram144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram143_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram144_run (by decide +kernel)

private def box27686_8_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram143_right.bind (run row27686Orientation.signs 19 0xa094a0848493a983987390738073a3714371703173a887a38793987097408073a471a3717031))).map Grid.toRows)
private def box27686_8_gram145_run0 : Option (Grid 12) := box27686_8_gram145_run0Rows.map Grid.ofRows
private theorem box27686_8_gram145_run0_eq : (box27686_8_gram143_right.bind (run row27686Orientation.signs 19 0xa094a0848493a983987390738073a3714371703173a887a38793987097408073a471a3717031)) = box27686_8_gram145_run0 := by decide +kernel

private theorem box27686_8_gram145_run : box27686_8_gram143_right.bind (run row27686Orientation.signs 19 0xa094a0848493a983987390738073a3714371703173a887a38793987097408073a471a3717031) = box27686_8_gram145_run0 :=
  box27686_8_gram145_run0_eq

def box27686_8_gram145 : Tree 12 := .close 19 0xa094a0848493a983987390738073a3714371703173a887a38793987097408073a471a3717031
private theorem box27686_8_gram145_checked : box27686_8_gram145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram143_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram145_run (by decide +kernel)

def box27686_8_gram143 : Tree 12 := .split 8 0x87939870974087a38793907370319870 1 7 (-146842405722274) box27686_8_gram144 box27686_8_gram145
private theorem box27686_8_gram143_checked : box27686_8_gram143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram142_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram143_run box27686_8_gram143_left_eq box27686_8_gram143_right_eq box27686_8_gram144_checked box27686_8_gram145_checked

private def box27686_8_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram142_right.bind (run row27686Orientation.signs 32 0xa094a983a073907398537031a37085b995b873a885a7a387a37587a375a39873b5738573b7a8b398a38787a38793b7839873a341a490987087a38793a9839573a07390738073a35198709740a37587a38793907380735371753170319870))).map Grid.toRows)
private def box27686_8_gram146_run0 : Option (Grid 12) := box27686_8_gram146_run0Rows.map Grid.ofRows
private theorem box27686_8_gram146_run0_eq : (box27686_8_gram142_right.bind (run row27686Orientation.signs 32 0xa094a983a073907398537031a37085b995b873a885a7a387a37587a375a39873b5738573b7a8b398a38787a38793b7839873a341a490987087a38793a9839573a07390738073a35198709740a37587a38793907380735371753170319870)) = box27686_8_gram146_run0 := by decide +kernel

private def box27686_8_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram146_run0.bind (run row27686Orientation.signs 15 0xa094a983a073907398537031a37085b995b873a885a7a387a37587a375a3))).map Grid.toRows)
private def box27686_8_gram146_run32 : Option (Grid 12) := box27686_8_gram146_run32Rows.map Grid.ofRows
private theorem box27686_8_gram146_run32_eq : (box27686_8_gram146_run0.bind (run row27686Orientation.signs 15 0xa094a983a073907398537031a37085b995b873a885a7a387a37587a375a3)) = box27686_8_gram146_run32 := by decide +kernel

private theorem box27686_8_gram146_run : box27686_8_gram142_right.bind (run row27686Orientation.signs 47 0xa094a983a073907398537031a37085b995b873a885a7a387a37587a375a39873b5738573b7a8b398a38787a38793b7839873a341a490987087a38793a9839573a07390738073a35198709740a37587a38793907380735371753170319870) = box27686_8_gram146_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xa094a983a073907398537031a37085b995b873a885a7a387a37587a375a39873b5738573b7a8b398a38787a38793b7839873a341a490987087a38793a9839573a07390738073a35198709740a37587a38793907380735371753170319870 box27686_8_gram146_run0_eq (box27686_8_gram146_run32_eq)

def box27686_8_gram146 : Tree 12 := .close 47 0xa094a983a073907398537031a37085b995b873a885a7a387a37587a375a39873b5738573b7a8b398a38787a38793b7839873a341a490987087a38793a9839573a07390738073a35198709740a37587a38793907380735371753170319870
private theorem box27686_8_gram146_checked : box27686_8_gram146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram142_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram146_run (by decide +kernel)

def box27686_8_gram142 : Tree 12 := .split 8 0x80a3a341a04187a375a1a471a351a051 3 7 (613663746450) box27686_8_gram143 box27686_8_gram146
private theorem box27686_8_gram142_checked : box27686_8_gram142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram138_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram142_run box27686_8_gram142_left_eq box27686_8_gram142_right_eq box27686_8_gram143_checked box27686_8_gram146_checked

def box27686_8_gram138 : Tree 12 := .split 10 0x40314371954197404375a9745073547197417031 1 10 (135120817922785) box27686_8_gram139 box27686_8_gram142
private theorem box27686_8_gram138_checked : box27686_8_gram138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram137_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram138_run box27686_8_gram138_left_eq box27686_8_gram138_right_eq box27686_8_gram139_checked box27686_8_gram142_checked

private def box27686_8_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram137_right.bind (run row27686Orientation.signs 7 0x9740a94197419541403143717031))).map Grid.toRows)
private def box27686_8_gram147_run0 : Option (Grid 12) := box27686_8_gram147_run0Rows.map Grid.ofRows
private theorem box27686_8_gram147_run0_eq : (box27686_8_gram137_right.bind (run row27686Orientation.signs 7 0x9740a94197419541403143717031)) = box27686_8_gram147_run0 := by decide +kernel

private theorem box27686_8_gram147_run : box27686_8_gram137_right.bind (run row27686Orientation.signs 7 0x9740a94197419541403143717031) = box27686_8_gram147_run0 :=
  box27686_8_gram147_run0_eq

private def box27686_8_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram147_run0 0 0 1 10 (135120817922785) false).map Grid.toRows)
private def box27686_8_gram147_left : Option (Grid 12) := box27686_8_gram147_leftRows.map Grid.ofRows
private theorem box27686_8_gram147_left_eq : splitChild? row27686Orientation.signs box27686_8_gram147_run0 0 0 1 10 (135120817922785) false = box27686_8_gram147_left := by decide +kernel

private def box27686_8_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram147_run0 0 0 1 10 (135120817922785) true).map Grid.toRows)
private def box27686_8_gram147_right : Option (Grid 12) := box27686_8_gram147_rightRows.map Grid.ofRows
private theorem box27686_8_gram147_right_eq : splitChild? row27686Orientation.signs box27686_8_gram147_run0 0 0 1 10 (135120817922785) true = box27686_8_gram147_right := by decide +kernel

private def box27686_8_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram147_left.bind (run row27686Orientation.signs 6 0xa051a341a041504154a1a471))).map Grid.toRows)
private def box27686_8_gram148_run0 : Option (Grid 12) := box27686_8_gram148_run0Rows.map Grid.ofRows
private theorem box27686_8_gram148_run0_eq : (box27686_8_gram147_left.bind (run row27686Orientation.signs 6 0xa051a341a041504154a1a471)) = box27686_8_gram148_run0 := by decide +kernel

private theorem box27686_8_gram148_run : box27686_8_gram147_left.bind (run row27686Orientation.signs 6 0xa051a341a041504154a1a471) = box27686_8_gram148_run0 :=
  box27686_8_gram148_run0_eq

private def box27686_8_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram148_run0 0 0 3 7 (613663746450) false).map Grid.toRows)
private def box27686_8_gram148_left : Option (Grid 12) := box27686_8_gram148_leftRows.map Grid.ofRows
private theorem box27686_8_gram148_left_eq : splitChild? row27686Orientation.signs box27686_8_gram148_run0 0 0 3 7 (613663746450) false = box27686_8_gram148_left := by decide +kernel

private def box27686_8_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram148_run0 0 0 3 7 (613663746450) true).map Grid.toRows)
private def box27686_8_gram148_right : Option (Grid 12) := box27686_8_gram148_rightRows.map Grid.ofRows
private theorem box27686_8_gram148_right_eq : splitChild? row27686Orientation.signs box27686_8_gram148_run0 0 0 3 7 (613663746450) true = box27686_8_gram148_right := by decide +kernel

private def box27686_8_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram148_left.bind (run row27686Orientation.signs 32 0x73a88793a341a4909840a9839073807380918471a341a4909840974084a787a387938493a983a341a490a940984084a787a387938493a98391739073807380919871a341a04140319740914087a39143a37143717031))).map Grid.toRows)
private def box27686_8_gram149_run0 : Option (Grid 12) := box27686_8_gram149_run0Rows.map Grid.ofRows
private theorem box27686_8_gram149_run0_eq : (box27686_8_gram148_left.bind (run row27686Orientation.signs 32 0x73a88793a341a4909840a9839073807380918471a341a4909840974084a787a387938493a983a341a490a940984084a787a387938493a98391739073807380919871a341a04140319740914087a39143a37143717031)) = box27686_8_gram149_run0 := by decide +kernel

private def box27686_8_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram149_run0.bind (run row27686Orientation.signs 11 0x73a88793a341a4909840a9839073807380918471a341))).map Grid.toRows)
private def box27686_8_gram149_run32 : Option (Grid 12) := box27686_8_gram149_run32Rows.map Grid.ofRows
private theorem box27686_8_gram149_run32_eq : (box27686_8_gram149_run0.bind (run row27686Orientation.signs 11 0x73a88793a341a4909840a9839073807380918471a341)) = box27686_8_gram149_run32 := by decide +kernel

private theorem box27686_8_gram149_run : box27686_8_gram148_left.bind (run row27686Orientation.signs 43 0x73a88793a341a4909840a9839073807380918471a341a4909840974084a787a387938493a983a341a490a940984084a787a387938493a98391739073807380919871a341a04140319740914087a39143a37143717031) = box27686_8_gram149_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x73a88793a341a4909840a9839073807380918471a341a4909840974084a787a387938493a983a341a490a940984084a787a387938493a98391739073807380919871a341a04140319740914087a39143a37143717031 box27686_8_gram149_run0_eq (box27686_8_gram149_run32_eq)

def box27686_8_gram149 : Tree 12 := .close 43 0x73a88793a341a4909840a9839073807380918471a341a4909840974084a787a387938493a983a341a490a940984084a787a387938493a98391739073807380919871a341a04140319740914087a39143a37143717031
private theorem box27686_8_gram149_checked : box27686_8_gram149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram148_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram149_run (by decide +kernel)

private def box27686_8_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram148_right.bind (run row27686Orientation.signs 32 0x73a88793a341a4909840974084a787a387938493a983a341a490984084a787938493a983a490a940984084a787938493a983984084a787938493907380739871974087a39173a3717031))).map Grid.toRows)
private def box27686_8_gram150_run0 : Option (Grid 12) := box27686_8_gram150_run0Rows.map Grid.ofRows
private theorem box27686_8_gram150_run0_eq : (box27686_8_gram148_right.bind (run row27686Orientation.signs 32 0x73a88793a341a4909840974084a787a387938493a983a341a490984084a787938493a983a490a940984084a787938493a983984084a787938493907380739871974087a39173a3717031)) = box27686_8_gram150_run0 := by decide +kernel

private def box27686_8_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram150_run0.bind (run row27686Orientation.signs 5 0x73a88793a341a4909840))).map Grid.toRows)
private def box27686_8_gram150_run32 : Option (Grid 12) := box27686_8_gram150_run32Rows.map Grid.ofRows
private theorem box27686_8_gram150_run32_eq : (box27686_8_gram150_run0.bind (run row27686Orientation.signs 5 0x73a88793a341a4909840)) = box27686_8_gram150_run32 := by decide +kernel

private theorem box27686_8_gram150_run : box27686_8_gram148_right.bind (run row27686Orientation.signs 37 0x73a88793a341a4909840974084a787a387938493a983a341a490984084a787938493a983a490a940984084a787938493a983984084a787938493907380739871974087a39173a3717031) = box27686_8_gram150_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x73a88793a341a4909840974084a787a387938493a983a341a490984084a787938493a983a490a940984084a787938493a983984084a787938493907380739871974087a39173a3717031 box27686_8_gram150_run0_eq (box27686_8_gram150_run32_eq)

def box27686_8_gram150 : Tree 12 := .close 37 0x73a88793a341a4909840974084a787a387938493a983a341a490984084a787938493a983a490a940984084a787938493a983984084a787938493907380739871974087a39173a3717031
private theorem box27686_8_gram150_checked : box27686_8_gram150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram148_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram150_run (by decide +kernel)

def box27686_8_gram148 : Tree 12 := .split 6 0xa051a341a041504154a1a471 3 7 (613663746450) box27686_8_gram149 box27686_8_gram150
private theorem box27686_8_gram148_checked : box27686_8_gram148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram147_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram148_run box27686_8_gram148_left_eq box27686_8_gram148_right_eq box27686_8_gram149_checked box27686_8_gram150_checked

private def box27686_8_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram147_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471))).map Grid.toRows)
private def box27686_8_gram151_run0 : Option (Grid 12) := box27686_8_gram151_run0Rows.map Grid.ofRows
private theorem box27686_8_gram151_run0_eq : (box27686_8_gram147_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471)) = box27686_8_gram151_run0 := by decide +kernel

private theorem box27686_8_gram151_run : box27686_8_gram147_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471) = box27686_8_gram151_run0 :=
  box27686_8_gram151_run0_eq

private def box27686_8_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram151_run0 0 0 3 7 (613663746450) false).map Grid.toRows)
private def box27686_8_gram151_left : Option (Grid 12) := box27686_8_gram151_leftRows.map Grid.ofRows
private theorem box27686_8_gram151_left_eq : splitChild? row27686Orientation.signs box27686_8_gram151_run0 0 0 3 7 (613663746450) false = box27686_8_gram151_left := by decide +kernel

private def box27686_8_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram151_run0 0 0 3 7 (613663746450) true).map Grid.toRows)
private def box27686_8_gram151_right : Option (Grid 12) := box27686_8_gram151_rightRows.map Grid.ofRows
private theorem box27686_8_gram151_right_eq : splitChild? row27686Orientation.signs box27686_8_gram151_run0 0 0 3 7 (613663746450) true = box27686_8_gram151_right := by decide +kernel

private def box27686_8_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram151_left.bind (run row27686Orientation.signs 12 0x8073847184a78793849398714031974087a3914343717031))).map Grid.toRows)
private def box27686_8_gram152_run0 : Option (Grid 12) := box27686_8_gram152_run0Rows.map Grid.ofRows
private theorem box27686_8_gram152_run0_eq : (box27686_8_gram151_left.bind (run row27686Orientation.signs 12 0x8073847184a78793849398714031974087a3914343717031)) = box27686_8_gram152_run0 := by decide +kernel

private theorem box27686_8_gram152_run : box27686_8_gram151_left.bind (run row27686Orientation.signs 12 0x8073847184a78793849398714031974087a3914343717031) = box27686_8_gram152_run0 :=
  box27686_8_gram152_run0_eq

private def box27686_8_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram152_run0 0 0 1 7 (-123399230123299) false).map Grid.toRows)
private def box27686_8_gram152_left : Option (Grid 12) := box27686_8_gram152_leftRows.map Grid.ofRows
private theorem box27686_8_gram152_left_eq : splitChild? row27686Orientation.signs box27686_8_gram152_run0 0 0 1 7 (-123399230123299) false = box27686_8_gram152_left := by decide +kernel

private def box27686_8_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram152_run0 0 0 1 7 (-123399230123299) true).map Grid.toRows)
private def box27686_8_gram152_right : Option (Grid 12) := box27686_8_gram152_rightRows.map Grid.ofRows
private theorem box27686_8_gram152_right_eq : splitChild? row27686Orientation.signs box27686_8_gram152_run0 0 0 1 7 (-123399230123299) true = box27686_8_gram152_right := by decide +kernel

private def box27686_8_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram152_left.bind (run row27686Orientation.signs 32 0x32b5b385b265b573857352738753b253753253713270b74085b9b3a9b0a995b873a8b098a38752b685a487a3b2a38793b093ba83a983b7839873b57395738573a273907380738091a3717031a490a9409740b3a9b7a873a8b398a38787938493a983b783987352739173907385715471a04140313270a9409840974087a387938493a073907375a1a471a371437170319840))).map Grid.toRows)
private def box27686_8_gram153_run0 : Option (Grid 12) := box27686_8_gram153_run0Rows.map Grid.ofRows
private theorem box27686_8_gram153_run0_eq : (box27686_8_gram152_left.bind (run row27686Orientation.signs 32 0x32b5b385b265b573857352738753b253753253713270b74085b9b3a9b0a995b873a8b098a38752b685a487a3b2a38793b093ba83a983b7839873b57395738573a273907380738091a3717031a490a9409740b3a9b7a873a8b398a38787938493a983b783987352739173907385715471a04140313270a9409840974087a387938493a073907375a1a471a371437170319840)) = box27686_8_gram153_run0 := by decide +kernel

private def box27686_8_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram153_run0.bind (run row27686Orientation.signs 32 0x32b5b385b265b573857352738753b253753253713270b74085b9b3a9b0a995b873a8b098a38752b685a487a3b2a38793b093ba83a983b7839873b57395738573a273907380738091a3717031a490a9409740))).map Grid.toRows)
private def box27686_8_gram153_run32 : Option (Grid 12) := box27686_8_gram153_run32Rows.map Grid.ofRows
private theorem box27686_8_gram153_run32_eq : (box27686_8_gram153_run0.bind (run row27686Orientation.signs 32 0x32b5b385b265b573857352738753b253753253713270b74085b9b3a9b0a995b873a8b098a38752b685a487a3b2a38793b093ba83a983b7839873b57395738573a273907380738091a3717031a490a9409740)) = box27686_8_gram153_run32 := by decide +kernel

private def box27686_8_gram153_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram153_run32.bind (run row27686Orientation.signs 9 0x32b5b385b265b573857352738753b2537532))).map Grid.toRows)
private def box27686_8_gram153_run64 : Option (Grid 12) := box27686_8_gram153_run64Rows.map Grid.ofRows
private theorem box27686_8_gram153_run64_eq : (box27686_8_gram153_run32.bind (run row27686Orientation.signs 9 0x32b5b385b265b573857352738753b2537532)) = box27686_8_gram153_run64 := by decide +kernel

private theorem box27686_8_gram153_run : box27686_8_gram152_left.bind (run row27686Orientation.signs 73 0x32b5b385b265b573857352738753b253753253713270b74085b9b3a9b0a995b873a8b098a38752b685a487a3b2a38793b093ba83a983b7839873b57395738573a273907380738091a3717031a490a9409740b3a9b7a873a8b398a38787938493a983b783987352739173907385715471a04140313270a9409840974087a387938493a073907375a1a471a371437170319840) = box27686_8_gram153_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x32b5b385b265b573857352738753b253753253713270b74085b9b3a9b0a995b873a8b098a38752b685a487a3b2a38793b093ba83a983b7839873b57395738573a273907380738091a3717031a490a9409740b3a9b7a873a8b398a38787938493a983b783987352739173907385715471a04140313270a9409840974087a387938493a073907375a1a471a371437170319840 box27686_8_gram153_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x32b5b385b265b573857352738753b253753253713270b74085b9b3a9b0a995b873a8b098a38752b685a487a3b2a38793b093ba83a983b7839873b57395738573a273907380738091a3717031a490a9409740 box27686_8_gram153_run32_eq (box27686_8_gram153_run64_eq))

def box27686_8_gram153 : Tree 12 := .close 73 0x32b5b385b265b573857352738753b253753253713270b74085b9b3a9b0a995b873a8b098a38752b685a487a3b2a38793b093ba83a983b7839873b57395738573a273907380738091a3717031a490a9409740b3a9b7a873a8b398a38787938493a983b783987352739173907385715471a04140313270a9409840974087a387938493a073907375a1a471a371437170319840
private theorem box27686_8_gram153_checked : box27686_8_gram153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram152_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram153_run (by decide +kernel)

private def box27686_8_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram152_right.bind (run row27686Orientation.signs 31 0x52b6b265b573b273b781b7a8ba81b398b1988793b19398735273917381739740b39887939873403132709840974084a787a387938493a371437170319840))).map Grid.toRows)
private def box27686_8_gram154_run0 : Option (Grid 12) := box27686_8_gram154_run0Rows.map Grid.ofRows
private theorem box27686_8_gram154_run0_eq : (box27686_8_gram152_right.bind (run row27686Orientation.signs 31 0x52b6b265b573b273b781b7a8ba81b398b1988793b19398735273917381739740b39887939873403132709840974084a787a387938493a371437170319840)) = box27686_8_gram154_run0 := by decide +kernel

private theorem box27686_8_gram154_run : box27686_8_gram152_right.bind (run row27686Orientation.signs 31 0x52b6b265b573b273b781b7a8ba81b398b1988793b19398735273917381739740b39887939873403132709840974084a787a387938493a371437170319840) = box27686_8_gram154_run0 :=
  box27686_8_gram154_run0_eq

def box27686_8_gram154 : Tree 12 := .close 31 0x52b6b265b573b273b781b7a8ba81b398b1988793b19398735273917381739740b39887939873403132709840974084a787a387938493a371437170319840
private theorem box27686_8_gram154_checked : box27686_8_gram154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram152_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram154_run (by decide +kernel)

def box27686_8_gram152 : Tree 12 := .split 12 0x8073847184a78793849398714031974087a3914343717031 1 7 (-123399230123299) box27686_8_gram153 box27686_8_gram154
private theorem box27686_8_gram152_checked : box27686_8_gram152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram151_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram152_run box27686_8_gram152_left_eq box27686_8_gram152_right_eq box27686_8_gram153_checked box27686_8_gram154_checked

private def box27686_8_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram151_right.bind (run row27686Orientation.signs 11 0x8793984084a78793849380739871974087a391737031))).map Grid.toRows)
private def box27686_8_gram155_run0 : Option (Grid 12) := box27686_8_gram155_run0Rows.map Grid.ofRows
private theorem box27686_8_gram155_run0_eq : (box27686_8_gram151_right.bind (run row27686Orientation.signs 11 0x8793984084a78793849380739871974087a391737031)) = box27686_8_gram155_run0 := by decide +kernel

private theorem box27686_8_gram155_run : box27686_8_gram151_right.bind (run row27686Orientation.signs 11 0x8793984084a78793849380739871974087a391737031) = box27686_8_gram155_run0 :=
  box27686_8_gram155_run0_eq

private def box27686_8_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram155_run0 0 0 1 7 (-123399230123299) false).map Grid.toRows)
private def box27686_8_gram155_left : Option (Grid 12) := box27686_8_gram155_leftRows.map Grid.ofRows
private theorem box27686_8_gram155_left_eq : splitChild? row27686Orientation.signs box27686_8_gram155_run0 0 0 1 7 (-123399230123299) false = box27686_8_gram155_left := by decide +kernel

private def box27686_8_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram155_run0 0 0 1 7 (-123399230123299) true).map Grid.toRows)
private def box27686_8_gram155_right : Option (Grid 12) := box27686_8_gram155_rightRows.map Grid.ofRows
private theorem box27686_8_gram155_right_eq : splitChild? row27686Orientation.signs box27686_8_gram155_run0 0 0 1 7 (-123399230123299) true = box27686_8_gram155_right := by decide +kernel

private def box27686_8_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram155_left.bind (run row27686Orientation.signs 32 0xa9839853a94085b995b8a38785a487939873b57395738573a0519740b7a8b39884a787938493b78398739073547140319840974084a787a38493507375a18571a471a3715371437175317031))).map Grid.toRows)
private def box27686_8_gram156_run0 : Option (Grid 12) := box27686_8_gram156_run0Rows.map Grid.ofRows
private theorem box27686_8_gram156_run0_eq : (box27686_8_gram155_left.bind (run row27686Orientation.signs 32 0xa9839853a94085b995b8a38785a487939873b57395738573a0519740b7a8b39884a787938493b78398739073547140319840974084a787a38493507375a18571a471a3715371437175317031)) = box27686_8_gram156_run0 := by decide +kernel

private def box27686_8_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram156_run0.bind (run row27686Orientation.signs 6 0xa9839853a94085b995b8a387))).map Grid.toRows)
private def box27686_8_gram156_run32 : Option (Grid 12) := box27686_8_gram156_run32Rows.map Grid.ofRows
private theorem box27686_8_gram156_run32_eq : (box27686_8_gram156_run0.bind (run row27686Orientation.signs 6 0xa9839853a94085b995b8a387)) = box27686_8_gram156_run32 := by decide +kernel

private theorem box27686_8_gram156_run : box27686_8_gram155_left.bind (run row27686Orientation.signs 38 0xa9839853a94085b995b8a38785a487939873b57395738573a0519740b7a8b39884a787938493b78398739073547140319840974084a787a38493507375a18571a471a3715371437175317031) = box27686_8_gram156_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xa9839853a94085b995b8a38785a487939873b57395738573a0519740b7a8b39884a787938493b78398739073547140319840974084a787a38493507375a18571a471a3715371437175317031 box27686_8_gram156_run0_eq (box27686_8_gram156_run32_eq)

def box27686_8_gram156 : Tree 12 := .close 38 0xa9839853a94085b995b8a38785a487939873b57395738573a0519740b7a8b39884a787938493b78398739073547140319840974084a787a38493507375a18571a471a3715371437175317031
private theorem box27686_8_gram156_checked : box27686_8_gram156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram155_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram156_run (by decide +kernel)

private def box27686_8_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram155_right.bind (run row27686Orientation.signs 32 0xa152a25152b6b2a3b573b762ba32b732b3a9b265b2a3b783b573a940b3a9b7a8b398b78398739073a0515031a9409740b3988793a9839873a2735273217390735371403132709840974087a38493a07375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_8_gram157_run0 : Option (Grid 12) := box27686_8_gram157_run0Rows.map Grid.ofRows
private theorem box27686_8_gram157_run0_eq : (box27686_8_gram155_right.bind (run row27686Orientation.signs 32 0xa152a25152b6b2a3b573b762ba32b732b3a9b265b2a3b783b573a940b3a9b7a8b398b78398739073a0515031a9409740b3988793a9839873a2735273217390735371403132709840974087a38493a07375a1a4718471a37143717031)) = box27686_8_gram157_run0 := by decide +kernel

private def box27686_8_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram157_run0.bind (run row27686Orientation.signs 14 0xa152a25152b6b2a3b573b762ba32b732b3a9b265b2a3b783b573a940))).map Grid.toRows)
private def box27686_8_gram157_run32 : Option (Grid 12) := box27686_8_gram157_run32Rows.map Grid.ofRows
private theorem box27686_8_gram157_run32_eq : (box27686_8_gram157_run0.bind (run row27686Orientation.signs 14 0xa152a25152b6b2a3b573b762ba32b732b3a9b265b2a3b783b573a940)) = box27686_8_gram157_run32 := by decide +kernel

private theorem box27686_8_gram157_run : box27686_8_gram155_right.bind (run row27686Orientation.signs 46 0xa152a25152b6b2a3b573b762ba32b732b3a9b265b2a3b783b573a940b3a9b7a8b398b78398739073a0515031a9409740b3988793a9839873a2735273217390735371403132709840974087a38493a07375a1a4718471a37143717031) = box27686_8_gram157_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0xa152a25152b6b2a3b573b762ba32b732b3a9b265b2a3b783b573a940b3a9b7a8b398b78398739073a0515031a9409740b3988793a9839873a2735273217390735371403132709840974087a38493a07375a1a4718471a37143717031 box27686_8_gram157_run0_eq (box27686_8_gram157_run32_eq)

def box27686_8_gram157 : Tree 12 := .close 46 0xa152a25152b6b2a3b573b762ba32b732b3a9b265b2a3b783b573a940b3a9b7a8b398b78398739073a0515031a9409740b3988793a9839873a2735273217390735371403132709840974087a38493a07375a1a4718471a37143717031
private theorem box27686_8_gram157_checked : box27686_8_gram157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram155_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram157_run (by decide +kernel)

def box27686_8_gram155 : Tree 12 := .split 11 0x8793984084a78793849380739871974087a391737031 1 7 (-123399230123299) box27686_8_gram156 box27686_8_gram157
private theorem box27686_8_gram155_checked : box27686_8_gram155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram151_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram155_run box27686_8_gram155_left_eq box27686_8_gram155_right_eq box27686_8_gram156_checked box27686_8_gram157_checked

def box27686_8_gram151 : Tree 12 := .split 5 0xa051a341507375a1a471 3 7 (613663746450) box27686_8_gram152 box27686_8_gram155
private theorem box27686_8_gram151_checked : box27686_8_gram151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram147_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram151_run box27686_8_gram151_left_eq box27686_8_gram151_right_eq box27686_8_gram152_checked box27686_8_gram155_checked

def box27686_8_gram147 : Tree 12 := .split 7 0x9740a94197419541403143717031 1 10 (135120817922785) box27686_8_gram148 box27686_8_gram151
private theorem box27686_8_gram147_checked : box27686_8_gram147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram137_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram147_run box27686_8_gram147_left_eq box27686_8_gram147_right_eq box27686_8_gram148_checked box27686_8_gram151_checked

def box27686_8_gram137 : Tree 12 := .split 0 0x0 1 7 (-135120817922786) box27686_8_gram138 box27686_8_gram147
theorem box27686_8_gram137_checked : box27686_8_gram137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram123_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram137_run box27686_8_gram137_left_eq box27686_8_gram137_right_eq box27686_8_gram138_checked box27686_8_gram147_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
