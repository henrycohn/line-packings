module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_4_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram94_right.bind (run row27686Orientation.signs 3 0x75a3a451a351))).map Grid.toRows)
private def box27686_4_gram134_run0 : Option (Grid 12) := box27686_4_gram134_run0Rows.map Grid.ofRows
private theorem box27686_4_gram134_run0_eq : (box27686_4_gram94_right.bind (run row27686Orientation.signs 3 0x75a3a451a351)) = box27686_4_gram134_run0 := by decide +kernel

private theorem box27686_4_gram134_run : box27686_4_gram94_right.bind (run row27686Orientation.signs 3 0x75a3a451a351) = box27686_4_gram134_run0 :=
  box27686_4_gram134_run0_eq

private def box27686_4_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram134_run0 0 0 1 7 (-157471987160356) false).map Grid.toRows)
private def box27686_4_gram134_left : Option (Grid 12) := box27686_4_gram134_leftRows.map Grid.ofRows
private theorem box27686_4_gram134_left_eq : splitChild? row27686Orientation.signs box27686_4_gram134_run0 0 0 1 7 (-157471987160356) false = box27686_4_gram134_left := by decide +kernel

private def box27686_4_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram134_run0 0 0 1 7 (-157471987160356) true).map Grid.toRows)
private def box27686_4_gram134_right : Option (Grid 12) := box27686_4_gram134_rightRows.map Grid.ofRows
private theorem box27686_4_gram134_right_eq : splitChild? row27686Orientation.signs box27686_4_gram134_run0 0 0 1 7 (-157471987160356) true = box27686_4_gram134_right := by decide +kernel

private def box27686_4_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram134_left.bind (run row27686Orientation.signs 6 0x9870974087a380a3a0737041))).map Grid.toRows)
private def box27686_4_gram135_run0 : Option (Grid 12) := box27686_4_gram135_run0Rows.map Grid.ofRows
private theorem box27686_4_gram135_run0_eq : (box27686_4_gram134_left.bind (run row27686Orientation.signs 6 0x9870974087a380a3a0737041)) = box27686_4_gram135_run0 := by decide +kernel

private theorem box27686_4_gram135_run : box27686_4_gram134_left.bind (run row27686Orientation.signs 6 0x9870974087a380a3a0737041) = box27686_4_gram135_run0 :=
  box27686_4_gram135_run0_eq

private def box27686_4_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram135_run0 0 0 1 10 (181091730033100) false).map Grid.toRows)
private def box27686_4_gram135_left : Option (Grid 12) := box27686_4_gram135_leftRows.map Grid.ofRows
private theorem box27686_4_gram135_left_eq : splitChild? row27686Orientation.signs box27686_4_gram135_run0 0 0 1 10 (181091730033100) false = box27686_4_gram135_left := by decide +kernel

private def box27686_4_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram135_run0 0 0 1 10 (181091730033100) true).map Grid.toRows)
private def box27686_4_gram135_right : Option (Grid 12) := box27686_4_gram135_rightRows.map Grid.ofRows
private theorem box27686_4_gram135_right_eq : splitChild? row27686Orientation.signs box27686_4_gram135_run0 0 0 1 10 (181091730033100) true = box27686_4_gram135_right := by decide +kernel

private theorem box27686_4_gram136_run : box27686_4_gram135_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram135_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram135_left

private def box27686_4_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram135_left 0 0 1 7 (-179656612739877) false).map Grid.toRows)
private def box27686_4_gram136_left : Option (Grid 12) := box27686_4_gram136_leftRows.map Grid.ofRows
private theorem box27686_4_gram136_left_eq : splitChild? row27686Orientation.signs box27686_4_gram135_left 0 0 1 7 (-179656612739877) false = box27686_4_gram136_left := by decide +kernel

private def box27686_4_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram135_left 0 0 1 7 (-179656612739877) true).map Grid.toRows)
private def box27686_4_gram136_right : Option (Grid 12) := box27686_4_gram136_rightRows.map Grid.ofRows
private theorem box27686_4_gram136_right_eq : splitChild? row27686Orientation.signs box27686_4_gram135_left 0 0 1 7 (-179656612739877) true = box27686_4_gram136_right := by decide +kernel

private def box27686_4_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram136_left.bind (run row27686Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27686_4_gram137_run0 : Option (Grid 12) := box27686_4_gram137_run0Rows.map Grid.ofRows
private theorem box27686_4_gram137_run0_eq : (box27686_4_gram136_left.bind (run row27686Orientation.signs 1 0x3071)) = box27686_4_gram137_run0 := by decide +kernel

private theorem box27686_4_gram137_run : box27686_4_gram136_left.bind (run row27686Orientation.signs 1 0x3071) = box27686_4_gram137_run0 :=
  box27686_4_gram137_run0_eq

def box27686_4_gram137 : Tree 12 := .close 1 0x3071
private theorem box27686_4_gram137_checked : box27686_4_gram137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram136_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram137_run (by decide +kernel)

private def box27686_4_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram136_right.bind (run row27686Orientation.signs 30 0x85a74031437587a375a387939073a35170315371735175a3a351537175a3a3519840537184a775a380a387938493a351a0414375a471547153717541))).map Grid.toRows)
private def box27686_4_gram138_run0 : Option (Grid 12) := box27686_4_gram138_run0Rows.map Grid.ofRows
private theorem box27686_4_gram138_run0_eq : (box27686_4_gram136_right.bind (run row27686Orientation.signs 30 0x85a74031437587a375a387939073a35170315371735175a3a351537175a3a3519840537184a775a380a387938493a351a0414375a471547153717541)) = box27686_4_gram138_run0 := by decide +kernel

private theorem box27686_4_gram138_run : box27686_4_gram136_right.bind (run row27686Orientation.signs 30 0x85a74031437587a375a387939073a35170315371735175a3a351537175a3a3519840537184a775a380a387938493a351a0414375a471547153717541) = box27686_4_gram138_run0 :=
  box27686_4_gram138_run0_eq

private def box27686_4_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram138_run0 0 0 3 7 (-18796636651244) false).map Grid.toRows)
private def box27686_4_gram138_left : Option (Grid 12) := box27686_4_gram138_leftRows.map Grid.ofRows
private theorem box27686_4_gram138_left_eq : splitChild? row27686Orientation.signs box27686_4_gram138_run0 0 0 3 7 (-18796636651244) false = box27686_4_gram138_left := by decide +kernel

private def box27686_4_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram138_run0 0 0 3 7 (-18796636651244) true).map Grid.toRows)
private def box27686_4_gram138_right : Option (Grid 12) := box27686_4_gram138_rightRows.map Grid.ofRows
private theorem box27686_4_gram138_right_eq : splitChild? row27686Orientation.signs box27686_4_gram138_run0 0 0 3 7 (-18796636651244) true = box27686_4_gram138_right := by decide +kernel

private def box27686_4_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram138_left.bind (run row27686Orientation.signs 14 0x938787a575a3987385737531974073a885a7a38787a3879370319740))).map Grid.toRows)
private def box27686_4_gram139_run0 : Option (Grid 12) := box27686_4_gram139_run0Rows.map Grid.ofRows
private theorem box27686_4_gram139_run0_eq : (box27686_4_gram138_left.bind (run row27686Orientation.signs 14 0x938787a575a3987385737531974073a885a7a38787a3879370319740)) = box27686_4_gram139_run0 := by decide +kernel

private theorem box27686_4_gram139_run : box27686_4_gram138_left.bind (run row27686Orientation.signs 14 0x938787a575a3987385737531974073a885a7a38787a3879370319740) = box27686_4_gram139_run0 :=
  box27686_4_gram139_run0_eq

def box27686_4_gram139 : Tree 12 := .close 14 0x938787a575a3987385737531974073a885a7a38787a3879370319740
private theorem box27686_4_gram139_checked : box27686_4_gram139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram138_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram139_run (by decide +kernel)

private def box27686_4_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram138_right.bind (run row27686Orientation.signs 8 0xa38787a5a37575a38793857353717531))).map Grid.toRows)
private def box27686_4_gram140_run0 : Option (Grid 12) := box27686_4_gram140_run0Rows.map Grid.ofRows
private theorem box27686_4_gram140_run0_eq : (box27686_4_gram138_right.bind (run row27686Orientation.signs 8 0xa38787a5a37575a38793857353717531)) = box27686_4_gram140_run0 := by decide +kernel

private theorem box27686_4_gram140_run : box27686_4_gram138_right.bind (run row27686Orientation.signs 8 0xa38787a5a37575a38793857353717531) = box27686_4_gram140_run0 :=
  box27686_4_gram140_run0_eq

def box27686_4_gram140 : Tree 12 := .close 8 0xa38787a5a37575a38793857353717531
private theorem box27686_4_gram140_checked : box27686_4_gram140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram138_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram140_run (by decide +kernel)

def box27686_4_gram138 : Tree 12 := .split 30 0x85a74031437587a375a387939073a35170315371735175a3a351537175a3a3519840537184a775a380a387938493a351a0414375a471547153717541 3 7 (-18796636651244) box27686_4_gram139 box27686_4_gram140
private theorem box27686_4_gram138_checked : box27686_4_gram138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram136_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram138_run box27686_4_gram138_left_eq box27686_4_gram138_right_eq box27686_4_gram139_checked box27686_4_gram140_checked

def box27686_4_gram136 : Tree 12 := .split 0 0x0 1 7 (-179656612739877) box27686_4_gram137 box27686_4_gram138
private theorem box27686_4_gram136_checked : box27686_4_gram136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram135_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram136_run box27686_4_gram136_left_eq box27686_4_gram136_right_eq box27686_4_gram137_checked box27686_4_gram138_checked

private def box27686_4_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram135_right.bind (run row27686Orientation.signs 1 0xa531))).map Grid.toRows)
private def box27686_4_gram141_run0 : Option (Grid 12) := box27686_4_gram141_run0Rows.map Grid.ofRows
private theorem box27686_4_gram141_run0_eq : (box27686_4_gram135_right.bind (run row27686Orientation.signs 1 0xa531)) = box27686_4_gram141_run0 := by decide +kernel

private theorem box27686_4_gram141_run : box27686_4_gram135_right.bind (run row27686Orientation.signs 1 0xa531) = box27686_4_gram141_run0 :=
  box27686_4_gram141_run0_eq

def box27686_4_gram141 : Tree 12 := .close 1 0xa531
private theorem box27686_4_gram141_checked : box27686_4_gram141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram135_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram141_run (by decide +kernel)

def box27686_4_gram135 : Tree 12 := .split 6 0x9870974087a380a3a0737041 1 10 (181091730033100) box27686_4_gram136 box27686_4_gram141
private theorem box27686_4_gram135_checked : box27686_4_gram135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram134_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram135_run box27686_4_gram135_left_eq box27686_4_gram135_right_eq box27686_4_gram136_checked box27686_4_gram141_checked

private def box27686_4_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram134_right.bind (run row27686Orientation.signs 2 0x43755471))).map Grid.toRows)
private def box27686_4_gram142_run0 : Option (Grid 12) := box27686_4_gram142_run0Rows.map Grid.ofRows
private theorem box27686_4_gram142_run0_eq : (box27686_4_gram134_right.bind (run row27686Orientation.signs 2 0x43755471)) = box27686_4_gram142_run0 := by decide +kernel

private theorem box27686_4_gram142_run : box27686_4_gram134_right.bind (run row27686Orientation.signs 2 0x43755471) = box27686_4_gram142_run0 :=
  box27686_4_gram142_run0_eq

private def box27686_4_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram142_run0 0 0 3 7 (-13151546745596) false).map Grid.toRows)
private def box27686_4_gram142_left : Option (Grid 12) := box27686_4_gram142_leftRows.map Grid.ofRows
private theorem box27686_4_gram142_left_eq : splitChild? row27686Orientation.signs box27686_4_gram142_run0 0 0 3 7 (-13151546745596) false = box27686_4_gram142_left := by decide +kernel

private def box27686_4_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram142_run0 0 0 3 7 (-13151546745596) true).map Grid.toRows)
private def box27686_4_gram142_right : Option (Grid 12) := box27686_4_gram142_rightRows.map Grid.ofRows
private theorem box27686_4_gram142_right_eq : splitChild? row27686Orientation.signs box27686_4_gram142_run0 0 0 3 7 (-13151546745596) true = box27686_4_gram142_right := by decide +kernel

private def box27686_4_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram142_left.bind (run row27686Orientation.signs 4 0xa93187a391434371))).map Grid.toRows)
private def box27686_4_gram143_run0 : Option (Grid 12) := box27686_4_gram143_run0Rows.map Grid.ofRows
private theorem box27686_4_gram143_run0_eq : (box27686_4_gram142_left.bind (run row27686Orientation.signs 4 0xa93187a391434371)) = box27686_4_gram143_run0 := by decide +kernel

private theorem box27686_4_gram143_run : box27686_4_gram142_left.bind (run row27686Orientation.signs 4 0xa93187a391434371) = box27686_4_gram143_run0 :=
  box27686_4_gram143_run0_eq

private def box27686_4_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram143_run0 0 0 1 7 (-133852244287611) false).map Grid.toRows)
private def box27686_4_gram143_left : Option (Grid 12) := box27686_4_gram143_leftRows.map Grid.ofRows
private theorem box27686_4_gram143_left_eq : splitChild? row27686Orientation.signs box27686_4_gram143_run0 0 0 1 7 (-133852244287611) false = box27686_4_gram143_left := by decide +kernel

private def box27686_4_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram143_run0 0 0 1 7 (-133852244287611) true).map Grid.toRows)
private def box27686_4_gram143_right : Option (Grid 12) := box27686_4_gram143_rightRows.map Grid.ofRows
private theorem box27686_4_gram143_right_eq : splitChild? row27686Orientation.signs box27686_4_gram143_run0 0 0 1 7 (-133852244287611) true = box27686_4_gram143_right := by decide +kernel

private def box27686_4_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram143_left.bind (run row27686Orientation.signs 17 0x87939173809197408493917390739871a0414031974050739143a471437197417031))).map Grid.toRows)
private def box27686_4_gram144_run0 : Option (Grid 12) := box27686_4_gram144_run0Rows.map Grid.ofRows
private theorem box27686_4_gram144_run0_eq : (box27686_4_gram143_left.bind (run row27686Orientation.signs 17 0x87939173809197408493917390739871a0414031974050739143a471437197417031)) = box27686_4_gram144_run0 := by decide +kernel

private theorem box27686_4_gram144_run : box27686_4_gram143_left.bind (run row27686Orientation.signs 17 0x87939173809197408493917390739871a0414031974050739143a471437197417031) = box27686_4_gram144_run0 :=
  box27686_4_gram144_run0_eq

private def box27686_4_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram144_run0 0 0 1 10 (181091730033100) false).map Grid.toRows)
private def box27686_4_gram144_left : Option (Grid 12) := box27686_4_gram144_leftRows.map Grid.ofRows
private theorem box27686_4_gram144_left_eq : splitChild? row27686Orientation.signs box27686_4_gram144_run0 0 0 1 10 (181091730033100) false = box27686_4_gram144_left := by decide +kernel

private def box27686_4_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram144_run0 0 0 1 10 (181091730033100) true).map Grid.toRows)
private def box27686_4_gram144_right : Option (Grid 12) := box27686_4_gram144_rightRows.map Grid.ofRows
private theorem box27686_4_gram144_right_eq : splitChild? row27686Orientation.signs box27686_4_gram144_run0 0 0 1 10 (181091730033100) true = box27686_4_gram144_right := by decide +kernel

private def box27686_4_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram144_left.bind (run row27686Orientation.signs 32 0xa1757194a17475b397a375a3b7839173b753a34197a0a490b3a973a9a9b8b7a88793908398738091ba81b198b193a940b39887a380a39873a341a041984084a787a380a3a471a451a051a341))).map Grid.toRows)
private def box27686_4_gram145_run0 : Option (Grid 12) := box27686_4_gram145_run0Rows.map Grid.ofRows
private theorem box27686_4_gram145_run0_eq : (box27686_4_gram144_left.bind (run row27686Orientation.signs 32 0xa1757194a17475b397a375a3b7839173b753a34197a0a490b3a973a9a9b8b7a88793908398738091ba81b198b193a940b39887a380a39873a341a041984084a787a380a3a471a451a051a341)) = box27686_4_gram145_run0 := by decide +kernel

private def box27686_4_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram145_run0.bind (run row27686Orientation.signs 6 0xa1757194a17475b397a375a3))).map Grid.toRows)
private def box27686_4_gram145_run32 : Option (Grid 12) := box27686_4_gram145_run32Rows.map Grid.ofRows
private theorem box27686_4_gram145_run32_eq : (box27686_4_gram145_run0.bind (run row27686Orientation.signs 6 0xa1757194a17475b397a375a3)) = box27686_4_gram145_run32 := by decide +kernel

private theorem box27686_4_gram145_run : box27686_4_gram144_left.bind (run row27686Orientation.signs 38 0xa1757194a17475b397a375a3b7839173b753a34197a0a490b3a973a9a9b8b7a88793908398738091ba81b198b193a940b39887a380a39873a341a041984084a787a380a3a471a451a051a341) = box27686_4_gram145_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xa1757194a17475b397a375a3b7839173b753a34197a0a490b3a973a9a9b8b7a88793908398738091ba81b198b193a940b39887a380a39873a341a041984084a787a380a3a471a451a051a341 box27686_4_gram145_run0_eq (box27686_4_gram145_run32_eq)

def box27686_4_gram145 : Tree 12 := .close 38 0xa1757194a17475b397a375a3b7839173b753a34197a0a490b3a973a9a9b8b7a88793908398738091ba81b198b193a940b39887a380a39873a341a041984084a787a380a3a471a451a051a341
private theorem box27686_4_gram145_checked : box27686_4_gram145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram144_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram145_run (by decide +kernel)

private def box27686_4_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram144_right.bind (run row27686Orientation.signs 1 0xa531))).map Grid.toRows)
private def box27686_4_gram146_run0 : Option (Grid 12) := box27686_4_gram146_run0Rows.map Grid.ofRows
private theorem box27686_4_gram146_run0_eq : (box27686_4_gram144_right.bind (run row27686Orientation.signs 1 0xa531)) = box27686_4_gram146_run0 := by decide +kernel

private theorem box27686_4_gram146_run : box27686_4_gram144_right.bind (run row27686Orientation.signs 1 0xa531) = box27686_4_gram146_run0 :=
  box27686_4_gram146_run0_eq

def box27686_4_gram146 : Tree 12 := .close 1 0xa531
private theorem box27686_4_gram146_checked : box27686_4_gram146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram144_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram146_run (by decide +kernel)

def box27686_4_gram144 : Tree 12 := .split 17 0x87939173809197408493917390739871a0414031974050739143a471437197417031 1 10 (181091730033100) box27686_4_gram145 box27686_4_gram146
private theorem box27686_4_gram144_checked : box27686_4_gram144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram143_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram144_run box27686_4_gram144_left_eq box27686_4_gram144_right_eq box27686_4_gram145_checked box27686_4_gram146_checked

private def box27686_4_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram143_right.bind (run row27686Orientation.signs 22 0x974098408091847180a3849391739871a04170314031a940974087a3a0739143a471a3714371974173417031))).map Grid.toRows)
private def box27686_4_gram147_run0 : Option (Grid 12) := box27686_4_gram147_run0Rows.map Grid.ofRows
private theorem box27686_4_gram147_run0_eq : (box27686_4_gram143_right.bind (run row27686Orientation.signs 22 0x974098408091847180a3849391739871a04170314031a940974087a3a0739143a471a3714371974173417031)) = box27686_4_gram147_run0 := by decide +kernel

private theorem box27686_4_gram147_run : box27686_4_gram143_right.bind (run row27686Orientation.signs 22 0x974098408091847180a3849391739871a04170314031a940974087a3a0739143a471a3714371974173417031) = box27686_4_gram147_run0 :=
  box27686_4_gram147_run0_eq

private def box27686_4_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram147_run0 0 0 1 10 (181014717367143) false).map Grid.toRows)
private def box27686_4_gram147_left : Option (Grid 12) := box27686_4_gram147_leftRows.map Grid.ofRows
private theorem box27686_4_gram147_left_eq : splitChild? row27686Orientation.signs box27686_4_gram147_run0 0 0 1 10 (181014717367143) false = box27686_4_gram147_left := by decide +kernel

private def box27686_4_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram147_run0 0 0 1 10 (181014717367143) true).map Grid.toRows)
private def box27686_4_gram147_right : Option (Grid 12) := box27686_4_gram147_rightRows.map Grid.ofRows
private theorem box27686_4_gram147_right_eq : splitChild? row27686Orientation.signs box27686_4_gram147_run0 0 0 1 10 (181014717367143) true = box27686_4_gram147_right := by decide +kernel

private def box27686_4_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram147_left.bind (run row27686Orientation.signs 9 0x9740b3989083987387a380a3a341a041a471))).map Grid.toRows)
private def box27686_4_gram148_run0 : Option (Grid 12) := box27686_4_gram148_run0Rows.map Grid.ofRows
private theorem box27686_4_gram148_run0_eq : (box27686_4_gram147_left.bind (run row27686Orientation.signs 9 0x9740b3989083987387a380a3a341a041a471)) = box27686_4_gram148_run0 := by decide +kernel

private theorem box27686_4_gram148_run : box27686_4_gram147_left.bind (run row27686Orientation.signs 9 0x9740b3989083987387a380a3a341a041a471) = box27686_4_gram148_run0 :=
  box27686_4_gram148_run0_eq

private def box27686_4_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram148_run0 0 0 1 7 (-122042372851239) false).map Grid.toRows)
private def box27686_4_gram148_left : Option (Grid 12) := box27686_4_gram148_leftRows.map Grid.ofRows
private theorem box27686_4_gram148_left_eq : splitChild? row27686Orientation.signs box27686_4_gram148_run0 0 0 1 7 (-122042372851239) false = box27686_4_gram148_left := by decide +kernel

private def box27686_4_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram148_run0 0 0 1 7 (-122042372851239) true).map Grid.toRows)
private def box27686_4_gram148_right : Option (Grid 12) := box27686_4_gram148_rightRows.map Grid.ofRows
private theorem box27686_4_gram148_right_eq : splitChild? row27686Orientation.signs box27686_4_gram148_run0 0 0 1 7 (-122042372851239) true = box27686_4_gram148_right := by decide +kernel

private def box27686_4_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram148_left.bind (run row27686Orientation.signs 21 0x52b6b2a3b573a2735273ba81b7813270b7a8b398b198b19398737031974087a375a3a371874173417031))).map Grid.toRows)
private def box27686_4_gram149_run0 : Option (Grid 12) := box27686_4_gram149_run0Rows.map Grid.ofRows
private theorem box27686_4_gram149_run0_eq : (box27686_4_gram148_left.bind (run row27686Orientation.signs 21 0x52b6b2a3b573a2735273ba81b7813270b7a8b398b198b19398737031974087a375a3a371874173417031)) = box27686_4_gram149_run0 := by decide +kernel

private theorem box27686_4_gram149_run : box27686_4_gram148_left.bind (run row27686Orientation.signs 21 0x52b6b2a3b573a2735273ba81b7813270b7a8b398b198b19398737031974087a375a3a371874173417031) = box27686_4_gram149_run0 :=
  box27686_4_gram149_run0_eq

def box27686_4_gram149 : Tree 12 := .close 21 0x52b6b2a3b573a2735273ba81b7813270b7a8b398b198b19398737031974087a375a3a371874173417031
private theorem box27686_4_gram149_checked : box27686_4_gram149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram148_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram149_run (by decide +kernel)

private def box27686_4_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram148_right.bind (run row27686Orientation.signs 32 0xb15353b25372b562b162b3526152b5323270b3a9a9b8b2a8b19852b6b265b2a3a9739873b573a2738273527381732173ba81b781703132709740b7a8b398b19887a375a38793b1939873917375a1a37173417031))).map Grid.toRows)
private def box27686_4_gram150_run0 : Option (Grid 12) := box27686_4_gram150_run0Rows.map Grid.ofRows
private theorem box27686_4_gram150_run0_eq : (box27686_4_gram148_right.bind (run row27686Orientation.signs 32 0xb15353b25372b562b162b3526152b5323270b3a9a9b8b2a8b19852b6b265b2a3a9739873b573a2738273527381732173ba81b781703132709740b7a8b398b19887a375a38793b1939873917375a1a37173417031)) = box27686_4_gram150_run0 := by decide +kernel

private def box27686_4_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram150_run0.bind (run row27686Orientation.signs 10 0xb15353b25372b562b162b3526152b5323270b3a9))).map Grid.toRows)
private def box27686_4_gram150_run32 : Option (Grid 12) := box27686_4_gram150_run32Rows.map Grid.ofRows
private theorem box27686_4_gram150_run32_eq : (box27686_4_gram150_run0.bind (run row27686Orientation.signs 10 0xb15353b25372b562b162b3526152b5323270b3a9)) = box27686_4_gram150_run32 := by decide +kernel

private theorem box27686_4_gram150_run : box27686_4_gram148_right.bind (run row27686Orientation.signs 42 0xb15353b25372b562b162b3526152b5323270b3a9a9b8b2a8b19852b6b265b2a3a9739873b573a2738273527381732173ba81b781703132709740b7a8b398b19887a375a38793b1939873917375a1a37173417031) = box27686_4_gram150_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xb15353b25372b562b162b3526152b5323270b3a9a9b8b2a8b19852b6b265b2a3a9739873b573a2738273527381732173ba81b781703132709740b7a8b398b19887a375a38793b1939873917375a1a37173417031 box27686_4_gram150_run0_eq (box27686_4_gram150_run32_eq)

def box27686_4_gram150 : Tree 12 := .close 42 0xb15353b25372b562b162b3526152b5323270b3a9a9b8b2a8b19852b6b265b2a3a9739873b573a2738273527381732173ba81b781703132709740b7a8b398b19887a375a38793b1939873917375a1a37173417031
private theorem box27686_4_gram150_checked : box27686_4_gram150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram148_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram150_run (by decide +kernel)

def box27686_4_gram148 : Tree 12 := .split 9 0x9740b3989083987387a380a3a341a041a471 1 7 (-122042372851239) box27686_4_gram149 box27686_4_gram150
private theorem box27686_4_gram148_checked : box27686_4_gram148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram147_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram148_run box27686_4_gram148_left_eq box27686_4_gram148_right_eq box27686_4_gram149_checked box27686_4_gram150_checked

private def box27686_4_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram147_right.bind (run row27686Orientation.signs 1 0xa531))).map Grid.toRows)
private def box27686_4_gram151_run0 : Option (Grid 12) := box27686_4_gram151_run0Rows.map Grid.ofRows
private theorem box27686_4_gram151_run0_eq : (box27686_4_gram147_right.bind (run row27686Orientation.signs 1 0xa531)) = box27686_4_gram151_run0 := by decide +kernel

private theorem box27686_4_gram151_run : box27686_4_gram147_right.bind (run row27686Orientation.signs 1 0xa531) = box27686_4_gram151_run0 :=
  box27686_4_gram151_run0_eq

def box27686_4_gram151 : Tree 12 := .close 1 0xa531
private theorem box27686_4_gram151_checked : box27686_4_gram151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram147_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram151_run (by decide +kernel)

def box27686_4_gram147 : Tree 12 := .split 22 0x974098408091847180a3849391739871a04170314031a940974087a3a0739143a471a3714371974173417031 1 10 (181014717367143) box27686_4_gram148 box27686_4_gram151
private theorem box27686_4_gram147_checked : box27686_4_gram147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram143_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram147_run box27686_4_gram147_left_eq box27686_4_gram147_right_eq box27686_4_gram148_checked box27686_4_gram151_checked

def box27686_4_gram143 : Tree 12 := .split 4 0xa93187a391434371 1 7 (-133852244287611) box27686_4_gram144 box27686_4_gram147
private theorem box27686_4_gram143_checked : box27686_4_gram143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram142_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram143_run box27686_4_gram143_left_eq box27686_4_gram143_right_eq box27686_4_gram144_checked box27686_4_gram147_checked

private def box27686_4_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram142_right.bind (run row27686Orientation.signs 8 0xa953954095415073547187a375a37031))).map Grid.toRows)
private def box27686_4_gram152_run0 : Option (Grid 12) := box27686_4_gram152_run0Rows.map Grid.ofRows
private theorem box27686_4_gram152_run0_eq : (box27686_4_gram142_right.bind (run row27686Orientation.signs 8 0xa953954095415073547187a375a37031)) = box27686_4_gram152_run0 := by decide +kernel

private theorem box27686_4_gram152_run : box27686_4_gram142_right.bind (run row27686Orientation.signs 8 0xa953954095415073547187a375a37031) = box27686_4_gram152_run0 :=
  box27686_4_gram152_run0_eq

private def box27686_4_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram152_run0 0 0 1 7 (-133852244287611) false).map Grid.toRows)
private def box27686_4_gram152_left : Option (Grid 12) := box27686_4_gram152_leftRows.map Grid.ofRows
private theorem box27686_4_gram152_left_eq : splitChild? row27686Orientation.signs box27686_4_gram152_run0 0 0 1 7 (-133852244287611) false = box27686_4_gram152_left := by decide +kernel

private def box27686_4_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram152_run0 0 0 1 7 (-133852244287611) true).map Grid.toRows)
private def box27686_4_gram152_right : Option (Grid 12) := box27686_4_gram152_rightRows.map Grid.ofRows
private theorem box27686_4_gram152_right_eq : splitChild? row27686Orientation.signs box27686_4_gram152_run0 0 0 1 7 (-133852244287611) true = box27686_4_gram152_right := by decide +kernel

private def box27686_4_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram152_left.bind (run row27686Orientation.signs 32 0xb783b7538753537185b995b885a7b397b7a3b783ba739873b573b3a9a9b8b7a8b398ba81b781b198b37587a375a38793b19385739173a3519740b375b783a9739873b5739573537140319740b7a8b3984375705487a375a38793b7839873a351984097408793849384715471537140319840974084a74375705487a375a3879384939073a3519870a9409740a0738073a471547153714371974175317031))).map Grid.toRows)
private def box27686_4_gram153_run0 : Option (Grid 12) := box27686_4_gram153_run0Rows.map Grid.ofRows
private theorem box27686_4_gram153_run0_eq : (box27686_4_gram152_left.bind (run row27686Orientation.signs 32 0xb783b7538753537185b995b885a7b397b7a3b783ba739873b573b3a9a9b8b7a8b398ba81b781b198b37587a375a38793b19385739173a3519740b375b783a9739873b5739573537140319740b7a8b3984375705487a375a38793b7839873a351984097408793849384715471537140319840974084a74375705487a375a3879384939073a3519870a9409740a0738073a471547153714371974175317031)) = box27686_4_gram153_run0 := by decide +kernel

private def box27686_4_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram153_run0.bind (run row27686Orientation.signs 32 0xb783b7538753537185b995b885a7b397b7a3b783ba739873b573b3a9a9b8b7a8b398ba81b781b198b37587a375a38793b19385739173a3519740b375b783a9739873b5739573537140319740b7a8b3984375705487a375a38793b7839873))).map Grid.toRows)
private def box27686_4_gram153_run32 : Option (Grid 12) := box27686_4_gram153_run32Rows.map Grid.ofRows
private theorem box27686_4_gram153_run32_eq : (box27686_4_gram153_run0.bind (run row27686Orientation.signs 32 0xb783b7538753537185b995b885a7b397b7a3b783ba739873b573b3a9a9b8b7a8b398ba81b781b198b37587a375a38793b19385739173a3519740b375b783a9739873b5739573537140319740b7a8b3984375705487a375a38793b7839873)) = box27686_4_gram153_run32 := by decide +kernel

private def box27686_4_gram153_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram153_run32.bind (run row27686Orientation.signs 15 0xb783b7538753537185b995b885a7b397b7a3b783ba739873b573b3a9a9b8))).map Grid.toRows)
private def box27686_4_gram153_run64 : Option (Grid 12) := box27686_4_gram153_run64Rows.map Grid.ofRows
private theorem box27686_4_gram153_run64_eq : (box27686_4_gram153_run32.bind (run row27686Orientation.signs 15 0xb783b7538753537185b995b885a7b397b7a3b783ba739873b573b3a9a9b8)) = box27686_4_gram153_run64 := by decide +kernel

private theorem box27686_4_gram153_run : box27686_4_gram152_left.bind (run row27686Orientation.signs 79 0xb783b7538753537185b995b885a7b397b7a3b783ba739873b573b3a9a9b8b7a8b398ba81b781b198b37587a375a38793b19385739173a3519740b375b783a9739873b5739573537140319740b7a8b3984375705487a375a38793b7839873a351984097408793849384715471537140319840974084a74375705487a375a3879384939073a3519870a9409740a0738073a471547153714371974175317031) = box27686_4_gram153_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0xb783b7538753537185b995b885a7b397b7a3b783ba739873b573b3a9a9b8b7a8b398ba81b781b198b37587a375a38793b19385739173a3519740b375b783a9739873b5739573537140319740b7a8b3984375705487a375a38793b7839873a351984097408793849384715471537140319840974084a74375705487a375a3879384939073a3519870a9409740a0738073a471547153714371974175317031 box27686_4_gram153_run0_eq (run_from_eq row27686Orientation.signs 32 15 0xb783b7538753537185b995b885a7b397b7a3b783ba739873b573b3a9a9b8b7a8b398ba81b781b198b37587a375a38793b19385739173a3519740b375b783a9739873b5739573537140319740b7a8b3984375705487a375a38793b7839873 box27686_4_gram153_run32_eq (box27686_4_gram153_run64_eq))

def box27686_4_gram153 : Tree 12 := .close 79 0xb783b7538753537185b995b885a7b397b7a3b783ba739873b573b3a9a9b8b7a8b398ba81b781b198b37587a375a38793b19385739173a3519740b375b783a9739873b5739573537140319740b7a8b3984375705487a375a38793b7839873a351984097408793849384715471537140319840974084a74375705487a375a3879384939073a3519870a9409740a0738073a471547153714371974175317031
private theorem box27686_4_gram153_checked : box27686_4_gram153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram152_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram153_run (by decide +kernel)

private def box27686_4_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram152_right.bind (run row27686Orientation.signs 10 0x8793849380919871917397405073437197417031))).map Grid.toRows)
private def box27686_4_gram154_run0 : Option (Grid 12) := box27686_4_gram154_run0Rows.map Grid.ofRows
private theorem box27686_4_gram154_run0_eq : (box27686_4_gram152_right.bind (run row27686Orientation.signs 10 0x8793849380919871917397405073437197417031)) = box27686_4_gram154_run0 := by decide +kernel

private theorem box27686_4_gram154_run : box27686_4_gram152_right.bind (run row27686Orientation.signs 10 0x8793849380919871917397405073437197417031) = box27686_4_gram154_run0 :=
  box27686_4_gram154_run0_eq

private def box27686_4_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram154_run0 0 0 1 10 (181091730033100) false).map Grid.toRows)
private def box27686_4_gram154_left : Option (Grid 12) := box27686_4_gram154_leftRows.map Grid.ofRows
private theorem box27686_4_gram154_left_eq : splitChild? row27686Orientation.signs box27686_4_gram154_run0 0 0 1 10 (181091730033100) false = box27686_4_gram154_left := by decide +kernel

private def box27686_4_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram154_run0 0 0 1 10 (181091730033100) true).map Grid.toRows)
private def box27686_4_gram154_right : Option (Grid 12) := box27686_4_gram154_rightRows.map Grid.ofRows
private theorem box27686_4_gram154_right_eq : splitChild? row27686Orientation.signs box27686_4_gram154_run0 0 0 1 10 (181091730033100) true = box27686_4_gram154_right := by decide +kernel

private def box27686_4_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram154_left.bind (run row27686Orientation.signs 16 0x984084938471984084a787a380a38793a341a041984084a780a375a1a471a051))).map Grid.toRows)
private def box27686_4_gram155_run0 : Option (Grid 12) := box27686_4_gram155_run0Rows.map Grid.ofRows
private theorem box27686_4_gram155_run0_eq : (box27686_4_gram154_left.bind (run row27686Orientation.signs 16 0x984084938471984084a787a380a38793a341a041984084a780a375a1a471a051)) = box27686_4_gram155_run0 := by decide +kernel

private theorem box27686_4_gram155_run : box27686_4_gram154_left.bind (run row27686Orientation.signs 16 0x984084938471984084a787a380a38793a341a041984084a780a375a1a471a051) = box27686_4_gram155_run0 :=
  box27686_4_gram155_run0_eq

private def box27686_4_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram155_run0 0 0 3 7 (-1048045653849) false).map Grid.toRows)
private def box27686_4_gram155_left : Option (Grid 12) := box27686_4_gram155_leftRows.map Grid.ofRows
private theorem box27686_4_gram155_left_eq : splitChild? row27686Orientation.signs box27686_4_gram155_run0 0 0 3 7 (-1048045653849) false = box27686_4_gram155_left := by decide +kernel

private def box27686_4_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram155_run0 0 0 3 7 (-1048045653849) true).map Grid.toRows)
private def box27686_4_gram155_right : Option (Grid 12) := box27686_4_gram155_rightRows.map Grid.ofRows
private theorem box27686_4_gram155_right_eq : splitChild? row27686Orientation.signs box27686_4_gram155_run0 0 0 3 7 (-1048045653849) true = box27686_4_gram155_right := by decide +kernel

private def box27686_4_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram155_left.bind (run row27686Orientation.signs 29 0x52b6b265b573b273b781b7a8b398b19891738173ba81b1988793b19398739740b39887a39873527391739073a34140313270974087a343717031))).map Grid.toRows)
private def box27686_4_gram156_run0 : Option (Grid 12) := box27686_4_gram156_run0Rows.map Grid.ofRows
private theorem box27686_4_gram156_run0_eq : (box27686_4_gram155_left.bind (run row27686Orientation.signs 29 0x52b6b265b573b273b781b7a8b398b19891738173ba81b1988793b19398739740b39887a39873527391739073a34140313270974087a343717031)) = box27686_4_gram156_run0 := by decide +kernel

private theorem box27686_4_gram156_run : box27686_4_gram155_left.bind (run row27686Orientation.signs 29 0x52b6b265b573b273b781b7a8b398b19891738173ba81b1988793b19398739740b39887a39873527391739073a34140313270974087a343717031) = box27686_4_gram156_run0 :=
  box27686_4_gram156_run0_eq

def box27686_4_gram156 : Tree 12 := .close 29 0x52b6b265b573b273b781b7a8b398b19891738173ba81b1988793b19398739740b39887a39873527391739073a34140313270974087a343717031
private theorem box27686_4_gram156_checked : box27686_4_gram156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram155_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram156_run (by decide +kernel)

private def box27686_4_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram155_right.bind (run row27686Orientation.signs 11 0xb783b398879398739740907397409783987387a37031))).map Grid.toRows)
private def box27686_4_gram157_run0 : Option (Grid 12) := box27686_4_gram157_run0Rows.map Grid.ofRows
private theorem box27686_4_gram157_run0_eq : (box27686_4_gram155_right.bind (run row27686Orientation.signs 11 0xb783b398879398739740907397409783987387a37031)) = box27686_4_gram157_run0 := by decide +kernel

private theorem box27686_4_gram157_run : box27686_4_gram155_right.bind (run row27686Orientation.signs 11 0xb783b398879398739740907397409783987387a37031) = box27686_4_gram157_run0 :=
  box27686_4_gram157_run0_eq

private def box27686_4_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram157_run0 0 0 1 7 (-122042372851239) false).map Grid.toRows)
private def box27686_4_gram157_left : Option (Grid 12) := box27686_4_gram157_leftRows.map Grid.ofRows
private theorem box27686_4_gram157_left_eq : splitChild? row27686Orientation.signs box27686_4_gram157_run0 0 0 1 7 (-122042372851239) false = box27686_4_gram157_left := by decide +kernel

private def box27686_4_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram157_run0 0 0 1 7 (-122042372851239) true).map Grid.toRows)
private def box27686_4_gram157_right : Option (Grid 12) := box27686_4_gram157_rightRows.map Grid.ofRows
private theorem box27686_4_gram157_right_eq : splitChild? row27686Orientation.signs box27686_4_gram157_run0 0 0 1 7 (-122042372851239) true = box27686_4_gram157_right := by decide +kernel

private def box27686_4_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram157_left.bind (run row27686Orientation.signs 20 0x85b995b885a787a375a387939873b57395738573a3519740b7a887a375a39073a371537175317031))).map Grid.toRows)
private def box27686_4_gram158_run0 : Option (Grid 12) := box27686_4_gram158_run0Rows.map Grid.ofRows
private theorem box27686_4_gram158_run0_eq : (box27686_4_gram157_left.bind (run row27686Orientation.signs 20 0x85b995b885a787a375a387939873b57395738573a3519740b7a887a375a39073a371537175317031)) = box27686_4_gram158_run0 := by decide +kernel

private theorem box27686_4_gram158_run : box27686_4_gram157_left.bind (run row27686Orientation.signs 20 0x85b995b885a787a375a387939873b57395738573a3519740b7a887a375a39073a371537175317031) = box27686_4_gram158_run0 :=
  box27686_4_gram158_run0_eq

def box27686_4_gram158 : Tree 12 := .close 20 0x85b995b885a787a375a387939873b57395738573a3519740b7a887a375a39073a371537175317031
private theorem box27686_4_gram158_checked : box27686_4_gram158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram157_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram158_run (by decide +kernel)

private def box27686_4_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram157_right.bind (run row27686Orientation.signs 14 0x52b6b2a3b573b7a8b3989873a27352733270974087a375a3a3717031))).map Grid.toRows)
private def box27686_4_gram159_run0 : Option (Grid 12) := box27686_4_gram159_run0Rows.map Grid.ofRows
private theorem box27686_4_gram159_run0_eq : (box27686_4_gram157_right.bind (run row27686Orientation.signs 14 0x52b6b2a3b573b7a8b3989873a27352733270974087a375a3a3717031)) = box27686_4_gram159_run0 := by decide +kernel

private theorem box27686_4_gram159_run : box27686_4_gram157_right.bind (run row27686Orientation.signs 14 0x52b6b2a3b573b7a8b3989873a27352733270974087a375a3a3717031) = box27686_4_gram159_run0 :=
  box27686_4_gram159_run0_eq

def box27686_4_gram159 : Tree 12 := .close 14 0x52b6b2a3b573b7a8b3989873a27352733270974087a375a3a3717031
private theorem box27686_4_gram159_checked : box27686_4_gram159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram157_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram159_run (by decide +kernel)

def box27686_4_gram157 : Tree 12 := .split 11 0xb783b398879398739740907397409783987387a37031 1 7 (-122042372851239) box27686_4_gram158 box27686_4_gram159
private theorem box27686_4_gram157_checked : box27686_4_gram157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram155_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram157_run box27686_4_gram157_left_eq box27686_4_gram157_right_eq box27686_4_gram158_checked box27686_4_gram159_checked

def box27686_4_gram155 : Tree 12 := .split 16 0x984084938471984084a787a380a38793a341a041984084a780a375a1a471a051 3 7 (-1048045653849) box27686_4_gram156 box27686_4_gram157
private theorem box27686_4_gram155_checked : box27686_4_gram155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram154_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram155_run box27686_4_gram155_left_eq box27686_4_gram155_right_eq box27686_4_gram156_checked box27686_4_gram157_checked

private def box27686_4_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram154_right.bind (run row27686Orientation.signs 1 0xa531))).map Grid.toRows)
private def box27686_4_gram160_run0 : Option (Grid 12) := box27686_4_gram160_run0Rows.map Grid.ofRows
private theorem box27686_4_gram160_run0_eq : (box27686_4_gram154_right.bind (run row27686Orientation.signs 1 0xa531)) = box27686_4_gram160_run0 := by decide +kernel

private theorem box27686_4_gram160_run : box27686_4_gram154_right.bind (run row27686Orientation.signs 1 0xa531) = box27686_4_gram160_run0 :=
  box27686_4_gram160_run0_eq

def box27686_4_gram160 : Tree 12 := .close 1 0xa531
private theorem box27686_4_gram160_checked : box27686_4_gram160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram154_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram160_run (by decide +kernel)

def box27686_4_gram154 : Tree 12 := .split 10 0x8793849380919871917397405073437197417031 1 10 (181091730033100) box27686_4_gram155 box27686_4_gram160
private theorem box27686_4_gram154_checked : box27686_4_gram154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram152_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram154_run box27686_4_gram154_left_eq box27686_4_gram154_right_eq box27686_4_gram155_checked box27686_4_gram160_checked

def box27686_4_gram152 : Tree 12 := .split 8 0xa953954095415073547187a375a37031 1 7 (-133852244287611) box27686_4_gram153 box27686_4_gram154
private theorem box27686_4_gram152_checked : box27686_4_gram152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram142_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram152_run box27686_4_gram152_left_eq box27686_4_gram152_right_eq box27686_4_gram153_checked box27686_4_gram154_checked

def box27686_4_gram142 : Tree 12 := .split 2 0x43755471 3 7 (-13151546745596) box27686_4_gram143 box27686_4_gram152
private theorem box27686_4_gram142_checked : box27686_4_gram142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram134_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram142_run box27686_4_gram142_left_eq box27686_4_gram142_right_eq box27686_4_gram143_checked box27686_4_gram152_checked

def box27686_4_gram134 : Tree 12 := .split 3 0x75a3a451a351 1 7 (-157471987160356) box27686_4_gram135 box27686_4_gram142
theorem box27686_4_gram134_checked : box27686_4_gram134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram94_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram134_run box27686_4_gram134_left_eq box27686_4_gram134_right_eq box27686_4_gram135_checked box27686_4_gram142_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
