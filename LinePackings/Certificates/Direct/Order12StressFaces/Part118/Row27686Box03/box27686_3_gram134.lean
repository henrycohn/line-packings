module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

/-! # Gram checks for row 27686 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_3_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram94_right.bind (run row27686Orientation.signs 3 0x75a3a451a351))).map Grid.toRows)
private def box27686_3_gram134_run0 : Option (Grid 12) := box27686_3_gram134_run0Rows.map Grid.ofRows
private theorem box27686_3_gram134_run0_eq : (box27686_3_gram94_right.bind (run row27686Orientation.signs 3 0x75a3a451a351)) = box27686_3_gram134_run0 := by decide +kernel

private theorem box27686_3_gram134_run : box27686_3_gram94_right.bind (run row27686Orientation.signs 3 0x75a3a451a351) = box27686_3_gram134_run0 :=
  box27686_3_gram134_run0_eq

private def box27686_3_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram134_run0 0 0 1 7 (-157199288622897) false).map Grid.toRows)
private def box27686_3_gram134_left : Option (Grid 12) := box27686_3_gram134_leftRows.map Grid.ofRows
private theorem box27686_3_gram134_left_eq : splitChild? row27686Orientation.signs box27686_3_gram134_run0 0 0 1 7 (-157199288622897) false = box27686_3_gram134_left := by decide +kernel

private def box27686_3_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram134_run0 0 0 1 7 (-157199288622897) true).map Grid.toRows)
private def box27686_3_gram134_right : Option (Grid 12) := box27686_3_gram134_rightRows.map Grid.ofRows
private theorem box27686_3_gram134_right_eq : splitChild? row27686Orientation.signs box27686_3_gram134_run0 0 0 1 7 (-157199288622897) true = box27686_3_gram134_right := by decide +kernel

private def box27686_3_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram134_left.bind (run row27686Orientation.signs 7 0x9870974087a380a3a07350737041))).map Grid.toRows)
private def box27686_3_gram135_run0 : Option (Grid 12) := box27686_3_gram135_run0Rows.map Grid.ofRows
private theorem box27686_3_gram135_run0_eq : (box27686_3_gram134_left.bind (run row27686Orientation.signs 7 0x9870974087a380a3a07350737041)) = box27686_3_gram135_run0 := by decide +kernel

private theorem box27686_3_gram135_run : box27686_3_gram134_left.bind (run row27686Orientation.signs 7 0x9870974087a380a3a07350737041) = box27686_3_gram135_run0 :=
  box27686_3_gram135_run0_eq

private def box27686_3_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram135_run0 0 0 1 10 (180863021787637) false).map Grid.toRows)
private def box27686_3_gram135_left : Option (Grid 12) := box27686_3_gram135_leftRows.map Grid.ofRows
private theorem box27686_3_gram135_left_eq : splitChild? row27686Orientation.signs box27686_3_gram135_run0 0 0 1 10 (180863021787637) false = box27686_3_gram135_left := by decide +kernel

private def box27686_3_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram135_run0 0 0 1 10 (180863021787637) true).map Grid.toRows)
private def box27686_3_gram135_right : Option (Grid 12) := box27686_3_gram135_rightRows.map Grid.ofRows
private theorem box27686_3_gram135_right_eq : splitChild? row27686Orientation.signs box27686_3_gram135_run0 0 0 1 10 (180863021787637) true = box27686_3_gram135_right := by decide +kernel

private def box27686_3_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram135_left.bind (run row27686Orientation.signs 3 0xa973a451a051))).map Grid.toRows)
private def box27686_3_gram136_run0 : Option (Grid 12) := box27686_3_gram136_run0Rows.map Grid.ofRows
private theorem box27686_3_gram136_run0_eq : (box27686_3_gram135_left.bind (run row27686Orientation.signs 3 0xa973a451a051)) = box27686_3_gram136_run0 := by decide +kernel

private theorem box27686_3_gram136_run : box27686_3_gram135_left.bind (run row27686Orientation.signs 3 0xa973a451a051) = box27686_3_gram136_run0 :=
  box27686_3_gram136_run0_eq

private def box27686_3_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram136_run0 0 0 1 7 (-180027195607352) false).map Grid.toRows)
private def box27686_3_gram136_left : Option (Grid 12) := box27686_3_gram136_leftRows.map Grid.ofRows
private theorem box27686_3_gram136_left_eq : splitChild? row27686Orientation.signs box27686_3_gram136_run0 0 0 1 7 (-180027195607352) false = box27686_3_gram136_left := by decide +kernel

private def box27686_3_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram136_run0 0 0 1 7 (-180027195607352) true).map Grid.toRows)
private def box27686_3_gram136_right : Option (Grid 12) := box27686_3_gram136_rightRows.map Grid.ofRows
private theorem box27686_3_gram136_right_eq : splitChild? row27686Orientation.signs box27686_3_gram136_run0 0 0 1 7 (-180027195607352) true = box27686_3_gram136_right := by decide +kernel

private def box27686_3_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram136_left.bind (run row27686Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27686_3_gram137_run0 : Option (Grid 12) := box27686_3_gram137_run0Rows.map Grid.ofRows
private theorem box27686_3_gram137_run0_eq : (box27686_3_gram136_left.bind (run row27686Orientation.signs 1 0x3071)) = box27686_3_gram137_run0 := by decide +kernel

private theorem box27686_3_gram137_run : box27686_3_gram136_left.bind (run row27686Orientation.signs 1 0x3071) = box27686_3_gram137_run0 :=
  box27686_3_gram137_run0_eq

def box27686_3_gram137 : Tree 12 := .close 1 0x3071
private theorem box27686_3_gram137_checked : box27686_3_gram137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram136_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram137_run (by decide +kernel)

private def box27686_3_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram136_right.bind (run row27686Orientation.signs 28 0xb3989840974085a784a780a7879384939073703140319840974084a7437587a3879384935471735175a380a39073a341a041a47175417031))).map Grid.toRows)
private def box27686_3_gram138_run0 : Option (Grid 12) := box27686_3_gram138_run0Rows.map Grid.ofRows
private theorem box27686_3_gram138_run0_eq : (box27686_3_gram136_right.bind (run row27686Orientation.signs 28 0xb3989840974085a784a780a7879384939073703140319840974084a7437587a3879384935471735175a380a39073a341a041a47175417031)) = box27686_3_gram138_run0 := by decide +kernel

private theorem box27686_3_gram138_run : box27686_3_gram136_right.bind (run row27686Orientation.signs 28 0xb3989840974085a784a780a7879384939073703140319840974084a7437587a3879384935471735175a380a39073a341a041a47175417031) = box27686_3_gram138_run0 :=
  box27686_3_gram138_run0_eq

private def box27686_3_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram138_run0 0 0 3 7 (-17924140037887) false).map Grid.toRows)
private def box27686_3_gram138_left : Option (Grid 12) := box27686_3_gram138_leftRows.map Grid.ofRows
private theorem box27686_3_gram138_left_eq : splitChild? row27686Orientation.signs box27686_3_gram138_run0 0 0 3 7 (-17924140037887) false = box27686_3_gram138_left := by decide +kernel

private def box27686_3_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram138_run0 0 0 3 7 (-17924140037887) true).map Grid.toRows)
private def box27686_3_gram138_right : Option (Grid 12) := box27686_3_gram138_rightRows.map Grid.ofRows
private theorem box27686_3_gram138_right_eq : splitChild? row27686Orientation.signs box27686_3_gram138_run0 0 0 3 7 (-17924140037887) true = box27686_3_gram138_right := by decide +kernel

private def box27686_3_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram138_left.bind (run row27686Orientation.signs 17 0xb1a8ba98b1989174b1939783987391738173a970a940974073a887a3879390737031))).map Grid.toRows)
private def box27686_3_gram139_run0 : Option (Grid 12) := box27686_3_gram139_run0Rows.map Grid.ofRows
private theorem box27686_3_gram139_run0_eq : (box27686_3_gram138_left.bind (run row27686Orientation.signs 17 0xb1a8ba98b1989174b1939783987391738173a970a940974073a887a3879390737031)) = box27686_3_gram139_run0 := by decide +kernel

private theorem box27686_3_gram139_run : box27686_3_gram138_left.bind (run row27686Orientation.signs 17 0xb1a8ba98b1989174b1939783987391738173a970a940974073a887a3879390737031) = box27686_3_gram139_run0 :=
  box27686_3_gram139_run0_eq

def box27686_3_gram139 : Tree 12 := .close 17 0xb1a8ba98b1989174b1939783987391738173a970a940974073a887a3879390737031
private theorem box27686_3_gram139_checked : box27686_3_gram139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram138_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram139_run (by decide +kernel)

private def box27686_3_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram138_right.bind (run row27686Orientation.signs 7 0xa38787a5a37575a3879385737531))).map Grid.toRows)
private def box27686_3_gram140_run0 : Option (Grid 12) := box27686_3_gram140_run0Rows.map Grid.ofRows
private theorem box27686_3_gram140_run0_eq : (box27686_3_gram138_right.bind (run row27686Orientation.signs 7 0xa38787a5a37575a3879385737531)) = box27686_3_gram140_run0 := by decide +kernel

private theorem box27686_3_gram140_run : box27686_3_gram138_right.bind (run row27686Orientation.signs 7 0xa38787a5a37575a3879385737531) = box27686_3_gram140_run0 :=
  box27686_3_gram140_run0_eq

def box27686_3_gram140 : Tree 12 := .close 7 0xa38787a5a37575a3879385737531
private theorem box27686_3_gram140_checked : box27686_3_gram140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram138_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram140_run (by decide +kernel)

def box27686_3_gram138 : Tree 12 := .split 28 0xb3989840974085a784a780a7879384939073703140319840974084a7437587a3879384935471735175a380a39073a341a041a47175417031 3 7 (-17924140037887) box27686_3_gram139 box27686_3_gram140
private theorem box27686_3_gram138_checked : box27686_3_gram138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram136_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram138_run box27686_3_gram138_left_eq box27686_3_gram138_right_eq box27686_3_gram139_checked box27686_3_gram140_checked

def box27686_3_gram136 : Tree 12 := .split 3 0xa973a451a051 1 7 (-180027195607352) box27686_3_gram137 box27686_3_gram138
private theorem box27686_3_gram136_checked : box27686_3_gram136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram135_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram136_run box27686_3_gram136_left_eq box27686_3_gram136_right_eq box27686_3_gram137_checked box27686_3_gram138_checked

private def box27686_3_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram135_right.bind (run row27686Orientation.signs 1 0xa531))).map Grid.toRows)
private def box27686_3_gram141_run0 : Option (Grid 12) := box27686_3_gram141_run0Rows.map Grid.ofRows
private theorem box27686_3_gram141_run0_eq : (box27686_3_gram135_right.bind (run row27686Orientation.signs 1 0xa531)) = box27686_3_gram141_run0 := by decide +kernel

private theorem box27686_3_gram141_run : box27686_3_gram135_right.bind (run row27686Orientation.signs 1 0xa531) = box27686_3_gram141_run0 :=
  box27686_3_gram141_run0_eq

def box27686_3_gram141 : Tree 12 := .close 1 0xa531
private theorem box27686_3_gram141_checked : box27686_3_gram141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram135_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram141_run (by decide +kernel)

def box27686_3_gram135 : Tree 12 := .split 7 0x9870974087a380a3a07350737041 1 10 (180863021787637) box27686_3_gram136 box27686_3_gram141
private theorem box27686_3_gram135_checked : box27686_3_gram135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram134_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram135_run box27686_3_gram135_left_eq box27686_3_gram135_right_eq box27686_3_gram136_checked box27686_3_gram141_checked

private def box27686_3_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram134_right.bind (run row27686Orientation.signs 2 0x43755471))).map Grid.toRows)
private def box27686_3_gram142_run0 : Option (Grid 12) := box27686_3_gram142_run0Rows.map Grid.ofRows
private theorem box27686_3_gram142_run0_eq : (box27686_3_gram134_right.bind (run row27686Orientation.signs 2 0x43755471)) = box27686_3_gram142_run0 := by decide +kernel

private theorem box27686_3_gram142_run : box27686_3_gram134_right.bind (run row27686Orientation.signs 2 0x43755471) = box27686_3_gram142_run0 :=
  box27686_3_gram142_run0_eq

private def box27686_3_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram142_run0 0 0 3 7 (-13577571635840) false).map Grid.toRows)
private def box27686_3_gram142_left : Option (Grid 12) := box27686_3_gram142_leftRows.map Grid.ofRows
private theorem box27686_3_gram142_left_eq : splitChild? row27686Orientation.signs box27686_3_gram142_run0 0 0 3 7 (-13577571635840) false = box27686_3_gram142_left := by decide +kernel

private def box27686_3_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram142_run0 0 0 3 7 (-13577571635840) true).map Grid.toRows)
private def box27686_3_gram142_right : Option (Grid 12) := box27686_3_gram142_rightRows.map Grid.ofRows
private theorem box27686_3_gram142_right_eq : splitChild? row27686Orientation.signs box27686_3_gram142_run0 0 0 3 7 (-13577571635840) true = box27686_3_gram142_right := by decide +kernel

private def box27686_3_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram142_left.bind (run row27686Orientation.signs 9 0x9173974097419140403187a3914343717031))).map Grid.toRows)
private def box27686_3_gram143_run0 : Option (Grid 12) := box27686_3_gram143_run0Rows.map Grid.ofRows
private theorem box27686_3_gram143_run0_eq : (box27686_3_gram142_left.bind (run row27686Orientation.signs 9 0x9173974097419140403187a3914343717031)) = box27686_3_gram143_run0 := by decide +kernel

private theorem box27686_3_gram143_run : box27686_3_gram142_left.bind (run row27686Orientation.signs 9 0x9173974097419140403187a3914343717031) = box27686_3_gram143_run0 :=
  box27686_3_gram143_run0_eq

private def box27686_3_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram143_run0 0 0 1 7 (-133535555458156) false).map Grid.toRows)
private def box27686_3_gram143_left : Option (Grid 12) := box27686_3_gram143_leftRows.map Grid.ofRows
private theorem box27686_3_gram143_left_eq : splitChild? row27686Orientation.signs box27686_3_gram143_run0 0 0 1 7 (-133535555458156) false = box27686_3_gram143_left := by decide +kernel

private def box27686_3_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram143_run0 0 0 1 7 (-133535555458156) true).map Grid.toRows)
private def box27686_3_gram143_right : Option (Grid 12) := box27686_3_gram143_rightRows.map Grid.ofRows
private theorem box27686_3_gram143_right_eq : splitChild? row27686Orientation.signs box27686_3_gram143_run0 0 0 1 7 (-133535555458156) true = box27686_3_gram143_right := by decide +kernel

private def box27686_3_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram143_left.bind (run row27686Orientation.signs 20 0x809187939840974084a780a387938493917390739871a041504140319740a4715471437175417031))).map Grid.toRows)
private def box27686_3_gram144_run0 : Option (Grid 12) := box27686_3_gram144_run0Rows.map Grid.ofRows
private theorem box27686_3_gram144_run0_eq : (box27686_3_gram143_left.bind (run row27686Orientation.signs 20 0x809187939840974084a780a387938493917390739871a041504140319740a4715471437175417031)) = box27686_3_gram144_run0 := by decide +kernel

private theorem box27686_3_gram144_run : box27686_3_gram143_left.bind (run row27686Orientation.signs 20 0x809187939840974084a780a387938493917390739871a041504140319740a4715471437175417031) = box27686_3_gram144_run0 :=
  box27686_3_gram144_run0_eq

private def box27686_3_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram144_run0 0 0 1 10 (180863021787637) false).map Grid.toRows)
private def box27686_3_gram144_left : Option (Grid 12) := box27686_3_gram144_leftRows.map Grid.ofRows
private theorem box27686_3_gram144_left_eq : splitChild? row27686Orientation.signs box27686_3_gram144_run0 0 0 1 10 (180863021787637) false = box27686_3_gram144_left := by decide +kernel

private def box27686_3_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram144_run0 0 0 1 10 (180863021787637) true).map Grid.toRows)
private def box27686_3_gram144_right : Option (Grid 12) := box27686_3_gram144_rightRows.map Grid.ofRows
private theorem box27686_3_gram144_right_eq : splitChild? row27686Orientation.signs box27686_3_gram144_run0 0 0 1 10 (180863021787637) true = box27686_3_gram144_right := by decide +kernel

private def box27686_3_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram144_left.bind (run row27686Orientation.signs 32 0x75b375a3b793b783b753a341a4909740b3a973a970a9a9b8b7a8b375b573ba81b781a9409740b198b19390839873b7a8b39887a380a3a9839873a341a041984084a787a375a1a471a451a051a341))).map Grid.toRows)
private def box27686_3_gram145_run0 : Option (Grid 12) := box27686_3_gram145_run0Rows.map Grid.ofRows
private theorem box27686_3_gram145_run0_eq : (box27686_3_gram144_left.bind (run row27686Orientation.signs 32 0x75b375a3b793b783b753a341a4909740b3a973a970a9a9b8b7a8b375b573ba81b781a9409740b198b19390839873b7a8b39887a380a3a9839873a341a041984084a787a375a1a471a451a051a341)) = box27686_3_gram145_run0 := by decide +kernel

private def box27686_3_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram145_run0.bind (run row27686Orientation.signs 7 0x75b375a3b793b783b753a341a490))).map Grid.toRows)
private def box27686_3_gram145_run32 : Option (Grid 12) := box27686_3_gram145_run32Rows.map Grid.ofRows
private theorem box27686_3_gram145_run32_eq : (box27686_3_gram145_run0.bind (run row27686Orientation.signs 7 0x75b375a3b793b783b753a341a490)) = box27686_3_gram145_run32 := by decide +kernel

private theorem box27686_3_gram145_run : box27686_3_gram144_left.bind (run row27686Orientation.signs 39 0x75b375a3b793b783b753a341a4909740b3a973a970a9a9b8b7a8b375b573ba81b781a9409740b198b19390839873b7a8b39887a380a3a9839873a341a041984084a787a375a1a471a451a051a341) = box27686_3_gram145_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x75b375a3b793b783b753a341a4909740b3a973a970a9a9b8b7a8b375b573ba81b781a9409740b198b19390839873b7a8b39887a380a3a9839873a341a041984084a787a375a1a471a451a051a341 box27686_3_gram145_run0_eq (box27686_3_gram145_run32_eq)

def box27686_3_gram145 : Tree 12 := .close 39 0x75b375a3b793b783b753a341a4909740b3a973a970a9a9b8b7a8b375b573ba81b781a9409740b198b19390839873b7a8b39887a380a3a9839873a341a041984084a787a375a1a471a451a051a341
private theorem box27686_3_gram145_checked : box27686_3_gram145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram144_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram145_run (by decide +kernel)

private def box27686_3_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram144_right.bind (run row27686Orientation.signs 1 0xa531))).map Grid.toRows)
private def box27686_3_gram146_run0 : Option (Grid 12) := box27686_3_gram146_run0Rows.map Grid.ofRows
private theorem box27686_3_gram146_run0_eq : (box27686_3_gram144_right.bind (run row27686Orientation.signs 1 0xa531)) = box27686_3_gram146_run0 := by decide +kernel

private theorem box27686_3_gram146_run : box27686_3_gram144_right.bind (run row27686Orientation.signs 1 0xa531) = box27686_3_gram146_run0 :=
  box27686_3_gram146_run0_eq

def box27686_3_gram146 : Tree 12 := .close 1 0xa531
private theorem box27686_3_gram146_checked : box27686_3_gram146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram144_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram146_run (by decide +kernel)

def box27686_3_gram144 : Tree 12 := .split 20 0x809187939840974084a780a387938493917390739871a041504140319740a4715471437175417031 1 10 (180863021787637) box27686_3_gram145 box27686_3_gram146
private theorem box27686_3_gram144_checked : box27686_3_gram144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram143_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram144_run box27686_3_gram144_left_eq box27686_3_gram144_right_eq box27686_3_gram145_checked box27686_3_gram146_checked

private def box27686_3_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram143_right.bind (run row27686Orientation.signs 19 0x9840974080a38493809198718471a0417031403187a38793849391439871a471a37143717341))).map Grid.toRows)
private def box27686_3_gram147_run0 : Option (Grid 12) := box27686_3_gram147_run0Rows.map Grid.ofRows
private theorem box27686_3_gram147_run0_eq : (box27686_3_gram143_right.bind (run row27686Orientation.signs 19 0x9840974080a38493809198718471a0417031403187a38793849391439871a471a37143717341)) = box27686_3_gram147_run0 := by decide +kernel

private theorem box27686_3_gram147_run : box27686_3_gram143_right.bind (run row27686Orientation.signs 19 0x9840974080a38493809198718471a0417031403187a38793849391439871a471a37143717341) = box27686_3_gram147_run0 :=
  box27686_3_gram147_run0_eq

private def box27686_3_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram147_run0 0 0 1 10 (180847103173557) false).map Grid.toRows)
private def box27686_3_gram147_left : Option (Grid 12) := box27686_3_gram147_leftRows.map Grid.ofRows
private theorem box27686_3_gram147_left_eq : splitChild? row27686Orientation.signs box27686_3_gram147_run0 0 0 1 10 (180847103173557) false = box27686_3_gram147_left := by decide +kernel

private def box27686_3_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram147_run0 0 0 1 10 (180847103173557) true).map Grid.toRows)
private def box27686_3_gram147_right : Option (Grid 12) := box27686_3_gram147_rightRows.map Grid.ofRows
private theorem box27686_3_gram147_right_eq : splitChild? row27686Orientation.signs box27686_3_gram147_run0 0 0 1 10 (180847103173557) true = box27686_3_gram147_right := by decide +kernel

private def box27686_3_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram147_left.bind (run row27686Orientation.signs 5 0xb398987387a3a341a471))).map Grid.toRows)
private def box27686_3_gram148_run0 : Option (Grid 12) := box27686_3_gram148_run0Rows.map Grid.ofRows
private theorem box27686_3_gram148_run0_eq : (box27686_3_gram147_left.bind (run row27686Orientation.signs 5 0xb398987387a3a341a471)) = box27686_3_gram148_run0 := by decide +kernel

private theorem box27686_3_gram148_run : box27686_3_gram147_left.bind (run row27686Orientation.signs 5 0xb398987387a3a341a471) = box27686_3_gram148_run0 :=
  box27686_3_gram148_run0_eq

private def box27686_3_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram148_run0 0 0 1 7 (-121703688875785) false).map Grid.toRows)
private def box27686_3_gram148_left : Option (Grid 12) := box27686_3_gram148_leftRows.map Grid.ofRows
private theorem box27686_3_gram148_left_eq : splitChild? row27686Orientation.signs box27686_3_gram148_run0 0 0 1 7 (-121703688875785) false = box27686_3_gram148_left := by decide +kernel

private def box27686_3_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram148_run0 0 0 1 7 (-121703688875785) true).map Grid.toRows)
private def box27686_3_gram148_right : Option (Grid 12) := box27686_3_gram148_rightRows.map Grid.ofRows
private theorem box27686_3_gram148_right_eq : splitChild? row27686Orientation.signs box27686_3_gram148_run0 0 0 1 7 (-121703688875785) true = box27686_3_gram148_right := by decide +kernel

private def box27686_3_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram148_left.bind (run row27686Orientation.signs 18 0x73a9a9b8a9739873ba81a9409740b19887a3b193a983978398739143a371437173417031))).map Grid.toRows)
private def box27686_3_gram149_run0 : Option (Grid 12) := box27686_3_gram149_run0Rows.map Grid.ofRows
private theorem box27686_3_gram149_run0_eq : (box27686_3_gram148_left.bind (run row27686Orientation.signs 18 0x73a9a9b8a9739873ba81a9409740b19887a3b193a983978398739143a371437173417031)) = box27686_3_gram149_run0 := by decide +kernel

private theorem box27686_3_gram149_run : box27686_3_gram148_left.bind (run row27686Orientation.signs 18 0x73a9a9b8a9739873ba81a9409740b19887a3b193a983978398739143a371437173417031) = box27686_3_gram149_run0 :=
  box27686_3_gram149_run0_eq

def box27686_3_gram149 : Tree 12 := .close 18 0x73a9a9b8a9739873ba81a9409740b19887a3b193a983978398739143a371437173417031
private theorem box27686_3_gram149_checked : box27686_3_gram149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram148_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram149_run (by decide +kernel)

private def box27686_3_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram148_right.bind (run row27686Orientation.signs 20 0x52b6b2a3b573a2735273ba81b7813270b7a8b398b19887a38793b1939873917375a1a37173417031))).map Grid.toRows)
private def box27686_3_gram150_run0 : Option (Grid 12) := box27686_3_gram150_run0Rows.map Grid.ofRows
private theorem box27686_3_gram150_run0_eq : (box27686_3_gram148_right.bind (run row27686Orientation.signs 20 0x52b6b2a3b573a2735273ba81b7813270b7a8b398b19887a38793b1939873917375a1a37173417031)) = box27686_3_gram150_run0 := by decide +kernel

private theorem box27686_3_gram150_run : box27686_3_gram148_right.bind (run row27686Orientation.signs 20 0x52b6b2a3b573a2735273ba81b7813270b7a8b398b19887a38793b1939873917375a1a37173417031) = box27686_3_gram150_run0 :=
  box27686_3_gram150_run0_eq

def box27686_3_gram150 : Tree 12 := .close 20 0x52b6b2a3b573a2735273ba81b7813270b7a8b398b19887a38793b1939873917375a1a37173417031
private theorem box27686_3_gram150_checked : box27686_3_gram150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram148_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram150_run (by decide +kernel)

def box27686_3_gram148 : Tree 12 := .split 5 0xb398987387a3a341a471 1 7 (-121703688875785) box27686_3_gram149 box27686_3_gram150
private theorem box27686_3_gram148_checked : box27686_3_gram148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram147_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram148_run box27686_3_gram148_left_eq box27686_3_gram148_right_eq box27686_3_gram149_checked box27686_3_gram150_checked

private def box27686_3_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram147_right.bind (run row27686Orientation.signs 1 0xa531))).map Grid.toRows)
private def box27686_3_gram151_run0 : Option (Grid 12) := box27686_3_gram151_run0Rows.map Grid.ofRows
private theorem box27686_3_gram151_run0_eq : (box27686_3_gram147_right.bind (run row27686Orientation.signs 1 0xa531)) = box27686_3_gram151_run0 := by decide +kernel

private theorem box27686_3_gram151_run : box27686_3_gram147_right.bind (run row27686Orientation.signs 1 0xa531) = box27686_3_gram151_run0 :=
  box27686_3_gram151_run0_eq

def box27686_3_gram151 : Tree 12 := .close 1 0xa531
private theorem box27686_3_gram151_checked : box27686_3_gram151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram147_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram151_run (by decide +kernel)

def box27686_3_gram147 : Tree 12 := .split 19 0x9840974080a38493809198718471a0417031403187a38793849391439871a471a37143717341 1 10 (180847103173557) box27686_3_gram148 box27686_3_gram151
private theorem box27686_3_gram147_checked : box27686_3_gram147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram143_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram147_run box27686_3_gram147_left_eq box27686_3_gram147_right_eq box27686_3_gram148_checked box27686_3_gram151_checked

def box27686_3_gram143 : Tree 12 := .split 9 0x9173974097419140403187a3914343717031 1 7 (-133535555458156) box27686_3_gram144 box27686_3_gram147
private theorem box27686_3_gram143_checked : box27686_3_gram143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram142_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram143_run box27686_3_gram143_left_eq box27686_3_gram143_right_eq box27686_3_gram144_checked box27686_3_gram147_checked

private def box27686_3_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram142_right.bind (run row27686Orientation.signs 8 0xa953954095415073547187a375a37031))).map Grid.toRows)
private def box27686_3_gram152_run0 : Option (Grid 12) := box27686_3_gram152_run0Rows.map Grid.ofRows
private theorem box27686_3_gram152_run0_eq : (box27686_3_gram142_right.bind (run row27686Orientation.signs 8 0xa953954095415073547187a375a37031)) = box27686_3_gram152_run0 := by decide +kernel

private theorem box27686_3_gram152_run : box27686_3_gram142_right.bind (run row27686Orientation.signs 8 0xa953954095415073547187a375a37031) = box27686_3_gram152_run0 :=
  box27686_3_gram152_run0_eq

private def box27686_3_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram152_run0 0 0 1 7 (-133535555458156) false).map Grid.toRows)
private def box27686_3_gram152_left : Option (Grid 12) := box27686_3_gram152_leftRows.map Grid.ofRows
private theorem box27686_3_gram152_left_eq : splitChild? row27686Orientation.signs box27686_3_gram152_run0 0 0 1 7 (-133535555458156) false = box27686_3_gram152_left := by decide +kernel

private def box27686_3_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram152_run0 0 0 1 7 (-133535555458156) true).map Grid.toRows)
private def box27686_3_gram152_right : Option (Grid 12) := box27686_3_gram152_rightRows.map Grid.ofRows
private theorem box27686_3_gram152_right_eq : splitChild? row27686Orientation.signs box27686_3_gram152_run0 0 0 1 7 (-133535555458156) true = box27686_3_gram152_right := by decide +kernel

private def box27686_3_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram152_left.bind (run row27686Orientation.signs 32 0xb397b387b753b3a9a9b8b7a8b3758793a9739873b573ba81b78153719740b7a8b398b198705487a375a38793b19398739173a35140319740b398b37543757054b7839873b57390735073547153714031b7a8b398437587a375a38793b7839873a3519840974084938471547153714031984084a7437587a375a387938493a3519870a9409740a0738073a47154715371974175317031))).map Grid.toRows)
private def box27686_3_gram153_run0 : Option (Grid 12) := box27686_3_gram153_run0Rows.map Grid.ofRows
private theorem box27686_3_gram153_run0_eq : (box27686_3_gram152_left.bind (run row27686Orientation.signs 32 0xb397b387b753b3a9a9b8b7a8b3758793a9739873b573ba81b78153719740b7a8b398b198705487a375a38793b19398739173a35140319740b398b37543757054b7839873b57390735073547153714031b7a8b398437587a375a38793b7839873a3519840974084938471547153714031984084a7437587a375a387938493a3519870a9409740a0738073a47154715371974175317031)) = box27686_3_gram153_run0 := by decide +kernel

private def box27686_3_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram153_run0.bind (run row27686Orientation.signs 32 0xb397b387b753b3a9a9b8b7a8b3758793a9739873b573ba81b78153719740b7a8b398b198705487a375a38793b19398739173a35140319740b398b37543757054b7839873b57390735073547153714031b7a8b3984375))).map Grid.toRows)
private def box27686_3_gram153_run32 : Option (Grid 12) := box27686_3_gram153_run32Rows.map Grid.ofRows
private theorem box27686_3_gram153_run32_eq : (box27686_3_gram153_run0.bind (run row27686Orientation.signs 32 0xb397b387b753b3a9a9b8b7a8b3758793a9739873b573ba81b78153719740b7a8b398b198705487a375a38793b19398739173a35140319740b398b37543757054b7839873b57390735073547153714031b7a8b3984375)) = box27686_3_gram153_run32 := by decide +kernel

private def box27686_3_gram153_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram153_run32.bind (run row27686Orientation.signs 11 0xb397b387b753b3a9a9b8b7a8b3758793a9739873b573))).map Grid.toRows)
private def box27686_3_gram153_run64 : Option (Grid 12) := box27686_3_gram153_run64Rows.map Grid.ofRows
private theorem box27686_3_gram153_run64_eq : (box27686_3_gram153_run32.bind (run row27686Orientation.signs 11 0xb397b387b753b3a9a9b8b7a8b3758793a9739873b573)) = box27686_3_gram153_run64 := by decide +kernel

private theorem box27686_3_gram153_run : box27686_3_gram152_left.bind (run row27686Orientation.signs 75 0xb397b387b753b3a9a9b8b7a8b3758793a9739873b573ba81b78153719740b7a8b398b198705487a375a38793b19398739173a35140319740b398b37543757054b7839873b57390735073547153714031b7a8b398437587a375a38793b7839873a3519840974084938471547153714031984084a7437587a375a387938493a3519870a9409740a0738073a47154715371974175317031) = box27686_3_gram153_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0xb397b387b753b3a9a9b8b7a8b3758793a9739873b573ba81b78153719740b7a8b398b198705487a375a38793b19398739173a35140319740b398b37543757054b7839873b57390735073547153714031b7a8b398437587a375a38793b7839873a3519840974084938471547153714031984084a7437587a375a387938493a3519870a9409740a0738073a47154715371974175317031 box27686_3_gram153_run0_eq (run_from_eq row27686Orientation.signs 32 11 0xb397b387b753b3a9a9b8b7a8b3758793a9739873b573ba81b78153719740b7a8b398b198705487a375a38793b19398739173a35140319740b398b37543757054b7839873b57390735073547153714031b7a8b3984375 box27686_3_gram153_run32_eq (box27686_3_gram153_run64_eq))

def box27686_3_gram153 : Tree 12 := .close 75 0xb397b387b753b3a9a9b8b7a8b3758793a9739873b573ba81b78153719740b7a8b398b198705487a375a38793b19398739173a35140319740b398b37543757054b7839873b57390735073547153714031b7a8b398437587a375a38793b7839873a3519840974084938471547153714031984084a7437587a375a387938493a3519870a9409740a0738073a47154715371974175317031
private theorem box27686_3_gram153_checked : box27686_3_gram153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram152_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram153_run (by decide +kernel)

private def box27686_3_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram152_right.bind (run row27686Orientation.signs 9 0x879384939871917340319740437197417031))).map Grid.toRows)
private def box27686_3_gram154_run0 : Option (Grid 12) := box27686_3_gram154_run0Rows.map Grid.ofRows
private theorem box27686_3_gram154_run0_eq : (box27686_3_gram152_right.bind (run row27686Orientation.signs 9 0x879384939871917340319740437197417031)) = box27686_3_gram154_run0 := by decide +kernel

private theorem box27686_3_gram154_run : box27686_3_gram152_right.bind (run row27686Orientation.signs 9 0x879384939871917340319740437197417031) = box27686_3_gram154_run0 :=
  box27686_3_gram154_run0_eq

private def box27686_3_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram154_run0 0 0 1 10 (180863021787637) false).map Grid.toRows)
private def box27686_3_gram154_left : Option (Grid 12) := box27686_3_gram154_leftRows.map Grid.ofRows
private theorem box27686_3_gram154_left_eq : splitChild? row27686Orientation.signs box27686_3_gram154_run0 0 0 1 10 (180863021787637) false = box27686_3_gram154_left := by decide +kernel

private def box27686_3_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram154_run0 0 0 1 10 (180863021787637) true).map Grid.toRows)
private def box27686_3_gram154_right : Option (Grid 12) := box27686_3_gram154_rightRows.map Grid.ofRows
private theorem box27686_3_gram154_right_eq : splitChild? row27686Orientation.signs box27686_3_gram154_run0 0 0 1 10 (180863021787637) true = box27686_3_gram154_right := by decide +kernel

private def box27686_3_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram154_left.bind (run row27686Orientation.signs 11 0x9840847180a38793a341a041984084a780a3a471a051))).map Grid.toRows)
private def box27686_3_gram155_run0 : Option (Grid 12) := box27686_3_gram155_run0Rows.map Grid.ofRows
private theorem box27686_3_gram155_run0_eq : (box27686_3_gram154_left.bind (run row27686Orientation.signs 11 0x9840847180a38793a341a041984084a780a3a471a051)) = box27686_3_gram155_run0 := by decide +kernel

private theorem box27686_3_gram155_run : box27686_3_gram154_left.bind (run row27686Orientation.signs 11 0x9840847180a38793a341a041984084a780a3a471a051) = box27686_3_gram155_run0 :=
  box27686_3_gram155_run0_eq

private def box27686_3_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram155_run0 0 0 3 7 (-1460664603161) false).map Grid.toRows)
private def box27686_3_gram155_left : Option (Grid 12) := box27686_3_gram155_leftRows.map Grid.ofRows
private theorem box27686_3_gram155_left_eq : splitChild? row27686Orientation.signs box27686_3_gram155_run0 0 0 3 7 (-1460664603161) false = box27686_3_gram155_left := by decide +kernel

private def box27686_3_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram155_run0 0 0 3 7 (-1460664603161) true).map Grid.toRows)
private def box27686_3_gram155_right : Option (Grid 12) := box27686_3_gram155_rightRows.map Grid.ofRows
private theorem box27686_3_gram155_right_eq : splitChild? row27686Orientation.signs box27686_3_gram155_run0 0 0 3 7 (-1460664603161) true = box27686_3_gram155_right := by decide +kernel

private def box27686_3_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram155_left.bind (run row27686Orientation.signs 29 0x52b6b265b573b273b7a8ba81b781b398b1988793b1939873917381739740b39887a38793987352739073a34140313270974087a375a343717031))).map Grid.toRows)
private def box27686_3_gram156_run0 : Option (Grid 12) := box27686_3_gram156_run0Rows.map Grid.ofRows
private theorem box27686_3_gram156_run0_eq : (box27686_3_gram155_left.bind (run row27686Orientation.signs 29 0x52b6b265b573b273b7a8ba81b781b398b1988793b1939873917381739740b39887a38793987352739073a34140313270974087a375a343717031)) = box27686_3_gram156_run0 := by decide +kernel

private theorem box27686_3_gram156_run : box27686_3_gram155_left.bind (run row27686Orientation.signs 29 0x52b6b265b573b273b7a8ba81b781b398b1988793b1939873917381739740b39887a38793987352739073a34140313270974087a375a343717031) = box27686_3_gram156_run0 :=
  box27686_3_gram156_run0_eq

def box27686_3_gram156 : Tree 12 := .close 29 0x52b6b265b573b273b7a8ba81b781b398b1988793b1939873917381739740b39887a38793987352739073a34140313270974087a375a343717031
private theorem box27686_3_gram156_checked : box27686_3_gram156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram155_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram156_run (by decide +kernel)

private def box27686_3_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram155_right.bind (run row27686Orientation.signs 11 0xb783b7a8b3988793978398733270974087a390737031))).map Grid.toRows)
private def box27686_3_gram157_run0 : Option (Grid 12) := box27686_3_gram157_run0Rows.map Grid.ofRows
private theorem box27686_3_gram157_run0_eq : (box27686_3_gram155_right.bind (run row27686Orientation.signs 11 0xb783b7a8b3988793978398733270974087a390737031)) = box27686_3_gram157_run0 := by decide +kernel

private theorem box27686_3_gram157_run : box27686_3_gram155_right.bind (run row27686Orientation.signs 11 0xb783b7a8b3988793978398733270974087a390737031) = box27686_3_gram157_run0 :=
  box27686_3_gram157_run0_eq

private def box27686_3_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram157_run0 0 0 1 7 (-121703688875785) false).map Grid.toRows)
private def box27686_3_gram157_left : Option (Grid 12) := box27686_3_gram157_leftRows.map Grid.ofRows
private theorem box27686_3_gram157_left_eq : splitChild? row27686Orientation.signs box27686_3_gram157_run0 0 0 1 7 (-121703688875785) false = box27686_3_gram157_left := by decide +kernel

private def box27686_3_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram157_run0 0 0 1 7 (-121703688875785) true).map Grid.toRows)
private def box27686_3_gram157_right : Option (Grid 12) := box27686_3_gram157_rightRows.map Grid.ofRows
private theorem box27686_3_gram157_right_eq : splitChild? row27686Orientation.signs box27686_3_gram157_run0 0 0 1 7 (-121703688875785) true = box27686_3_gram157_right := by decide +kernel

private def box27686_3_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram157_left.bind (run row27686Orientation.signs 15 0x85b995b885a775a387939873b57395738573974087a375a1a37175317031))).map Grid.toRows)
private def box27686_3_gram158_run0 : Option (Grid 12) := box27686_3_gram158_run0Rows.map Grid.ofRows
private theorem box27686_3_gram158_run0_eq : (box27686_3_gram157_left.bind (run row27686Orientation.signs 15 0x85b995b885a775a387939873b57395738573974087a375a1a37175317031)) = box27686_3_gram158_run0 := by decide +kernel

private theorem box27686_3_gram158_run : box27686_3_gram157_left.bind (run row27686Orientation.signs 15 0x85b995b885a775a387939873b57395738573974087a375a1a37175317031) = box27686_3_gram158_run0 :=
  box27686_3_gram158_run0_eq

def box27686_3_gram158 : Tree 12 := .close 15 0x85b995b885a775a387939873b57395738573974087a375a1a37175317031
private theorem box27686_3_gram158_checked : box27686_3_gram158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram157_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram158_run (by decide +kernel)

private def box27686_3_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram157_right.bind (run row27686Orientation.signs 30 0xb753b562b7327532b7a8b39852b6b265b2a39873b573a2735273ba32537132709740b7a8b375b26587a375a3b573a2735273907375a1a37153717031))).map Grid.toRows)
private def box27686_3_gram159_run0 : Option (Grid 12) := box27686_3_gram159_run0Rows.map Grid.ofRows
private theorem box27686_3_gram159_run0_eq : (box27686_3_gram157_right.bind (run row27686Orientation.signs 30 0xb753b562b7327532b7a8b39852b6b265b2a39873b573a2735273ba32537132709740b7a8b375b26587a375a3b573a2735273907375a1a37153717031)) = box27686_3_gram159_run0 := by decide +kernel

private theorem box27686_3_gram159_run : box27686_3_gram157_right.bind (run row27686Orientation.signs 30 0xb753b562b7327532b7a8b39852b6b265b2a39873b573a2735273ba32537132709740b7a8b375b26587a375a3b573a2735273907375a1a37153717031) = box27686_3_gram159_run0 :=
  box27686_3_gram159_run0_eq

def box27686_3_gram159 : Tree 12 := .close 30 0xb753b562b7327532b7a8b39852b6b265b2a39873b573a2735273ba32537132709740b7a8b375b26587a375a3b573a2735273907375a1a37153717031
private theorem box27686_3_gram159_checked : box27686_3_gram159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram157_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram159_run (by decide +kernel)

def box27686_3_gram157 : Tree 12 := .split 11 0xb783b7a8b3988793978398733270974087a390737031 1 7 (-121703688875785) box27686_3_gram158 box27686_3_gram159
private theorem box27686_3_gram157_checked : box27686_3_gram157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram155_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram157_run box27686_3_gram157_left_eq box27686_3_gram157_right_eq box27686_3_gram158_checked box27686_3_gram159_checked

def box27686_3_gram155 : Tree 12 := .split 11 0x9840847180a38793a341a041984084a780a3a471a051 3 7 (-1460664603161) box27686_3_gram156 box27686_3_gram157
private theorem box27686_3_gram155_checked : box27686_3_gram155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram154_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram155_run box27686_3_gram155_left_eq box27686_3_gram155_right_eq box27686_3_gram156_checked box27686_3_gram157_checked

private def box27686_3_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram154_right.bind (run row27686Orientation.signs 1 0xa531))).map Grid.toRows)
private def box27686_3_gram160_run0 : Option (Grid 12) := box27686_3_gram160_run0Rows.map Grid.ofRows
private theorem box27686_3_gram160_run0_eq : (box27686_3_gram154_right.bind (run row27686Orientation.signs 1 0xa531)) = box27686_3_gram160_run0 := by decide +kernel

private theorem box27686_3_gram160_run : box27686_3_gram154_right.bind (run row27686Orientation.signs 1 0xa531) = box27686_3_gram160_run0 :=
  box27686_3_gram160_run0_eq

def box27686_3_gram160 : Tree 12 := .close 1 0xa531
private theorem box27686_3_gram160_checked : box27686_3_gram160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram154_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram160_run (by decide +kernel)

def box27686_3_gram154 : Tree 12 := .split 9 0x879384939871917340319740437197417031 1 10 (180863021787637) box27686_3_gram155 box27686_3_gram160
private theorem box27686_3_gram154_checked : box27686_3_gram154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram152_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram154_run box27686_3_gram154_left_eq box27686_3_gram154_right_eq box27686_3_gram155_checked box27686_3_gram160_checked

def box27686_3_gram152 : Tree 12 := .split 8 0xa953954095415073547187a375a37031 1 7 (-133535555458156) box27686_3_gram153 box27686_3_gram154
private theorem box27686_3_gram152_checked : box27686_3_gram152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram142_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram152_run box27686_3_gram152_left_eq box27686_3_gram152_right_eq box27686_3_gram153_checked box27686_3_gram154_checked

def box27686_3_gram142 : Tree 12 := .split 2 0x43755471 3 7 (-13577571635840) box27686_3_gram143 box27686_3_gram152
private theorem box27686_3_gram142_checked : box27686_3_gram142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram134_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram142_run box27686_3_gram142_left_eq box27686_3_gram142_right_eq box27686_3_gram143_checked box27686_3_gram152_checked

def box27686_3_gram134 : Tree 12 := .split 3 0x75a3a451a351 1 7 (-157199288622897) box27686_3_gram135 box27686_3_gram142
theorem box27686_3_gram134_checked : box27686_3_gram134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram94_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram134_run box27686_3_gram134_left_eq box27686_3_gram134_right_eq box27686_3_gram135_checked box27686_3_gram142_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
