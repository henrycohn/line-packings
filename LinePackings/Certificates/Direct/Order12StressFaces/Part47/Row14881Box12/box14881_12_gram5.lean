module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box12.Bounds

/-! # Gram checks for row 14881 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box14881_12_gram5_run : box14881_12_gram4_left.bind (run row14881Orientation.signs 0 0x0) = box14881_12_gram4_left :=
  run_from_zero row14881Orientation.signs 0 box14881_12_gram4_left

private def box14881_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram4_left 0 0 3 11 (-94172866084889) false).map Grid.toRows)
private def box14881_12_gram5_left : Option (Grid 12) := box14881_12_gram5_leftRows.map Grid.ofRows
private theorem box14881_12_gram5_left_eq : splitChild? row14881Orientation.signs box14881_12_gram4_left 0 0 3 11 (-94172866084889) false = box14881_12_gram5_left := by decide +kernel

private def box14881_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram4_left 0 0 3 11 (-94172866084889) true).map Grid.toRows)
private def box14881_12_gram5_right : Option (Grid 12) := box14881_12_gram5_rightRows.map Grid.ofRows
private theorem box14881_12_gram5_right_eq : splitChild? row14881Orientation.signs box14881_12_gram4_left 0 0 3 11 (-94172866084889) true = box14881_12_gram5_right := by decide +kernel

private theorem box14881_12_gram6_run : box14881_12_gram5_left.bind (run row14881Orientation.signs 0 0x0) = box14881_12_gram5_left :=
  run_from_zero row14881Orientation.signs 0 box14881_12_gram5_left

private def box14881_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram5_left 0 0 1 11 (66394991379290) false).map Grid.toRows)
private def box14881_12_gram6_left : Option (Grid 12) := box14881_12_gram6_leftRows.map Grid.ofRows
private theorem box14881_12_gram6_left_eq : splitChild? row14881Orientation.signs box14881_12_gram5_left 0 0 1 11 (66394991379290) false = box14881_12_gram6_left := by decide +kernel

private def box14881_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram5_left 0 0 1 11 (66394991379290) true).map Grid.toRows)
private def box14881_12_gram6_right : Option (Grid 12) := box14881_12_gram6_rightRows.map Grid.ofRows
private theorem box14881_12_gram6_right_eq : splitChild? row14881Orientation.signs box14881_12_gram5_left 0 0 1 11 (66394991379290) true = box14881_12_gram6_right := by decide +kernel

private def box14881_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram6_left.bind (run row14881Orientation.signs 9 0xb031b130b097b987b387978387b1b081b041))).map Grid.toRows)
private def box14881_12_gram7_run0 : Option (Grid 12) := box14881_12_gram7_run0Rows.map Grid.ofRows
private theorem box14881_12_gram7_run0_eq : (box14881_12_gram6_left.bind (run row14881Orientation.signs 9 0xb031b130b097b987b387978387b1b081b041)) = box14881_12_gram7_run0 := by decide +kernel

private theorem box14881_12_gram7_run : box14881_12_gram6_left.bind (run row14881Orientation.signs 9 0xb031b130b097b987b387978387b1b081b041) = box14881_12_gram7_run0 :=
  box14881_12_gram7_run0_eq

def box14881_12_gram7 : Tree 12 := .close 9 0xb031b130b097b987b387978387b1b081b041
private theorem box14881_12_gram7_checked : box14881_12_gram7.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box14881_12_gram7_run (by decide +kernel)

private theorem box14881_12_gram8_run : box14881_12_gram6_right.bind (run row14881Orientation.signs 0 0x0) = box14881_12_gram6_right :=
  run_from_zero row14881Orientation.signs 0 box14881_12_gram6_right

private def box14881_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram6_right 0 0 3 11 (-113242480058848) false).map Grid.toRows)
private def box14881_12_gram8_left : Option (Grid 12) := box14881_12_gram8_leftRows.map Grid.ofRows
private theorem box14881_12_gram8_left_eq : splitChild? row14881Orientation.signs box14881_12_gram6_right 0 0 3 11 (-113242480058848) false = box14881_12_gram8_left := by decide +kernel

private def box14881_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram6_right 0 0 3 11 (-113242480058848) true).map Grid.toRows)
private def box14881_12_gram8_right : Option (Grid 12) := box14881_12_gram8_rightRows.map Grid.ofRows
private theorem box14881_12_gram8_right_eq : splitChild? row14881Orientation.signs box14881_12_gram6_right 0 0 3 11 (-113242480058848) true = box14881_12_gram8_right := by decide +kernel

private def box14881_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram8_left.bind (run row14881Orientation.signs 32 0x9276967596a492b39532653264324281432194b084b092b042b032b021b0948072304230213072b964a932b882b5b2859675637592b390b343b2b0826532408194b084b092b082b042b032b0948032b882b5b2856592408184b092b082b082b5b2534081b2509230321090b3b05221b0215051b86397b09795b370939783817351738073507350b275b853b896b787b3b093b983))).map Grid.toRows)
private def box14881_12_gram9_run0 : Option (Grid 12) := box14881_12_gram9_run0Rows.map Grid.ofRows
private theorem box14881_12_gram9_run0_eq : (box14881_12_gram8_left.bind (run row14881Orientation.signs 32 0x9276967596a492b39532653264324281432194b084b092b042b032b021b0948072304230213072b964a932b882b5b2859675637592b390b343b2b0826532408194b084b092b082b042b032b0948032b882b5b2856592408184b092b082b082b5b2534081b2509230321090b3b05221b0215051b86397b09795b370939783817351738073507350b275b853b896b787b3b093b983)) = box14881_12_gram9_run0 := by decide +kernel

private def box14881_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram9_run0.bind (run row14881Orientation.signs 32 0x9276967596a492b39532653264324281432194b084b092b042b032b021b0948072304230213072b964a932b882b5b2859675637592b390b343b2b0826532408194b084b092b082b042b032b0948032b882b5b285))).map Grid.toRows)
private def box14881_12_gram9_run32 : Option (Grid 12) := box14881_12_gram9_run32Rows.map Grid.ofRows
private theorem box14881_12_gram9_run32_eq : (box14881_12_gram9_run0.bind (run row14881Orientation.signs 32 0x9276967596a492b39532653264324281432194b084b092b042b032b021b0948072304230213072b964a932b882b5b2859675637592b390b343b2b0826532408194b084b092b082b042b032b0948032b882b5b285)) = box14881_12_gram9_run32 := by decide +kernel

private def box14881_12_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram9_run32.bind (run row14881Orientation.signs 10 0x9276967596a492b39532653264324281432194b0))).map Grid.toRows)
private def box14881_12_gram9_run64 : Option (Grid 12) := box14881_12_gram9_run64Rows.map Grid.ofRows
private theorem box14881_12_gram9_run64_eq : (box14881_12_gram9_run32.bind (run row14881Orientation.signs 10 0x9276967596a492b39532653264324281432194b0)) = box14881_12_gram9_run64 := by decide +kernel

private theorem box14881_12_gram9_run : box14881_12_gram8_left.bind (run row14881Orientation.signs 74 0x9276967596a492b39532653264324281432194b084b092b042b032b021b0948072304230213072b964a932b882b5b2859675637592b390b343b2b0826532408194b084b092b082b042b032b0948032b882b5b2856592408184b092b082b082b5b2534081b2509230321090b3b05221b0215051b86397b09795b370939783817351738073507350b275b853b896b787b3b093b983) = box14881_12_gram9_run64 :=
  run_from_eq row14881Orientation.signs 32 42 0x9276967596a492b39532653264324281432194b084b092b042b032b021b0948072304230213072b964a932b882b5b2859675637592b390b343b2b0826532408194b084b092b082b042b032b0948032b882b5b2856592408184b092b082b082b5b2534081b2509230321090b3b05221b0215051b86397b09795b370939783817351738073507350b275b853b896b787b3b093b983 box14881_12_gram9_run0_eq (run_from_eq row14881Orientation.signs 32 10 0x9276967596a492b39532653264324281432194b084b092b042b032b021b0948072304230213072b964a932b882b5b2859675637592b390b343b2b0826532408194b084b092b082b042b032b0948032b882b5b285 box14881_12_gram9_run32_eq (box14881_12_gram9_run64_eq))

def box14881_12_gram9 : Tree 12 := .close 74 0x9276967596a492b39532653264324281432194b084b092b042b032b021b0948072304230213072b964a932b882b5b2859675637592b390b343b2b0826532408194b084b092b082b042b032b0948032b882b5b2856592408184b092b082b082b5b2534081b2509230321090b3b05221b0215051b86397b09795b370939783817351738073507350b275b853b896b787b3b093b983
private theorem box14881_12_gram9_checked : box14881_12_gram9.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box14881_12_gram9_run (by decide +kernel)

private def box14881_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram8_right.bind (run row14881Orientation.signs 16 0x94b09480b08140818193917396b7b09770939783807353b8928587b395b3b983))).map Grid.toRows)
private def box14881_12_gram10_run0 : Option (Grid 12) := box14881_12_gram10_run0Rows.map Grid.ofRows
private theorem box14881_12_gram10_run0_eq : (box14881_12_gram8_right.bind (run row14881Orientation.signs 16 0x94b09480b08140818193917396b7b09770939783807353b8928587b395b3b983)) = box14881_12_gram10_run0 := by decide +kernel

private theorem box14881_12_gram10_run : box14881_12_gram8_right.bind (run row14881Orientation.signs 16 0x94b09480b08140818193917396b7b09770939783807353b8928587b395b3b983) = box14881_12_gram10_run0 :=
  box14881_12_gram10_run0_eq

private def box14881_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram10_run0 0 0 1 11 (83765404809348) false).map Grid.toRows)
private def box14881_12_gram10_left : Option (Grid 12) := box14881_12_gram10_leftRows.map Grid.ofRows
private theorem box14881_12_gram10_left_eq : splitChild? row14881Orientation.signs box14881_12_gram10_run0 0 0 1 11 (83765404809348) false = box14881_12_gram10_left := by decide +kernel

private def box14881_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram10_run0 0 0 1 11 (83765404809348) true).map Grid.toRows)
private def box14881_12_gram10_right : Option (Grid 12) := box14881_12_gram10_rightRows.map Grid.ofRows
private theorem box14881_12_gram10_right_eq : splitChild? row14881Orientation.signs box14881_12_gram10_run0 0 0 1 11 (83765404809348) true = box14881_12_gram10_right := by decide +kernel

private def box14881_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram10_left.bind (run row14881Orientation.signs 3 0x30b1b031b081))).map Grid.toRows)
private def box14881_12_gram11_run0 : Option (Grid 12) := box14881_12_gram11_run0Rows.map Grid.ofRows
private theorem box14881_12_gram11_run0_eq : (box14881_12_gram10_left.bind (run row14881Orientation.signs 3 0x30b1b031b081)) = box14881_12_gram11_run0 := by decide +kernel

private theorem box14881_12_gram11_run : box14881_12_gram10_left.bind (run row14881Orientation.signs 3 0x30b1b031b081) = box14881_12_gram11_run0 :=
  box14881_12_gram11_run0_eq

def box14881_12_gram11 : Tree 12 := .close 3 0x30b1b031b081
private theorem box14881_12_gram11_checked : box14881_12_gram11.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box14881_12_gram11_run (by decide +kernel)

private def box14881_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram10_right.bind (run row14881Orientation.signs 32 0x846242b1846186418621213064a932b896b786b794a682b561b421b44263b653b25343b265326432613242b132b0213064a932b896b782b56375b653b25343b2653242b132b0213032b882b56375b253653232b032b882b56375b2536152653232b0218032b863b782b5b253b69292b032b032b896b782b592b3b253b692659292b032b032b882b5b25332b0b25342b032b092b3b25332102130321051b821b0))).map Grid.toRows)
private def box14881_12_gram12_run0 : Option (Grid 12) := box14881_12_gram12_run0Rows.map Grid.ofRows
private theorem box14881_12_gram12_run0_eq : (box14881_12_gram10_right.bind (run row14881Orientation.signs 32 0x846242b1846186418621213064a932b896b786b794a682b561b421b44263b653b25343b265326432613242b132b0213064a932b896b782b56375b653b25343b2653242b132b0213032b882b56375b253653232b032b882b56375b2536152653232b0218032b863b782b5b253b69292b032b032b896b782b592b3b253b692659292b032b032b882b5b25332b0b25342b032b092b3b25332102130321051b821b0)) = box14881_12_gram12_run0 := by decide +kernel

private def box14881_12_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram12_run0.bind (run row14881Orientation.signs 32 0x846242b1846186418621213064a932b896b786b794a682b561b421b44263b653b25343b265326432613242b132b0213064a932b896b782b56375b653b25343b2653242b132b0213032b882b56375b253653232b032b882b56375b25361526532))).map Grid.toRows)
private def box14881_12_gram12_run32 : Option (Grid 12) := box14881_12_gram12_run32Rows.map Grid.ofRows
private theorem box14881_12_gram12_run32_eq : (box14881_12_gram12_run0.bind (run row14881Orientation.signs 32 0x846242b1846186418621213064a932b896b786b794a682b561b421b44263b653b25343b265326432613242b132b0213064a932b896b782b56375b653b25343b2653242b132b0213032b882b56375b253653232b032b882b56375b25361526532)) = box14881_12_gram12_run32 := by decide +kernel

private def box14881_12_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram12_run32.bind (run row14881Orientation.signs 16 0x846242b1846186418621213064a932b896b786b794a682b561b421b44263b653))).map Grid.toRows)
private def box14881_12_gram12_run64 : Option (Grid 12) := box14881_12_gram12_run64Rows.map Grid.ofRows
private theorem box14881_12_gram12_run64_eq : (box14881_12_gram12_run32.bind (run row14881Orientation.signs 16 0x846242b1846186418621213064a932b896b786b794a682b561b421b44263b653)) = box14881_12_gram12_run64 := by decide +kernel

private theorem box14881_12_gram12_run : box14881_12_gram10_right.bind (run row14881Orientation.signs 80 0x846242b1846186418621213064a932b896b786b794a682b561b421b44263b653b25343b265326432613242b132b0213064a932b896b782b56375b653b25343b2653242b132b0213032b882b56375b253653232b032b882b56375b2536152653232b0218032b863b782b5b253b69292b032b032b896b782b592b3b253b692659292b032b032b882b5b25332b0b25342b032b092b3b25332102130321051b821b0) = box14881_12_gram12_run64 :=
  run_from_eq row14881Orientation.signs 32 48 0x846242b1846186418621213064a932b896b786b794a682b561b421b44263b653b25343b265326432613242b132b0213064a932b896b782b56375b653b25343b2653242b132b0213032b882b56375b253653232b032b882b56375b2536152653232b0218032b863b782b5b253b69292b032b032b896b782b592b3b253b692659292b032b032b882b5b25332b0b25342b032b092b3b25332102130321051b821b0 box14881_12_gram12_run0_eq (run_from_eq row14881Orientation.signs 32 16 0x846242b1846186418621213064a932b896b786b794a682b561b421b44263b653b25343b265326432613242b132b0213064a932b896b782b56375b653b25343b2653242b132b0213032b882b56375b253653232b032b882b56375b25361526532 box14881_12_gram12_run32_eq (box14881_12_gram12_run64_eq))

def box14881_12_gram12 : Tree 12 := .close 80 0x846242b1846186418621213064a932b896b786b794a682b561b421b44263b653b25343b265326432613242b132b0213064a932b896b782b56375b653b25343b2653242b132b0213032b882b56375b253653232b032b882b56375b2536152653232b0218032b863b782b5b253b69292b032b032b896b782b592b3b253b692659292b032b032b882b5b25332b0b25342b032b092b3b25332102130321051b821b0
private theorem box14881_12_gram12_checked : box14881_12_gram12.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box14881_12_gram12_run (by decide +kernel)

def box14881_12_gram10 : Tree 12 := .split 16 0x94b09480b08140818193917396b7b09770939783807353b8928587b395b3b983 1 11 (83765404809348) box14881_12_gram11 box14881_12_gram12
private theorem box14881_12_gram10_checked : box14881_12_gram10.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box14881_12_gram10_run box14881_12_gram10_left_eq box14881_12_gram10_right_eq box14881_12_gram11_checked box14881_12_gram12_checked

def box14881_12_gram8 : Tree 12 := .split 0 0x0 3 11 (-113242480058848) box14881_12_gram9 box14881_12_gram10
private theorem box14881_12_gram8_checked : box14881_12_gram8.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box14881_12_gram8_run box14881_12_gram8_left_eq box14881_12_gram8_right_eq box14881_12_gram9_checked box14881_12_gram10_checked

def box14881_12_gram6 : Tree 12 := .split 0 0x0 1 11 (66394991379290) box14881_12_gram7 box14881_12_gram8
private theorem box14881_12_gram6_checked : box14881_12_gram6.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box14881_12_gram6_run box14881_12_gram6_left_eq box14881_12_gram6_right_eq box14881_12_gram7_checked box14881_12_gram8_checked

private def box14881_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram5_right.bind (run row14881Orientation.signs 5 0xb193b397b097978387b3))).map Grid.toRows)
private def box14881_12_gram13_run0 : Option (Grid 12) := box14881_12_gram13_run0Rows.map Grid.ofRows
private theorem box14881_12_gram13_run0_eq : (box14881_12_gram5_right.bind (run row14881Orientation.signs 5 0xb193b397b097978387b3)) = box14881_12_gram13_run0 := by decide +kernel

private theorem box14881_12_gram13_run : box14881_12_gram5_right.bind (run row14881Orientation.signs 5 0xb193b397b097978387b3) = box14881_12_gram13_run0 :=
  box14881_12_gram13_run0_eq

private def box14881_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram13_run0 0 0 3 11 (-76730844651024) false).map Grid.toRows)
private def box14881_12_gram13_left : Option (Grid 12) := box14881_12_gram13_leftRows.map Grid.ofRows
private theorem box14881_12_gram13_left_eq : splitChild? row14881Orientation.signs box14881_12_gram13_run0 0 0 3 11 (-76730844651024) false = box14881_12_gram13_left := by decide +kernel

private def box14881_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram13_run0 0 0 3 11 (-76730844651024) true).map Grid.toRows)
private def box14881_12_gram13_right : Option (Grid 12) := box14881_12_gram13_rightRows.map Grid.ofRows
private theorem box14881_12_gram13_right_eq : splitChild? row14881Orientation.signs box14881_12_gram13_run0 0 0 3 11 (-76730844651024) true = box14881_12_gram13_right := by decide +kernel

private def box14881_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram13_left.bind (run row14881Orientation.signs 4 0x978387b3b093b983))).map Grid.toRows)
private def box14881_12_gram14_run0 : Option (Grid 12) := box14881_12_gram14_run0Rows.map Grid.ofRows
private theorem box14881_12_gram14_run0_eq : (box14881_12_gram13_left.bind (run row14881Orientation.signs 4 0x978387b3b093b983)) = box14881_12_gram14_run0 := by decide +kernel

private theorem box14881_12_gram14_run : box14881_12_gram13_left.bind (run row14881Orientation.signs 4 0x978387b3b093b983) = box14881_12_gram14_run0 :=
  box14881_12_gram14_run0_eq

private def box14881_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram14_run0 0 0 1 11 (89251411321836) false).map Grid.toRows)
private def box14881_12_gram14_left : Option (Grid 12) := box14881_12_gram14_leftRows.map Grid.ofRows
private theorem box14881_12_gram14_left_eq : splitChild? row14881Orientation.signs box14881_12_gram14_run0 0 0 1 11 (89251411321836) false = box14881_12_gram14_left := by decide +kernel

private def box14881_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram14_run0 0 0 1 11 (89251411321836) true).map Grid.toRows)
private def box14881_12_gram14_right : Option (Grid 12) := box14881_12_gram14_rightRows.map Grid.ofRows
private theorem box14881_12_gram14_right_eq : splitChild? row14881Orientation.signs box14881_12_gram14_run0 0 0 1 11 (89251411321836) true = box14881_12_gram14_right := by decide +kernel

private def box14881_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram14_left.bind (run row14881Orientation.signs 2 0xb081b031))).map Grid.toRows)
private def box14881_12_gram15_run0 : Option (Grid 12) := box14881_12_gram15_run0Rows.map Grid.ofRows
private theorem box14881_12_gram15_run0_eq : (box14881_12_gram14_left.bind (run row14881Orientation.signs 2 0xb081b031)) = box14881_12_gram15_run0 := by decide +kernel

private theorem box14881_12_gram15_run : box14881_12_gram14_left.bind (run row14881Orientation.signs 2 0xb081b031) = box14881_12_gram15_run0 :=
  box14881_12_gram15_run0_eq

def box14881_12_gram15 : Tree 12 := .close 2 0xb081b031
private theorem box14881_12_gram15_checked : box14881_12_gram15.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box14881_12_gram15_run (by decide +kernel)

private def box14881_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram14_right.bind (run row14881Orientation.signs 4 0x30b1b031b097b081))).map Grid.toRows)
private def box14881_12_gram16_run0 : Option (Grid 12) := box14881_12_gram16_run0Rows.map Grid.ofRows
private theorem box14881_12_gram16_run0_eq : (box14881_12_gram14_right.bind (run row14881Orientation.signs 4 0x30b1b031b097b081)) = box14881_12_gram16_run0 := by decide +kernel

private theorem box14881_12_gram16_run : box14881_12_gram14_right.bind (run row14881Orientation.signs 4 0x30b1b031b097b081) = box14881_12_gram16_run0 :=
  box14881_12_gram16_run0_eq

def box14881_12_gram16 : Tree 12 := .close 4 0x30b1b031b097b081
private theorem box14881_12_gram16_checked : box14881_12_gram16.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box14881_12_gram16_run (by decide +kernel)

def box14881_12_gram14 : Tree 12 := .split 4 0x978387b3b093b983 1 11 (89251411321836) box14881_12_gram15 box14881_12_gram16
private theorem box14881_12_gram14_checked : box14881_12_gram14.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box14881_12_gram14_run box14881_12_gram14_left_eq box14881_12_gram14_right_eq box14881_12_gram15_checked box14881_12_gram16_checked

private def box14881_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram13_right.bind (run row14881Orientation.signs 4 0x807380b170b1b031))).map Grid.toRows)
private def box14881_12_gram17_run0 : Option (Grid 12) := box14881_12_gram17_run0Rows.map Grid.ofRows
private theorem box14881_12_gram17_run0_eq : (box14881_12_gram13_right.bind (run row14881Orientation.signs 4 0x807380b170b1b031)) = box14881_12_gram17_run0 := by decide +kernel

private theorem box14881_12_gram17_run : box14881_12_gram13_right.bind (run row14881Orientation.signs 4 0x807380b170b1b031) = box14881_12_gram17_run0 :=
  box14881_12_gram17_run0_eq

def box14881_12_gram17 : Tree 12 := .close 4 0x807380b170b1b031
private theorem box14881_12_gram17_checked : box14881_12_gram17.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box14881_12_gram17_run (by decide +kernel)

def box14881_12_gram13 : Tree 12 := .split 5 0xb193b397b097978387b3 3 11 (-76730844651024) box14881_12_gram14 box14881_12_gram17
private theorem box14881_12_gram13_checked : box14881_12_gram13.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box14881_12_gram13_run box14881_12_gram13_left_eq box14881_12_gram13_right_eq box14881_12_gram14_checked box14881_12_gram17_checked

def box14881_12_gram5 : Tree 12 := .split 0 0x0 3 11 (-94172866084889) box14881_12_gram6 box14881_12_gram13
theorem box14881_12_gram5_checked : box14881_12_gram5.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box14881_12_gram5_run box14881_12_gram5_left_eq box14881_12_gram5_right_eq box14881_12_gram6_checked box14881_12_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
