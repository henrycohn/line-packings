module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box15.Bounds

/-! # Gram checks for row 27679 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_15_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram298_right.bind (run row27679Orientation.signs 4 0xa897987197419143))).map Grid.toRows)
private def box27679_15_gram310_run0 : Option (Grid 12) := box27679_15_gram310_run0Rows.map Grid.ofRows
private theorem box27679_15_gram310_run0_eq : (box27679_15_gram298_right.bind (run row27679Orientation.signs 4 0xa897987197419143)) = box27679_15_gram310_run0 := by decide +kernel

private theorem box27679_15_gram310_run : box27679_15_gram298_right.bind (run row27679Orientation.signs 4 0xa897987197419143) = box27679_15_gram310_run0 :=
  box27679_15_gram310_run0_eq

private def box27679_15_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram310_run0 0 0 1 7 (-75201450428828) false).map Grid.toRows)
private def box27679_15_gram310_left : Option (Grid 12) := box27679_15_gram310_leftRows.map Grid.ofRows
private theorem box27679_15_gram310_left_eq : splitChild? row27679Orientation.signs box27679_15_gram310_run0 0 0 1 7 (-75201450428828) false = box27679_15_gram310_left := by decide +kernel

private def box27679_15_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram310_run0 0 0 1 7 (-75201450428828) true).map Grid.toRows)
private def box27679_15_gram310_right : Option (Grid 12) := box27679_15_gram310_rightRows.map Grid.ofRows
private theorem box27679_15_gram310_right_eq : splitChild? row27679Orientation.signs box27679_15_gram310_run0 0 0 1 7 (-75201450428828) true = box27679_15_gram310_right := by decide +kernel

private def box27679_15_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram310_left.bind (run row27679Orientation.signs 18 0x862186b961978273217332709873b6737632b781987170313270b0838173974173417031))).map Grid.toRows)
private def box27679_15_gram311_run0 : Option (Grid 12) := box27679_15_gram311_run0Rows.map Grid.ofRows
private theorem box27679_15_gram311_run0_eq : (box27679_15_gram310_left.bind (run row27679Orientation.signs 18 0x862186b961978273217332709873b6737632b781987170313270b0838173974173417031)) = box27679_15_gram311_run0 := by decide +kernel

private theorem box27679_15_gram311_run : box27679_15_gram310_left.bind (run row27679Orientation.signs 18 0x862186b961978273217332709873b6737632b781987170313270b0838173974173417031) = box27679_15_gram311_run0 :=
  box27679_15_gram311_run0_eq

private def box27679_15_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram311_run0 0 0 3 4 (142749076118564) false).map Grid.toRows)
private def box27679_15_gram311_left : Option (Grid 12) := box27679_15_gram311_leftRows.map Grid.ofRows
private theorem box27679_15_gram311_left_eq : splitChild? row27679Orientation.signs box27679_15_gram311_run0 0 0 3 4 (142749076118564) false = box27679_15_gram311_left := by decide +kernel

private def box27679_15_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram311_run0 0 0 3 4 (142749076118564) true).map Grid.toRows)
private def box27679_15_gram311_right : Option (Grid 12) := box27679_15_gram311_rightRows.map Grid.ofRows
private theorem box27679_15_gram311_right_eq : splitChild? row27679Orientation.signs box27679_15_gram311_run0 0 0 3 4 (142749076118564) true = box27679_15_gram311_right := by decide +kernel

private def box27679_15_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram311_left.bind (run row27679Orientation.signs 32 0xb490327063b9b398a397a197a187b084819398738073b681a871847197417031b490a1976197a387a187b084b1938193817380739843914390438043763273414031))).map Grid.toRows)
private def box27679_15_gram312_run0 : Option (Grid 12) := box27679_15_gram312_run0Rows.map Grid.ofRows
private theorem box27679_15_gram312_run0_eq : (box27679_15_gram311_left.bind (run row27679Orientation.signs 32 0xb490327063b9b398a397a197a187b084819398738073b681a871847197417031b490a1976197a387a187b084b1938193817380739843914390438043763273414031)) = box27679_15_gram312_run0 := by decide +kernel

private def box27679_15_gram312_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram312_run0.bind (run row27679Orientation.signs 1 0xb490))).map Grid.toRows)
private def box27679_15_gram312_run32 : Option (Grid 12) := box27679_15_gram312_run32Rows.map Grid.ofRows
private theorem box27679_15_gram312_run32_eq : (box27679_15_gram312_run0.bind (run row27679Orientation.signs 1 0xb490)) = box27679_15_gram312_run32 := by decide +kernel

private theorem box27679_15_gram312_run : box27679_15_gram311_left.bind (run row27679Orientation.signs 33 0xb490327063b9b398a397a197a187b084819398738073b681a871847197417031b490a1976197a387a187b084b1938193817380739843914390438043763273414031) = box27679_15_gram312_run32 :=
  run_from_eq row27679Orientation.signs 32 1 0xb490327063b9b398a397a197a187b084819398738073b681a871847197417031b490a1976197a387a187b084b1938193817380739843914390438043763273414031 box27679_15_gram312_run0_eq (box27679_15_gram312_run32_eq)

private def box27679_15_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram312_run32 0 0 1 7 (-77261681268611) false).map Grid.toRows)
private def box27679_15_gram312_left : Option (Grid 12) := box27679_15_gram312_leftRows.map Grid.ofRows
private theorem box27679_15_gram312_left_eq : splitChild? row27679Orientation.signs box27679_15_gram312_run32 0 0 1 7 (-77261681268611) false = box27679_15_gram312_left := by decide +kernel

private def box27679_15_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram312_run32 0 0 1 7 (-77261681268611) true).map Grid.toRows)
private def box27679_15_gram312_right : Option (Grid 12) := box27679_15_gram312_rightRows.map Grid.ofRows
private theorem box27679_15_gram312_right_eq : splitChild? row27679Orientation.signs box27679_15_gram312_run32 0 0 1 7 (-77261681268611) true = box27679_15_gram312_right := by decide +kernel

private def box27679_15_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram312_left.bind (run row27679Orientation.signs 32 0xb2818271b2618261b1902160b140813080b960b96197b09661a5b084b0646083a6738673807360727632b6817681847170318621b490327086b963b9b398b1986497a397a1976197a18761a5b184b08481939873a67382738173217380737632b671974173417031))).map Grid.toRows)
private def box27679_15_gram313_run0 : Option (Grid 12) := box27679_15_gram313_run0Rows.map Grid.ofRows
private theorem box27679_15_gram313_run0_eq : (box27679_15_gram312_left.bind (run row27679Orientation.signs 32 0xb2818271b2618261b1902160b140813080b960b96197b09661a5b084b0646083a6738673807360727632b6817681847170318621b490327086b963b9b398b1986497a397a1976197a18761a5b184b08481939873a67382738173217380737632b671974173417031)) = box27679_15_gram313_run0 := by decide +kernel

private def box27679_15_gram313_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram313_run0.bind (run row27679Orientation.signs 20 0xb2818271b2618261b1902160b140813080b960b96197b09661a5b084b0646083a673867380736072))).map Grid.toRows)
private def box27679_15_gram313_run32 : Option (Grid 12) := box27679_15_gram313_run32Rows.map Grid.ofRows
private theorem box27679_15_gram313_run32_eq : (box27679_15_gram313_run0.bind (run row27679Orientation.signs 20 0xb2818271b2618261b1902160b140813080b960b96197b09661a5b084b0646083a673867380736072)) = box27679_15_gram313_run32 := by decide +kernel

private theorem box27679_15_gram313_run : box27679_15_gram312_left.bind (run row27679Orientation.signs 52 0xb2818271b2618261b1902160b140813080b960b96197b09661a5b084b0646083a6738673807360727632b6817681847170318621b490327086b963b9b398b1986497a397a1976197a18761a5b184b08481939873a67382738173217380737632b671974173417031) = box27679_15_gram313_run32 :=
  run_from_eq row27679Orientation.signs 32 20 0xb2818271b2618261b1902160b140813080b960b96197b09661a5b084b0646083a6738673807360727632b6817681847170318621b490327086b963b9b398b1986497a397a1976197a18761a5b184b08481939873a67382738173217380737632b671974173417031 box27679_15_gram313_run0_eq (box27679_15_gram313_run32_eq)

def box27679_15_gram313 : Tree 12 := .close 52 0xb2818271b2618261b1902160b140813080b960b96197b09661a5b084b0646083a6738673807360727632b6817681847170318621b490327086b963b9b398b1986497a397a1976197a18761a5b184b08481939873a67382738173217380737632b671974173417031
private theorem box27679_15_gram313_checked : box27679_15_gram313.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram312_left = true :=
  Tree.checkToFrom_close_eq box27679_15_gram313_run (by decide +kernel)

private def box27679_15_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram312_right.bind (run row27679Orientation.signs 22 0x80b990b8b096b064b68360838673807360727681703186b963b9b398649761a59873a6738173763297417341))).map Grid.toRows)
private def box27679_15_gram314_run0 : Option (Grid 12) := box27679_15_gram314_run0Rows.map Grid.ofRows
private theorem box27679_15_gram314_run0_eq : (box27679_15_gram312_right.bind (run row27679Orientation.signs 22 0x80b990b8b096b064b68360838673807360727681703186b963b9b398649761a59873a6738173763297417341)) = box27679_15_gram314_run0 := by decide +kernel

private theorem box27679_15_gram314_run : box27679_15_gram312_right.bind (run row27679Orientation.signs 22 0x80b990b8b096b064b68360838673807360727681703186b963b9b398649761a59873a6738173763297417341) = box27679_15_gram314_run0 :=
  box27679_15_gram314_run0_eq

def box27679_15_gram314 : Tree 12 := .close 22 0x80b990b8b096b064b68360838673807360727681703186b963b9b398649761a59873a6738173763297417341
private theorem box27679_15_gram314_checked : box27679_15_gram314.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram312_right = true :=
  Tree.checkToFrom_close_eq box27679_15_gram314_run (by decide +kernel)

def box27679_15_gram312 : Tree 12 := .split 33 0xb490327063b9b398a397a197a187b084819398738073b681a871847197417031b490a1976197a387a187b084b1938193817380739843914390438043763273414031 1 7 (-77261681268611) box27679_15_gram313 box27679_15_gram314
private theorem box27679_15_gram312_checked : box27679_15_gram312.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram311_left = true :=
  Tree.checkToFrom_split_eq box27679_15_gram312_run box27679_15_gram312_left_eq box27679_15_gram312_right_eq box27679_15_gram313_checked box27679_15_gram314_checked

private def box27679_15_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram311_right.bind (run row27679Orientation.signs 8 0x7632b781a197a187b384817391437341))).map Grid.toRows)
private def box27679_15_gram315_run0 : Option (Grid 12) := box27679_15_gram315_run0Rows.map Grid.ofRows
private theorem box27679_15_gram315_run0_eq : (box27679_15_gram311_right.bind (run row27679Orientation.signs 8 0x7632b781a197a187b384817391437341)) = box27679_15_gram315_run0 := by decide +kernel

private theorem box27679_15_gram315_run : box27679_15_gram311_right.bind (run row27679Orientation.signs 8 0x7632b781a197a187b384817391437341) = box27679_15_gram315_run0 :=
  box27679_15_gram315_run0_eq

private def box27679_15_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram315_run0 0 0 1 7 (-77261681268611) false).map Grid.toRows)
private def box27679_15_gram315_left : Option (Grid 12) := box27679_15_gram315_leftRows.map Grid.ofRows
private theorem box27679_15_gram315_left_eq : splitChild? row27679Orientation.signs box27679_15_gram315_run0 0 0 1 7 (-77261681268611) false = box27679_15_gram315_left := by decide +kernel

private def box27679_15_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram315_run0 0 0 1 7 (-77261681268611) true).map Grid.toRows)
private def box27679_15_gram315_right : Option (Grid 12) := box27679_15_gram315_rightRows.map Grid.ofRows
private theorem box27679_15_gram315_right_eq : splitChild? row27679Orientation.signs box27679_15_gram315_run0 0 0 1 7 (-77261681268611) true = box27679_15_gram315_right := by decide +kernel

private def box27679_15_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram315_left.bind (run row27679Orientation.signs 25 0x106363726072768161a56083a673867380737632327086b963b9b398a397a197a387a18798738173a871b671974173417031))).map Grid.toRows)
private def box27679_15_gram316_run0 : Option (Grid 12) := box27679_15_gram316_run0Rows.map Grid.ofRows
private theorem box27679_15_gram316_run0_eq : (box27679_15_gram315_left.bind (run row27679Orientation.signs 25 0x106363726072768161a56083a673867380737632327086b963b9b398a397a197a387a18798738173a871b671974173417031)) = box27679_15_gram316_run0 := by decide +kernel

private theorem box27679_15_gram316_run : box27679_15_gram315_left.bind (run row27679Orientation.signs 25 0x106363726072768161a56083a673867380737632327086b963b9b398a397a197a387a18798738173a871b671974173417031) = box27679_15_gram316_run0 :=
  box27679_15_gram316_run0_eq

def box27679_15_gram316 : Tree 12 := .close 25 0x106363726072768161a56083a673867380737632327086b963b9b398a397a197a387a18798738173a871b671974173417031
private theorem box27679_15_gram316_checked : box27679_15_gram316.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram315_left = true :=
  Tree.checkToFrom_close_eq box27679_15_gram316_run (by decide +kernel)

private def box27679_15_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram315_right.bind (run row27679Orientation.signs 24 0x7062769161a56083a67386737632327086b963b9b398a397a1976197a387a187987381738073a871b671974173417031))).map Grid.toRows)
private def box27679_15_gram317_run0 : Option (Grid 12) := box27679_15_gram317_run0Rows.map Grid.ofRows
private theorem box27679_15_gram317_run0_eq : (box27679_15_gram315_right.bind (run row27679Orientation.signs 24 0x7062769161a56083a67386737632327086b963b9b398a397a1976197a387a187987381738073a871b671974173417031)) = box27679_15_gram317_run0 := by decide +kernel

private theorem box27679_15_gram317_run : box27679_15_gram315_right.bind (run row27679Orientation.signs 24 0x7062769161a56083a67386737632327086b963b9b398a397a1976197a387a187987381738073a871b671974173417031) = box27679_15_gram317_run0 :=
  box27679_15_gram317_run0_eq

def box27679_15_gram317 : Tree 12 := .close 24 0x7062769161a56083a67386737632327086b963b9b398a397a1976197a387a187987381738073a871b671974173417031
private theorem box27679_15_gram317_checked : box27679_15_gram317.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram315_right = true :=
  Tree.checkToFrom_close_eq box27679_15_gram317_run (by decide +kernel)

def box27679_15_gram315 : Tree 12 := .split 8 0x7632b781a197a187b384817391437341 1 7 (-77261681268611) box27679_15_gram316 box27679_15_gram317
private theorem box27679_15_gram315_checked : box27679_15_gram315.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram311_right = true :=
  Tree.checkToFrom_split_eq box27679_15_gram315_run box27679_15_gram315_left_eq box27679_15_gram315_right_eq box27679_15_gram316_checked box27679_15_gram317_checked

def box27679_15_gram311 : Tree 12 := .split 18 0x862186b961978273217332709873b6737632b781987170313270b0838173974173417031 3 4 (142749076118564) box27679_15_gram312 box27679_15_gram315
private theorem box27679_15_gram311_checked : box27679_15_gram311.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram310_left = true :=
  Tree.checkToFrom_split_eq box27679_15_gram311_run box27679_15_gram311_left_eq box27679_15_gram311_right_eq box27679_15_gram312_checked box27679_15_gram315_checked

private def box27679_15_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram310_right.bind (run row27679Orientation.signs 7 0xa871a197a1878173987197417341))).map Grid.toRows)
private def box27679_15_gram318_run0 : Option (Grid 12) := box27679_15_gram318_run0Rows.map Grid.ofRows
private theorem box27679_15_gram318_run0_eq : (box27679_15_gram310_right.bind (run row27679Orientation.signs 7 0xa871a197a1878173987197417341)) = box27679_15_gram318_run0 := by decide +kernel

private theorem box27679_15_gram318_run : box27679_15_gram310_right.bind (run row27679Orientation.signs 7 0xa871a197a1878173987197417341) = box27679_15_gram318_run0 :=
  box27679_15_gram318_run0_eq

private def box27679_15_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram318_run0 0 0 3 4 (142749076118564) false).map Grid.toRows)
private def box27679_15_gram318_left : Option (Grid 12) := box27679_15_gram318_leftRows.map Grid.ofRows
private theorem box27679_15_gram318_left_eq : splitChild? row27679Orientation.signs box27679_15_gram318_run0 0 0 3 4 (142749076118564) false = box27679_15_gram318_left := by decide +kernel

private def box27679_15_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram318_run0 0 0 3 4 (142749076118564) true).map Grid.toRows)
private def box27679_15_gram318_right : Option (Grid 12) := box27679_15_gram318_rightRows.map Grid.ofRows
private theorem box27679_15_gram318_right_eq : splitChild? row27679Orientation.signs box27679_15_gram318_run0 0 0 3 4 (142749076118564) true = box27679_15_gram318_right := by decide +kernel

private def box27679_15_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram318_left.bind (run row27679Orientation.signs 17 0x75a33270a39761977632b781974170313270a387a187817391439043734170414031))).map Grid.toRows)
private def box27679_15_gram319_run0 : Option (Grid 12) := box27679_15_gram319_run0Rows.map Grid.ofRows
private theorem box27679_15_gram319_run0_eq : (box27679_15_gram318_left.bind (run row27679Orientation.signs 17 0x75a33270a39761977632b781974170313270a387a187817391439043734170414031)) = box27679_15_gram319_run0 := by decide +kernel

private theorem box27679_15_gram319_run : box27679_15_gram318_left.bind (run row27679Orientation.signs 17 0x75a33270a39761977632b781974170313270a387a187817391439043734170414031) = box27679_15_gram319_run0 :=
  box27679_15_gram319_run0_eq

private def box27679_15_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram319_run0 0 0 1 7 (-73141219589045) false).map Grid.toRows)
private def box27679_15_gram319_left : Option (Grid 12) := box27679_15_gram319_leftRows.map Grid.ofRows
private theorem box27679_15_gram319_left_eq : splitChild? row27679Orientation.signs box27679_15_gram319_run0 0 0 1 7 (-73141219589045) false = box27679_15_gram319_left := by decide +kernel

private def box27679_15_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram319_run0 0 0 1 7 (-73141219589045) true).map Grid.toRows)
private def box27679_15_gram319_right : Option (Grid 12) := box27679_15_gram319_rightRows.map Grid.ofRows
private theorem box27679_15_gram319_right_eq : splitChild? row27679Orientation.signs box27679_15_gram319_run0 0 0 1 7 (-73141219589045) true = box27679_15_gram319_right := by decide +kernel

private def box27679_15_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram319_left.bind (run row27679Orientation.signs 28 0x509660838073504363726072768186719571547153417031503186b9759661a575a381939873a67381737632b67195715471537197417341))).map Grid.toRows)
private def box27679_15_gram320_run0 : Option (Grid 12) := box27679_15_gram320_run0Rows.map Grid.ofRows
private theorem box27679_15_gram320_run0_eq : (box27679_15_gram319_left.bind (run row27679Orientation.signs 28 0x509660838073504363726072768186719571547153417031503186b9759661a575a381939873a67381737632b67195715471537197417341)) = box27679_15_gram320_run0 := by decide +kernel

private theorem box27679_15_gram320_run : box27679_15_gram319_left.bind (run row27679Orientation.signs 28 0x509660838073504363726072768186719571547153417031503186b9759661a575a381939873a67381737632b67195715471537197417341) = box27679_15_gram320_run0 :=
  box27679_15_gram320_run0_eq

def box27679_15_gram320 : Tree 12 := .close 28 0x509660838073504363726072768186719571547153417031503186b9759661a575a381939873a67381737632b67195715471537197417341
private theorem box27679_15_gram320_checked : box27679_15_gram320.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram319_left = true :=
  Tree.checkToFrom_close_eq box27679_15_gram320_run (by decide +kernel)

private def box27679_15_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram319_right.bind (run row27679Orientation.signs 23 0x5096608380735043637260727681867195715471703186b961a575a381939873a67381737632b671537197417341))).map Grid.toRows)
private def box27679_15_gram321_run0 : Option (Grid 12) := box27679_15_gram321_run0Rows.map Grid.ofRows
private theorem box27679_15_gram321_run0_eq : (box27679_15_gram319_right.bind (run row27679Orientation.signs 23 0x5096608380735043637260727681867195715471703186b961a575a381939873a67381737632b671537197417341)) = box27679_15_gram321_run0 := by decide +kernel

private theorem box27679_15_gram321_run : box27679_15_gram319_right.bind (run row27679Orientation.signs 23 0x5096608380735043637260727681867195715471703186b961a575a381939873a67381737632b671537197417341) = box27679_15_gram321_run0 :=
  box27679_15_gram321_run0_eq

def box27679_15_gram321 : Tree 12 := .close 23 0x5096608380735043637260727681867195715471703186b961a575a381939873a67381737632b671537197417341
private theorem box27679_15_gram321_checked : box27679_15_gram321.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram319_right = true :=
  Tree.checkToFrom_close_eq box27679_15_gram321_run (by decide +kernel)

def box27679_15_gram319 : Tree 12 := .split 17 0x75a33270a39761977632b781974170313270a387a187817391439043734170414031 1 7 (-73141219589045) box27679_15_gram320 box27679_15_gram321
private theorem box27679_15_gram319_checked : box27679_15_gram319.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram318_left = true :=
  Tree.checkToFrom_split_eq box27679_15_gram319_run box27679_15_gram319_left_eq box27679_15_gram319_right_eq box27679_15_gram320_checked box27679_15_gram321_checked

private def box27679_15_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram318_right.bind (run row27679Orientation.signs 25 0x327084a7a39761977632b781a47197417031b490a4903270a097a387a187a087b193b0838173807391439043734170414031))).map Grid.toRows)
private def box27679_15_gram322_run0 : Option (Grid 12) := box27679_15_gram322_run0Rows.map Grid.ofRows
private theorem box27679_15_gram322_run0_eq : (box27679_15_gram318_right.bind (run row27679Orientation.signs 25 0x327084a7a39761977632b781a47197417031b490a4903270a097a387a187a087b193b0838173807391439043734170414031)) = box27679_15_gram322_run0 := by decide +kernel

private theorem box27679_15_gram322_run : box27679_15_gram318_right.bind (run row27679Orientation.signs 25 0x327084a7a39761977632b781a47197417031b490a4903270a097a387a187a087b193b0838173807391439043734170414031) = box27679_15_gram322_run0 :=
  box27679_15_gram322_run0_eq

private def box27679_15_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram322_run0 0 0 1 7 (-73141219589045) false).map Grid.toRows)
private def box27679_15_gram322_left : Option (Grid 12) := box27679_15_gram322_leftRows.map Grid.ofRows
private theorem box27679_15_gram322_left_eq : splitChild? row27679Orientation.signs box27679_15_gram322_run0 0 0 1 7 (-73141219589045) false = box27679_15_gram322_left := by decide +kernel

private def box27679_15_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram322_run0 0 0 1 7 (-73141219589045) true).map Grid.toRows)
private def box27679_15_gram322_right : Option (Grid 12) := box27679_15_gram322_rightRows.map Grid.ofRows
private theorem box27679_15_gram322_right_eq : splitChild? row27679Orientation.signs box27679_15_gram322_run0 0 0 1 7 (-73141219589045) true = box27679_15_gram322_right := by decide +kernel

private def box27679_15_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram322_left.bind (run row27679Orientation.signs 27 0x80b990b8b096b084608380736072b681768186717031b49086b963b9b398639761a5b08481939873a673817380737632b67197417341))).map Grid.toRows)
private def box27679_15_gram323_run0 : Option (Grid 12) := box27679_15_gram323_run0Rows.map Grid.ofRows
private theorem box27679_15_gram323_run0_eq : (box27679_15_gram322_left.bind (run row27679Orientation.signs 27 0x80b990b8b096b084608380736072b681768186717031b49086b963b9b398639761a5b08481939873a673817380737632b67197417341)) = box27679_15_gram323_run0 := by decide +kernel

private theorem box27679_15_gram323_run : box27679_15_gram322_left.bind (run row27679Orientation.signs 27 0x80b990b8b096b084608380736072b681768186717031b49086b963b9b398639761a5b08481939873a673817380737632b67197417341) = box27679_15_gram323_run0 :=
  box27679_15_gram323_run0_eq

def box27679_15_gram323 : Tree 12 := .close 27 0x80b990b8b096b084608380736072b681768186717031b49086b963b9b398639761a5b08481939873a673817380737632b67197417341
private theorem box27679_15_gram323_checked : box27679_15_gram323.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram322_left = true :=
  Tree.checkToFrom_close_eq box27679_15_gram323_run (by decide +kernel)

private def box27679_15_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram322_right.bind (run row27679Orientation.signs 21 0x90b8b096807360727681b671703186b960b961a5b08481939873a673817380737632b671974173417031))).map Grid.toRows)
private def box27679_15_gram324_run0 : Option (Grid 12) := box27679_15_gram324_run0Rows.map Grid.ofRows
private theorem box27679_15_gram324_run0_eq : (box27679_15_gram322_right.bind (run row27679Orientation.signs 21 0x90b8b096807360727681b671703186b960b961a5b08481939873a673817380737632b671974173417031)) = box27679_15_gram324_run0 := by decide +kernel

private theorem box27679_15_gram324_run : box27679_15_gram322_right.bind (run row27679Orientation.signs 21 0x90b8b096807360727681b671703186b960b961a5b08481939873a673817380737632b671974173417031) = box27679_15_gram324_run0 :=
  box27679_15_gram324_run0_eq

def box27679_15_gram324 : Tree 12 := .close 21 0x90b8b096807360727681b671703186b960b961a5b08481939873a673817380737632b671974173417031
private theorem box27679_15_gram324_checked : box27679_15_gram324.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram322_right = true :=
  Tree.checkToFrom_close_eq box27679_15_gram324_run (by decide +kernel)

def box27679_15_gram322 : Tree 12 := .split 25 0x327084a7a39761977632b781a47197417031b490a4903270a097a387a187a087b193b0838173807391439043734170414031 1 7 (-73141219589045) box27679_15_gram323 box27679_15_gram324
private theorem box27679_15_gram322_checked : box27679_15_gram322.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram318_right = true :=
  Tree.checkToFrom_split_eq box27679_15_gram322_run box27679_15_gram322_left_eq box27679_15_gram322_right_eq box27679_15_gram323_checked box27679_15_gram324_checked

def box27679_15_gram318 : Tree 12 := .split 7 0xa871a197a1878173987197417341 3 4 (142749076118564) box27679_15_gram319 box27679_15_gram322
private theorem box27679_15_gram318_checked : box27679_15_gram318.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram310_right = true :=
  Tree.checkToFrom_split_eq box27679_15_gram318_run box27679_15_gram318_left_eq box27679_15_gram318_right_eq box27679_15_gram319_checked box27679_15_gram322_checked

def box27679_15_gram310 : Tree 12 := .split 4 0xa897987197419143 1 7 (-75201450428828) box27679_15_gram311 box27679_15_gram318
theorem box27679_15_gram310_checked : box27679_15_gram310.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram298_right = true :=
  Tree.checkToFrom_split_eq box27679_15_gram310_run box27679_15_gram310_left_eq box27679_15_gram310_right_eq box27679_15_gram311_checked box27679_15_gram318_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
