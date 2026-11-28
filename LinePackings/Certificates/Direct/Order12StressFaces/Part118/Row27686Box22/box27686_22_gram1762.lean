module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram1762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1712_right.bind (run row27686Orientation.signs 5 0x954175a154a1a471a351))).map Grid.toRows)
private def box27686_22_gram1762_run0 : Option (Grid 12) := box27686_22_gram1762_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1762_run0_eq : (box27686_22_gram1712_right.bind (run row27686Orientation.signs 5 0x954175a154a1a471a351)) = box27686_22_gram1762_run0 := by decide +kernel

private theorem box27686_22_gram1762_run : box27686_22_gram1712_right.bind (run row27686Orientation.signs 5 0x954175a154a1a471a351) = box27686_22_gram1762_run0 :=
  box27686_22_gram1762_run0_eq

private def box27686_22_gram1762_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1762_run0 0 0 3 7 (89527927366841) false).map Grid.toRows)
private def box27686_22_gram1762_left : Option (Grid 12) := box27686_22_gram1762_leftRows.map Grid.ofRows
private theorem box27686_22_gram1762_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1762_run0 0 0 3 7 (89527927366841) false = box27686_22_gram1762_left := by decide +kernel

private def box27686_22_gram1762_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1762_run0 0 0 3 7 (89527927366841) true).map Grid.toRows)
private def box27686_22_gram1762_right : Option (Grid 12) := box27686_22_gram1762_rightRows.map Grid.ofRows
private theorem box27686_22_gram1762_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1762_run0 0 0 3 7 (89527927366841) true = box27686_22_gram1762_right := by decide +kernel

private theorem box27686_22_gram1763_run : box27686_22_gram1762_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1762_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1762_left

private def box27686_22_gram1763_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1762_left 0 0 1 10 (185218842860347) false).map Grid.toRows)
private def box27686_22_gram1763_left : Option (Grid 12) := box27686_22_gram1763_leftRows.map Grid.ofRows
private theorem box27686_22_gram1763_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1762_left 0 0 1 10 (185218842860347) false = box27686_22_gram1763_left := by decide +kernel

private def box27686_22_gram1763_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1762_left 0 0 1 10 (185218842860347) true).map Grid.toRows)
private def box27686_22_gram1763_right : Option (Grid 12) := box27686_22_gram1763_rightRows.map Grid.ofRows
private theorem box27686_22_gram1763_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1762_left 0 0 1 10 (185218842860347) true = box27686_22_gram1763_right := by decide +kernel

private def box27686_22_gram1764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1763_left.bind (run row27686Orientation.signs 6 0x75a3a3515341547143a775a3))).map Grid.toRows)
private def box27686_22_gram1764_run0 : Option (Grid 12) := box27686_22_gram1764_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1764_run0_eq : (box27686_22_gram1763_left.bind (run row27686Orientation.signs 6 0x75a3a3515341547143a775a3)) = box27686_22_gram1764_run0 := by decide +kernel

private theorem box27686_22_gram1764_run : box27686_22_gram1763_left.bind (run row27686Orientation.signs 6 0x75a3a3515341547143a775a3) = box27686_22_gram1764_run0 :=
  box27686_22_gram1764_run0_eq

private def box27686_22_gram1764_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1764_run0 0 0 1 7 (-93948630028777) false).map Grid.toRows)
private def box27686_22_gram1764_left : Option (Grid 12) := box27686_22_gram1764_leftRows.map Grid.ofRows
private theorem box27686_22_gram1764_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1764_run0 0 0 1 7 (-93948630028777) false = box27686_22_gram1764_left := by decide +kernel

private def box27686_22_gram1764_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1764_run0 0 0 1 7 (-93948630028777) true).map Grid.toRows)
private def box27686_22_gram1764_right : Option (Grid 12) := box27686_22_gram1764_rightRows.map Grid.ofRows
private theorem box27686_22_gram1764_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1764_run0 0 0 1 7 (-93948630028777) true = box27686_22_gram1764_right := by decide +kernel

private def box27686_22_gram1765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1764_left.bind (run row27686Orientation.signs 4 0x75a3537173517531))).map Grid.toRows)
private def box27686_22_gram1765_run0 : Option (Grid 12) := box27686_22_gram1765_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1765_run0_eq : (box27686_22_gram1764_left.bind (run row27686Orientation.signs 4 0x75a3537173517531)) = box27686_22_gram1765_run0 := by decide +kernel

private theorem box27686_22_gram1765_run : box27686_22_gram1764_left.bind (run row27686Orientation.signs 4 0x75a3537173517531) = box27686_22_gram1765_run0 :=
  box27686_22_gram1765_run0_eq

def box27686_22_gram1765 : Tree 12 := .close 4 0x75a3537173517531
private theorem box27686_22_gram1765_checked : box27686_22_gram1765.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1764_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1765_run (by decide +kernel)

private def box27686_22_gram1766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1764_right.bind (run row27686Orientation.signs 18 0x9753537175a35371a35175a35371a35175a35371a35175a35371a351507375a153717051))).map Grid.toRows)
private def box27686_22_gram1766_run0 : Option (Grid 12) := box27686_22_gram1766_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1766_run0_eq : (box27686_22_gram1764_right.bind (run row27686Orientation.signs 18 0x9753537175a35371a35175a35371a35175a35371a35175a35371a351507375a153717051)) = box27686_22_gram1766_run0 := by decide +kernel

private theorem box27686_22_gram1766_run : box27686_22_gram1764_right.bind (run row27686Orientation.signs 18 0x9753537175a35371a35175a35371a35175a35371a35175a35371a351507375a153717051) = box27686_22_gram1766_run0 :=
  box27686_22_gram1766_run0_eq

private def box27686_22_gram1766_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1766_run0 0 0 3 7 (77677080496701) false).map Grid.toRows)
private def box27686_22_gram1766_left : Option (Grid 12) := box27686_22_gram1766_leftRows.map Grid.ofRows
private theorem box27686_22_gram1766_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1766_run0 0 0 3 7 (77677080496701) false = box27686_22_gram1766_left := by decide +kernel

private def box27686_22_gram1766_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1766_run0 0 0 3 7 (77677080496701) true).map Grid.toRows)
private def box27686_22_gram1766_right : Option (Grid 12) := box27686_22_gram1766_rightRows.map Grid.ofRows
private theorem box27686_22_gram1766_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1766_run0 0 0 3 7 (77677080496701) true = box27686_22_gram1766_right := by decide +kernel

private def box27686_22_gram1767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1766_left.bind (run row27686Orientation.signs 32 0x32a775a3a27376a25371a351a051503132a032a775a3a2735371a351a051503132a075a3a2735371a05132a032a775a3a273a351503132a0a2735371a35132a032a775a3a2735371a35132a075a3a2735371a351a05132a7))).map Grid.toRows)
private def box27686_22_gram1767_run0 : Option (Grid 12) := box27686_22_gram1767_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1767_run0_eq : (box27686_22_gram1766_left.bind (run row27686Orientation.signs 32 0x32a775a3a27376a25371a351a051503132a032a775a3a2735371a351a051503132a075a3a2735371a05132a032a775a3a273a351503132a0a2735371a35132a032a775a3a2735371a35132a075a3a2735371a351a05132a7)) = box27686_22_gram1767_run0 := by decide +kernel

private def box27686_22_gram1767_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1767_run0.bind (run row27686Orientation.signs 12 0x32a775a3a27376a25371a351a051503132a032a775a3a273))).map Grid.toRows)
private def box27686_22_gram1767_run32 : Option (Grid 12) := box27686_22_gram1767_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1767_run32_eq : (box27686_22_gram1767_run0.bind (run row27686Orientation.signs 12 0x32a775a3a27376a25371a351a051503132a032a775a3a273)) = box27686_22_gram1767_run32 := by decide +kernel

private theorem box27686_22_gram1767_run : box27686_22_gram1766_left.bind (run row27686Orientation.signs 44 0x32a775a3a27376a25371a351a051503132a032a775a3a2735371a351a051503132a075a3a2735371a05132a032a775a3a273a351503132a0a2735371a35132a032a775a3a2735371a35132a075a3a2735371a351a05132a7) = box27686_22_gram1767_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x32a775a3a27376a25371a351a051503132a032a775a3a2735371a351a051503132a075a3a2735371a05132a032a775a3a273a351503132a0a2735371a35132a032a775a3a2735371a35132a075a3a2735371a351a05132a7 box27686_22_gram1767_run0_eq (box27686_22_gram1767_run32_eq)

private def box27686_22_gram1767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1767_run32 0 0 1 7 (-82539853424831) false).map Grid.toRows)
private def box27686_22_gram1767_left : Option (Grid 12) := box27686_22_gram1767_leftRows.map Grid.ofRows
private theorem box27686_22_gram1767_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1767_run32 0 0 1 7 (-82539853424831) false = box27686_22_gram1767_left := by decide +kernel

private def box27686_22_gram1767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1767_run32 0 0 1 7 (-82539853424831) true).map Grid.toRows)
private def box27686_22_gram1767_right : Option (Grid 12) := box27686_22_gram1767_rightRows.map Grid.ofRows
private theorem box27686_22_gram1767_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1767_run32 0 0 1 7 (-82539853424831) true = box27686_22_gram1767_right := by decide +kernel

private def box27686_22_gram1768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1767_left.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_22_gram1768_run0 : Option (Grid 12) := box27686_22_gram1768_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1768_run0_eq : (box27686_22_gram1767_left.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_22_gram1768_run0 := by decide +kernel

private theorem box27686_22_gram1768_run : box27686_22_gram1767_left.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_22_gram1768_run0 :=
  box27686_22_gram1768_run0_eq

def box27686_22_gram1768 : Tree 12 := .close 2 0xa1757531
private theorem box27686_22_gram1768_checked : box27686_22_gram1768.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1767_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1768_run (by decide +kernel)

private def box27686_22_gram1769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1767_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671862186b996b898b6967563756175862176219840213086b932a795769675617575a381a380a382738471a351a051503176213270984097409540213032a761a587a380a184715371a35170515031a621213084a732a761a587a375a381a380a3a273a6539543914363525371a351a051543150314031327043a732a7a67575a352736372a4715471637153714371a3517051703132a0))).map Grid.toRows)
private def box27686_22_gram1769_run0 : Option (Grid 12) := box27686_22_gram1769_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1769_run0_eq : (box27686_22_gram1767_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671862186b996b898b6967563756175862176219840213086b932a795769675617575a381a380a382738471a351a051503176213270984097409540213032a761a587a380a184715371a35170515031a621213084a732a761a587a375a381a380a3a273a6539543914363525371a351a051543150314031327043a732a7a67575a352736372a4715471637153714371a3517051703132a0)) = box27686_22_gram1769_run0 := by decide +kernel

private def box27686_22_gram1769_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1769_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671862186b996b898b6967563756175862176219840213086b932a795769675617575a381a380a382738471a351a051503176213270984097409540213032a761a587a380a184715371a35170515031a621213084a732a7))).map Grid.toRows)
private def box27686_22_gram1769_run32 : Option (Grid 12) := box27686_22_gram1769_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1769_run32_eq : (box27686_22_gram1769_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671862186b996b898b6967563756175862176219840213086b932a795769675617575a381a380a382738471a351a051503176213270984097409540213032a761a587a380a184715371a35170515031a621213084a732a7)) = box27686_22_gram1769_run32 := by decide +kernel

private def box27686_22_gram1769_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1769_run32.bind (run row27686Orientation.signs 16 0x63b996b8b39898b69671862186b996b898b69675637561758621762198402130))).map Grid.toRows)
private def box27686_22_gram1769_run64 : Option (Grid 12) := box27686_22_gram1769_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1769_run64_eq : (box27686_22_gram1769_run32.bind (run row27686Orientation.signs 16 0x63b996b8b39898b69671862186b996b898b69675637561758621762198402130)) = box27686_22_gram1769_run64 := by decide +kernel

private theorem box27686_22_gram1769_run : box27686_22_gram1767_right.bind (run row27686Orientation.signs 80 0x63b996b8b39898b69671862186b996b898b6967563756175862176219840213086b932a795769675617575a381a380a382738471a351a051503176213270984097409540213032a761a587a380a184715371a35170515031a621213084a732a761a587a375a381a380a3a273a6539543914363525371a351a051543150314031327043a732a7a67575a352736372a4715471637153714371a3517051703132a0) = box27686_22_gram1769_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0x63b996b8b39898b69671862186b996b898b6967563756175862176219840213086b932a795769675617575a381a380a382738471a351a051503176213270984097409540213032a761a587a380a184715371a35170515031a621213084a732a761a587a375a381a380a3a273a6539543914363525371a351a051543150314031327043a732a7a67575a352736372a4715471637153714371a3517051703132a0 box27686_22_gram1769_run0_eq (run_from_eq row27686Orientation.signs 32 16 0x63b996b8b39898b69671862186b996b898b6967563756175862176219840213086b932a795769675617575a381a380a382738471a351a051503176213270984097409540213032a761a587a380a184715371a35170515031a621213084a732a7 box27686_22_gram1769_run32_eq (box27686_22_gram1769_run64_eq))

def box27686_22_gram1769 : Tree 12 := .close 80 0x63b996b8b39898b69671862186b996b898b6967563756175862176219840213086b932a795769675617575a381a380a382738471a351a051503176213270984097409540213032a761a587a380a184715371a35170515031a621213084a732a761a587a375a381a380a3a273a6539543914363525371a351a051543150314031327043a732a7a67575a352736372a4715471637153714371a3517051703132a0
private theorem box27686_22_gram1769_checked : box27686_22_gram1769.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1767_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1769_run (by decide +kernel)

def box27686_22_gram1767 : Tree 12 := .split 44 0x32a775a3a27376a25371a351a051503132a032a775a3a2735371a351a051503132a075a3a2735371a05132a032a775a3a273a351503132a0a2735371a35132a032a775a3a2735371a35132a075a3a2735371a351a05132a7 1 7 (-82539853424831) box27686_22_gram1768 box27686_22_gram1769
private theorem box27686_22_gram1767_checked : box27686_22_gram1767.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1766_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1767_run box27686_22_gram1767_left_eq box27686_22_gram1767_right_eq box27686_22_gram1768_checked box27686_22_gram1769_checked

private def box27686_22_gram1770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1766_right.bind (run row27686Orientation.signs 5 0x753171a5a17575a37531))).map Grid.toRows)
private def box27686_22_gram1770_run0 : Option (Grid 12) := box27686_22_gram1770_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1770_run0_eq : (box27686_22_gram1766_right.bind (run row27686Orientation.signs 5 0x753171a5a17575a37531)) = box27686_22_gram1770_run0 := by decide +kernel

private theorem box27686_22_gram1770_run : box27686_22_gram1766_right.bind (run row27686Orientation.signs 5 0x753171a5a17575a37531) = box27686_22_gram1770_run0 :=
  box27686_22_gram1770_run0_eq

def box27686_22_gram1770 : Tree 12 := .close 5 0x753171a5a17575a37531
private theorem box27686_22_gram1770_checked : box27686_22_gram1770.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1766_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1770_run (by decide +kernel)

def box27686_22_gram1766 : Tree 12 := .split 18 0x9753537175a35371a35175a35371a35175a35371a35175a35371a351507375a153717051 3 7 (77677080496701) box27686_22_gram1767 box27686_22_gram1770
private theorem box27686_22_gram1766_checked : box27686_22_gram1766.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1764_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1766_run box27686_22_gram1766_left_eq box27686_22_gram1766_right_eq box27686_22_gram1767_checked box27686_22_gram1770_checked

def box27686_22_gram1764 : Tree 12 := .split 6 0x75a3a3515341547143a775a3 1 7 (-93948630028777) box27686_22_gram1765 box27686_22_gram1766
private theorem box27686_22_gram1764_checked : box27686_22_gram1764.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1763_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1764_run box27686_22_gram1764_left_eq box27686_22_gram1764_right_eq box27686_22_gram1765_checked box27686_22_gram1766_checked

private def box27686_22_gram1771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1763_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_22_gram1771_run0 : Option (Grid 12) := box27686_22_gram1771_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1771_run0_eq : (box27686_22_gram1763_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_22_gram1771_run0 := by decide +kernel

private theorem box27686_22_gram1771_run : box27686_22_gram1763_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_22_gram1771_run0 :=
  box27686_22_gram1771_run0_eq

def box27686_22_gram1771 : Tree 12 := .close 1 0xa031
private theorem box27686_22_gram1771_checked : box27686_22_gram1771.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1763_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1771_run (by decide +kernel)

def box27686_22_gram1763 : Tree 12 := .split 0 0x0 1 10 (185218842860347) box27686_22_gram1764 box27686_22_gram1771
private theorem box27686_22_gram1763_checked : box27686_22_gram1763.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1762_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1763_run box27686_22_gram1763_left_eq box27686_22_gram1763_right_eq box27686_22_gram1764_checked box27686_22_gram1771_checked

private def box27686_22_gram1772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1762_right.bind (run row27686Orientation.signs 3 0xa17575a37531))).map Grid.toRows)
private def box27686_22_gram1772_run0 : Option (Grid 12) := box27686_22_gram1772_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1772_run0_eq : (box27686_22_gram1762_right.bind (run row27686Orientation.signs 3 0xa17575a37531)) = box27686_22_gram1772_run0 := by decide +kernel

private theorem box27686_22_gram1772_run : box27686_22_gram1762_right.bind (run row27686Orientation.signs 3 0xa17575a37531) = box27686_22_gram1772_run0 :=
  box27686_22_gram1772_run0_eq

def box27686_22_gram1772 : Tree 12 := .close 3 0xa17575a37531
private theorem box27686_22_gram1772_checked : box27686_22_gram1772.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1762_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1772_run (by decide +kernel)

def box27686_22_gram1762 : Tree 12 := .split 5 0x954175a154a1a471a351 3 7 (89527927366841) box27686_22_gram1763 box27686_22_gram1772
theorem box27686_22_gram1762_checked : box27686_22_gram1762.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1712_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1762_run box27686_22_gram1762_left_eq box27686_22_gram1762_right_eq box27686_22_gram1763_checked box27686_22_gram1772_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
