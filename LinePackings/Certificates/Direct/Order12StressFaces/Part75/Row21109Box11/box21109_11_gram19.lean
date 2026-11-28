module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box11.Bounds

/-! # Gram checks for row 21109 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21109_11_gram19_run : box21109_11_gram5_right.bind (run row21109Orientation.signs 0 0x0) = box21109_11_gram5_right :=
  run_from_zero row21109Orientation.signs 0 box21109_11_gram5_right

private def box21109_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_11_gram5_right 0 0 0 7 (192719787808542) false).map Grid.toRows)
private def box21109_11_gram19_left : Option (Grid 12) := box21109_11_gram19_leftRows.map Grid.ofRows
private theorem box21109_11_gram19_left_eq : splitChild? row21109Orientation.signs box21109_11_gram5_right 0 0 0 7 (192719787808542) false = box21109_11_gram19_left := by decide +kernel

private def box21109_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_11_gram5_right 0 0 0 7 (192719787808542) true).map Grid.toRows)
private def box21109_11_gram19_right : Option (Grid 12) := box21109_11_gram19_rightRows.map Grid.ofRows
private theorem box21109_11_gram19_right_eq : splitChild? row21109Orientation.signs box21109_11_gram5_right 0 0 0 7 (192719787808542) true = box21109_11_gram19_right := by decide +kernel

private theorem box21109_11_gram20_run : box21109_11_gram19_left.bind (run row21109Orientation.signs 0 0x0) = box21109_11_gram19_left :=
  run_from_zero row21109Orientation.signs 0 box21109_11_gram19_left

private def box21109_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_11_gram19_left 0 0 1 2 (72483387262767) false).map Grid.toRows)
private def box21109_11_gram20_left : Option (Grid 12) := box21109_11_gram20_leftRows.map Grid.ofRows
private theorem box21109_11_gram20_left_eq : splitChild? row21109Orientation.signs box21109_11_gram19_left 0 0 1 2 (72483387262767) false = box21109_11_gram20_left := by decide +kernel

private def box21109_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_11_gram19_left 0 0 1 2 (72483387262767) true).map Grid.toRows)
private def box21109_11_gram20_right : Option (Grid 12) := box21109_11_gram20_rightRows.map Grid.ofRows
private theorem box21109_11_gram20_right_eq : splitChild? row21109Orientation.signs box21109_11_gram19_left 0 0 1 2 (72483387262767) true = box21109_11_gram20_right := by decide +kernel

private def box21109_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram20_left.bind (run row21109Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21109_11_gram21_run0 : Option (Grid 12) := box21109_11_gram21_run0Rows.map Grid.ofRows
private theorem box21109_11_gram21_run0_eq : (box21109_11_gram20_left.bind (run row21109Orientation.signs 2 0x10323251)) = box21109_11_gram21_run0 := by decide +kernel

private theorem box21109_11_gram21_run : box21109_11_gram20_left.bind (run row21109Orientation.signs 2 0x10323251) = box21109_11_gram21_run0 :=
  box21109_11_gram21_run0_eq

def box21109_11_gram21 : Tree 12 := .close 2 0x10323251
private theorem box21109_11_gram21_checked : box21109_11_gram21.checkToFrom row21109Orientation.signs (fun _ => false) box21109_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box21109_11_gram21_run (by decide +kernel)

private def box21109_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram20_right.bind (run row21109Orientation.signs 1 0x3210))).map Grid.toRows)
private def box21109_11_gram22_run0 : Option (Grid 12) := box21109_11_gram22_run0Rows.map Grid.ofRows
private theorem box21109_11_gram22_run0_eq : (box21109_11_gram20_right.bind (run row21109Orientation.signs 1 0x3210)) = box21109_11_gram22_run0 := by decide +kernel

private theorem box21109_11_gram22_run : box21109_11_gram20_right.bind (run row21109Orientation.signs 1 0x3210) = box21109_11_gram22_run0 :=
  box21109_11_gram22_run0_eq

private def box21109_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_11_gram22_run0 0 0 0 7 (184414970841560) false).map Grid.toRows)
private def box21109_11_gram22_left : Option (Grid 12) := box21109_11_gram22_leftRows.map Grid.ofRows
private theorem box21109_11_gram22_left_eq : splitChild? row21109Orientation.signs box21109_11_gram22_run0 0 0 0 7 (184414970841560) false = box21109_11_gram22_left := by decide +kernel

private def box21109_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_11_gram22_run0 0 0 0 7 (184414970841560) true).map Grid.toRows)
private def box21109_11_gram22_right : Option (Grid 12) := box21109_11_gram22_rightRows.map Grid.ofRows
private theorem box21109_11_gram22_right_eq : splitChild? row21109Orientation.signs box21109_11_gram22_run0 0 0 0 7 (184414970841560) true = box21109_11_gram22_right := by decide +kernel

private def box21109_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram22_left.bind (run row21109Orientation.signs 12 0x614060526521614065436052652163406140605265216543))).map Grid.toRows)
private def box21109_11_gram23_run0 : Option (Grid 12) := box21109_11_gram23_run0Rows.map Grid.ofRows
private theorem box21109_11_gram23_run0_eq : (box21109_11_gram22_left.bind (run row21109Orientation.signs 12 0x614060526521614065436052652163406140605265216543)) = box21109_11_gram23_run0 := by decide +kernel

private theorem box21109_11_gram23_run : box21109_11_gram22_left.bind (run row21109Orientation.signs 12 0x614060526521614065436052652163406140605265216543) = box21109_11_gram23_run0 :=
  box21109_11_gram23_run0_eq

private def box21109_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_11_gram23_run0 0 0 1 2 (79948610035478) false).map Grid.toRows)
private def box21109_11_gram23_left : Option (Grid 12) := box21109_11_gram23_leftRows.map Grid.ofRows
private theorem box21109_11_gram23_left_eq : splitChild? row21109Orientation.signs box21109_11_gram23_run0 0 0 1 2 (79948610035478) false = box21109_11_gram23_left := by decide +kernel

private def box21109_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_11_gram23_run0 0 0 1 2 (79948610035478) true).map Grid.toRows)
private def box21109_11_gram23_right : Option (Grid 12) := box21109_11_gram23_rightRows.map Grid.ofRows
private theorem box21109_11_gram23_right_eq : splitChild? row21109Orientation.signs box21109_11_gram23_run0 0 0 1 2 (79948610035478) true = box21109_11_gram23_right := by decide +kernel

private def box21109_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram23_left.bind (run row21109Orientation.signs 22 0xa8b686717621a6406140a6b8a054a45360526542813286718271543142317621652153215021712042103210))).map Grid.toRows)
private def box21109_11_gram24_run0 : Option (Grid 12) := box21109_11_gram24_run0Rows.map Grid.ofRows
private theorem box21109_11_gram24_run0_eq : (box21109_11_gram23_left.bind (run row21109Orientation.signs 22 0xa8b686717621a6406140a6b8a054a45360526542813286718271543142317621652153215021712042103210)) = box21109_11_gram24_run0 := by decide +kernel

private theorem box21109_11_gram24_run : box21109_11_gram23_left.bind (run row21109Orientation.signs 22 0xa8b686717621a6406140a6b8a054a45360526542813286718271543142317621652153215021712042103210) = box21109_11_gram24_run0 :=
  box21109_11_gram24_run0_eq

def box21109_11_gram24 : Tree 12 := .close 22 0xa8b686717621a6406140a6b8a054a45360526542813286718271543142317621652153215021712042103210
private theorem box21109_11_gram24_checked : box21109_11_gram24.checkToFrom row21109Orientation.signs (fun _ => false) box21109_11_gram23_left = true :=
  Tree.checkToFrom_close_eq box21109_11_gram24_run (by decide +kernel)

private def box21109_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram23_right.bind (run row21109Orientation.signs 32 0x60a9a6b8907690a4a054a0436072768196a0a460964086baa6b89076a05486717621a460a6409640614086baa6b890766052a4328132867176216521a64096406140a054905495a3a253825360526542a4328132827154314231652153215021712042103210))).map Grid.toRows)
private def box21109_11_gram25_run0 : Option (Grid 12) := box21109_11_gram25_run0Rows.map Grid.ofRows
private theorem box21109_11_gram25_run0_eq : (box21109_11_gram23_right.bind (run row21109Orientation.signs 32 0x60a9a6b8907690a4a054a0436072768196a0a460964086baa6b89076a05486717621a460a6409640614086baa6b890766052a4328132867176216521a64096406140a054905495a3a253825360526542a4328132827154314231652153215021712042103210)) = box21109_11_gram25_run0 := by decide +kernel

private def box21109_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram25_run0.bind (run row21109Orientation.signs 19 0x60a9a6b8907690a4a054a0436072768196a0a460964086baa6b89076a05486717621a460a640))).map Grid.toRows)
private def box21109_11_gram25_run32 : Option (Grid 12) := box21109_11_gram25_run32Rows.map Grid.ofRows
private theorem box21109_11_gram25_run32_eq : (box21109_11_gram25_run0.bind (run row21109Orientation.signs 19 0x60a9a6b8907690a4a054a0436072768196a0a460964086baa6b89076a05486717621a460a640)) = box21109_11_gram25_run32 := by decide +kernel

private theorem box21109_11_gram25_run : box21109_11_gram23_right.bind (run row21109Orientation.signs 51 0x60a9a6b8907690a4a054a0436072768196a0a460964086baa6b89076a05486717621a460a6409640614086baa6b890766052a4328132867176216521a64096406140a054905495a3a253825360526542a4328132827154314231652153215021712042103210) = box21109_11_gram25_run32 :=
  run_from_eq row21109Orientation.signs 32 19 0x60a9a6b8907690a4a054a0436072768196a0a460964086baa6b89076a05486717621a460a6409640614086baa6b890766052a4328132867176216521a64096406140a054905495a3a253825360526542a4328132827154314231652153215021712042103210 box21109_11_gram25_run0_eq (box21109_11_gram25_run32_eq)

def box21109_11_gram25 : Tree 12 := .close 51 0x60a9a6b8907690a4a054a0436072768196a0a460964086baa6b89076a05486717621a460a6409640614086baa6b890766052a4328132867176216521a64096406140a054905495a3a253825360526542a4328132827154314231652153215021712042103210
private theorem box21109_11_gram25_checked : box21109_11_gram25.checkToFrom row21109Orientation.signs (fun _ => false) box21109_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box21109_11_gram25_run (by decide +kernel)

def box21109_11_gram23 : Tree 12 := .split 12 0x614060526521614065436052652163406140605265216543 1 2 (79948610035478) box21109_11_gram24 box21109_11_gram25
private theorem box21109_11_gram23_checked : box21109_11_gram23.checkToFrom row21109Orientation.signs (fun _ => false) box21109_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box21109_11_gram23_run box21109_11_gram23_left_eq box21109_11_gram23_right_eq box21109_11_gram24_checked box21109_11_gram25_checked

private def box21109_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram22_right.bind (run row21109Orientation.signs 13 0x6140605281328271652161406052813282716521654361407120))).map Grid.toRows)
private def box21109_11_gram26_run0 : Option (Grid 12) := box21109_11_gram26_run0Rows.map Grid.ofRows
private theorem box21109_11_gram26_run0_eq : (box21109_11_gram22_right.bind (run row21109Orientation.signs 13 0x6140605281328271652161406052813282716521654361407120)) = box21109_11_gram26_run0 := by decide +kernel

private theorem box21109_11_gram26_run : box21109_11_gram22_right.bind (run row21109Orientation.signs 13 0x6140605281328271652161406052813282716521654361407120) = box21109_11_gram26_run0 :=
  box21109_11_gram26_run0_eq

private def box21109_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_11_gram26_run0 0 0 1 2 (79948610035478) false).map Grid.toRows)
private def box21109_11_gram26_left : Option (Grid 12) := box21109_11_gram26_leftRows.map Grid.ofRows
private theorem box21109_11_gram26_left_eq : splitChild? row21109Orientation.signs box21109_11_gram26_run0 0 0 1 2 (79948610035478) false = box21109_11_gram26_left := by decide +kernel

private def box21109_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_11_gram26_run0 0 0 1 2 (79948610035478) true).map Grid.toRows)
private def box21109_11_gram26_right : Option (Grid 12) := box21109_11_gram26_rightRows.map Grid.ofRows
private theorem box21109_11_gram26_right_eq : splitChild? row21109Orientation.signs box21109_11_gram26_run0 0 0 1 2 (79948610035478) true = box21109_11_gram26_right := by decide +kernel

private def box21109_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram26_left.bind (run row21109Orientation.signs 17 0xa8b686717621a640614086baa6b8a054a45360526542867154314231762153215021))).map Grid.toRows)
private def box21109_11_gram27_run0 : Option (Grid 12) := box21109_11_gram27_run0Rows.map Grid.ofRows
private theorem box21109_11_gram27_run0_eq : (box21109_11_gram26_left.bind (run row21109Orientation.signs 17 0xa8b686717621a640614086baa6b8a054a45360526542867154314231762153215021)) = box21109_11_gram27_run0 := by decide +kernel

private theorem box21109_11_gram27_run : box21109_11_gram26_left.bind (run row21109Orientation.signs 17 0xa8b686717621a640614086baa6b8a054a45360526542867154314231762153215021) = box21109_11_gram27_run0 :=
  box21109_11_gram27_run0_eq

def box21109_11_gram27 : Tree 12 := .close 17 0xa8b686717621a640614086baa6b8a054a45360526542867154314231762153215021
private theorem box21109_11_gram27_checked : box21109_11_gram27.checkToFrom row21109Orientation.signs (fun _ => false) box21109_11_gram26_left = true :=
  Tree.checkToFrom_close_eq box21109_11_gram27_run (by decide +kernel)

private def box21109_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram26_right.bind (run row21109Orientation.signs 32 0xa8b686717621a640614086baa6b8a0546052a43281328671827176216521a460a64061405410a6b8a054a25360526542a432813286718271543142317621652153215021712042103210))).map Grid.toRows)
private def box21109_11_gram28_run0 : Option (Grid 12) := box21109_11_gram28_run0Rows.map Grid.ofRows
private theorem box21109_11_gram28_run0_eq : (box21109_11_gram26_right.bind (run row21109Orientation.signs 32 0xa8b686717621a640614086baa6b8a0546052a43281328671827176216521a460a64061405410a6b8a054a25360526542a432813286718271543142317621652153215021712042103210)) = box21109_11_gram28_run0 := by decide +kernel

private def box21109_11_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram28_run0.bind (run row21109Orientation.signs 5 0xa8b686717621a6406140))).map Grid.toRows)
private def box21109_11_gram28_run32 : Option (Grid 12) := box21109_11_gram28_run32Rows.map Grid.ofRows
private theorem box21109_11_gram28_run32_eq : (box21109_11_gram28_run0.bind (run row21109Orientation.signs 5 0xa8b686717621a6406140)) = box21109_11_gram28_run32 := by decide +kernel

private theorem box21109_11_gram28_run : box21109_11_gram26_right.bind (run row21109Orientation.signs 37 0xa8b686717621a640614086baa6b8a0546052a43281328671827176216521a460a64061405410a6b8a054a25360526542a432813286718271543142317621652153215021712042103210) = box21109_11_gram28_run32 :=
  run_from_eq row21109Orientation.signs 32 5 0xa8b686717621a640614086baa6b8a0546052a43281328671827176216521a460a64061405410a6b8a054a25360526542a432813286718271543142317621652153215021712042103210 box21109_11_gram28_run0_eq (box21109_11_gram28_run32_eq)

def box21109_11_gram28 : Tree 12 := .close 37 0xa8b686717621a640614086baa6b8a0546052a43281328671827176216521a460a64061405410a6b8a054a25360526542a432813286718271543142317621652153215021712042103210
private theorem box21109_11_gram28_checked : box21109_11_gram28.checkToFrom row21109Orientation.signs (fun _ => false) box21109_11_gram26_right = true :=
  Tree.checkToFrom_close_eq box21109_11_gram28_run (by decide +kernel)

def box21109_11_gram26 : Tree 12 := .split 13 0x6140605281328271652161406052813282716521654361407120 1 2 (79948610035478) box21109_11_gram27 box21109_11_gram28
private theorem box21109_11_gram26_checked : box21109_11_gram26.checkToFrom row21109Orientation.signs (fun _ => false) box21109_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box21109_11_gram26_run box21109_11_gram26_left_eq box21109_11_gram26_right_eq box21109_11_gram27_checked box21109_11_gram28_checked

def box21109_11_gram22 : Tree 12 := .split 1 0x3210 0 7 (184414970841560) box21109_11_gram23 box21109_11_gram26
private theorem box21109_11_gram22_checked : box21109_11_gram22.checkToFrom row21109Orientation.signs (fun _ => false) box21109_11_gram20_right = true :=
  Tree.checkToFrom_split_eq box21109_11_gram22_run box21109_11_gram22_left_eq box21109_11_gram22_right_eq box21109_11_gram23_checked box21109_11_gram26_checked

def box21109_11_gram20 : Tree 12 := .split 0 0x0 1 2 (72483387262767) box21109_11_gram21 box21109_11_gram22
private theorem box21109_11_gram20_checked : box21109_11_gram20.checkToFrom row21109Orientation.signs (fun _ => false) box21109_11_gram19_left = true :=
  Tree.checkToFrom_split_eq box21109_11_gram20_run box21109_11_gram20_left_eq box21109_11_gram20_right_eq box21109_11_gram21_checked box21109_11_gram22_checked

private theorem box21109_11_gram29_run : box21109_11_gram19_right.bind (run row21109Orientation.signs 0 0x0) = box21109_11_gram19_right :=
  run_from_zero row21109Orientation.signs 0 box21109_11_gram19_right

private def box21109_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_11_gram19_right 0 0 1 2 (72483387262767) false).map Grid.toRows)
private def box21109_11_gram29_left : Option (Grid 12) := box21109_11_gram29_leftRows.map Grid.ofRows
private theorem box21109_11_gram29_left_eq : splitChild? row21109Orientation.signs box21109_11_gram19_right 0 0 1 2 (72483387262767) false = box21109_11_gram29_left := by decide +kernel

private def box21109_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_11_gram19_right 0 0 1 2 (72483387262767) true).map Grid.toRows)
private def box21109_11_gram29_right : Option (Grid 12) := box21109_11_gram29_rightRows.map Grid.ofRows
private theorem box21109_11_gram29_right_eq : splitChild? row21109Orientation.signs box21109_11_gram19_right 0 0 1 2 (72483387262767) true = box21109_11_gram29_right := by decide +kernel

private def box21109_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram29_left.bind (run row21109Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21109_11_gram30_run0 : Option (Grid 12) := box21109_11_gram30_run0Rows.map Grid.ofRows
private theorem box21109_11_gram30_run0_eq : (box21109_11_gram29_left.bind (run row21109Orientation.signs 2 0x10323251)) = box21109_11_gram30_run0 := by decide +kernel

private theorem box21109_11_gram30_run : box21109_11_gram29_left.bind (run row21109Orientation.signs 2 0x10323251) = box21109_11_gram30_run0 :=
  box21109_11_gram30_run0_eq

def box21109_11_gram30 : Tree 12 := .close 2 0x10323251
private theorem box21109_11_gram30_checked : box21109_11_gram30.checkToFrom row21109Orientation.signs (fun _ => false) box21109_11_gram29_left = true :=
  Tree.checkToFrom_close_eq box21109_11_gram30_run (by decide +kernel)

private def box21109_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram29_right.bind (run row21109Orientation.signs 32 0x86baa6b8605281328671827176216521614086baa6b865436052813286718271762165216340614086baa6b8a054654360528671762165216340614086baa6b865436052813286718271762165216340614086baa6b886baa6b865436052813286718271762165216340614086baa6b865436052813286718271762165216340614086baa6b86543605281328671827176216521634061406052813282716521614054108453a2536543a43253215021712042103210))).map Grid.toRows)
private def box21109_11_gram31_run0 : Option (Grid 12) := box21109_11_gram31_run0Rows.map Grid.ofRows
private theorem box21109_11_gram31_run0_eq : (box21109_11_gram29_right.bind (run row21109Orientation.signs 32 0x86baa6b8605281328671827176216521614086baa6b865436052813286718271762165216340614086baa6b8a054654360528671762165216340614086baa6b865436052813286718271762165216340614086baa6b886baa6b865436052813286718271762165216340614086baa6b865436052813286718271762165216340614086baa6b86543605281328671827176216521634061406052813282716521614054108453a2536543a43253215021712042103210)) = box21109_11_gram31_run0 := by decide +kernel

private def box21109_11_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram31_run0.bind (run row21109Orientation.signs 32 0x86baa6b8605281328671827176216521614086baa6b865436052813286718271762165216340614086baa6b8a054654360528671762165216340614086baa6b865436052813286718271762165216340614086baa6b886baa6b865436052813286718271762165216340614086baa6b8654360528132))).map Grid.toRows)
private def box21109_11_gram31_run32 : Option (Grid 12) := box21109_11_gram31_run32Rows.map Grid.ofRows
private theorem box21109_11_gram31_run32_eq : (box21109_11_gram31_run0.bind (run row21109Orientation.signs 32 0x86baa6b8605281328671827176216521614086baa6b865436052813286718271762165216340614086baa6b8a054654360528671762165216340614086baa6b865436052813286718271762165216340614086baa6b886baa6b865436052813286718271762165216340614086baa6b8654360528132)) = box21109_11_gram31_run32 := by decide +kernel

private def box21109_11_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram31_run32.bind (run row21109Orientation.signs 27 0x86baa6b8605281328671827176216521614086baa6b865436052813286718271762165216340614086baa6b8a0546543605286717621))).map Grid.toRows)
private def box21109_11_gram31_run64 : Option (Grid 12) := box21109_11_gram31_run64Rows.map Grid.ofRows
private theorem box21109_11_gram31_run64_eq : (box21109_11_gram31_run32.bind (run row21109Orientation.signs 27 0x86baa6b8605281328671827176216521614086baa6b865436052813286718271762165216340614086baa6b8a0546543605286717621)) = box21109_11_gram31_run64 := by decide +kernel

private theorem box21109_11_gram31_run : box21109_11_gram29_right.bind (run row21109Orientation.signs 91 0x86baa6b8605281328671827176216521614086baa6b865436052813286718271762165216340614086baa6b8a054654360528671762165216340614086baa6b865436052813286718271762165216340614086baa6b886baa6b865436052813286718271762165216340614086baa6b865436052813286718271762165216340614086baa6b86543605281328671827176216521634061406052813282716521614054108453a2536543a43253215021712042103210) = box21109_11_gram31_run64 :=
  run_from_eq row21109Orientation.signs 32 59 0x86baa6b8605281328671827176216521614086baa6b865436052813286718271762165216340614086baa6b8a054654360528671762165216340614086baa6b865436052813286718271762165216340614086baa6b886baa6b865436052813286718271762165216340614086baa6b865436052813286718271762165216340614086baa6b86543605281328671827176216521634061406052813282716521614054108453a2536543a43253215021712042103210 box21109_11_gram31_run0_eq (run_from_eq row21109Orientation.signs 32 27 0x86baa6b8605281328671827176216521614086baa6b865436052813286718271762165216340614086baa6b8a054654360528671762165216340614086baa6b865436052813286718271762165216340614086baa6b886baa6b865436052813286718271762165216340614086baa6b8654360528132 box21109_11_gram31_run32_eq (box21109_11_gram31_run64_eq))

private def box21109_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_11_gram31_run64 0 0 0 7 (201024604775524) false).map Grid.toRows)
private def box21109_11_gram31_left : Option (Grid 12) := box21109_11_gram31_leftRows.map Grid.ofRows
private theorem box21109_11_gram31_left_eq : splitChild? row21109Orientation.signs box21109_11_gram31_run64 0 0 0 7 (201024604775524) false = box21109_11_gram31_left := by decide +kernel

private def box21109_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_11_gram31_run64 0 0 0 7 (201024604775524) true).map Grid.toRows)
private def box21109_11_gram31_right : Option (Grid 12) := box21109_11_gram31_rightRows.map Grid.ofRows
private theorem box21109_11_gram31_right_eq : splitChild? row21109Orientation.signs box21109_11_gram31_run64 0 0 0 7 (201024604775524) true = box21109_11_gram31_right := by decide +kernel

private def box21109_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram31_left.bind (run row21109Orientation.signs 26 0x86baa6b8a054a162605281328271a460614086baa6b8867186baa6b8a18765436052813286718271a75176216521634061407120))).map Grid.toRows)
private def box21109_11_gram32_run0 : Option (Grid 12) := box21109_11_gram32_run0Rows.map Grid.ofRows
private theorem box21109_11_gram32_run0_eq : (box21109_11_gram31_left.bind (run row21109Orientation.signs 26 0x86baa6b8a054a162605281328271a460614086baa6b8867186baa6b8a18765436052813286718271a75176216521634061407120)) = box21109_11_gram32_run0 := by decide +kernel

private theorem box21109_11_gram32_run : box21109_11_gram31_left.bind (run row21109Orientation.signs 26 0x86baa6b8a054a162605281328271a460614086baa6b8867186baa6b8a18765436052813286718271a75176216521634061407120) = box21109_11_gram32_run0 :=
  box21109_11_gram32_run0_eq

private def box21109_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_11_gram32_run0 0 0 1 2 (79948610035478) false).map Grid.toRows)
private def box21109_11_gram32_left : Option (Grid 12) := box21109_11_gram32_leftRows.map Grid.ofRows
private theorem box21109_11_gram32_left_eq : splitChild? row21109Orientation.signs box21109_11_gram32_run0 0 0 1 2 (79948610035478) false = box21109_11_gram32_left := by decide +kernel

private def box21109_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_11_gram32_run0 0 0 1 2 (79948610035478) true).map Grid.toRows)
private def box21109_11_gram32_right : Option (Grid 12) := box21109_11_gram32_rightRows.map Grid.ofRows
private theorem box21109_11_gram32_right_eq : splitChild? row21109Orientation.signs box21109_11_gram32_run0 0 0 1 2 (79948610035478) true = box21109_11_gram32_right := by decide +kernel

private def box21109_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram32_left.bind (run row21109Orientation.signs 16 0x8162813282718261614086baa6b860526542813286718271a621762171204210))).map Grid.toRows)
private def box21109_11_gram33_run0 : Option (Grid 12) := box21109_11_gram33_run0Rows.map Grid.ofRows
private theorem box21109_11_gram33_run0_eq : (box21109_11_gram32_left.bind (run row21109Orientation.signs 16 0x8162813282718261614086baa6b860526542813286718271a621762171204210)) = box21109_11_gram33_run0 := by decide +kernel

private theorem box21109_11_gram33_run : box21109_11_gram32_left.bind (run row21109Orientation.signs 16 0x8162813282718261614086baa6b860526542813286718271a621762171204210) = box21109_11_gram33_run0 :=
  box21109_11_gram33_run0_eq

def box21109_11_gram33 : Tree 12 := .close 16 0x8162813282718261614086baa6b860526542813286718271a621762171204210
private theorem box21109_11_gram33_checked : box21109_11_gram33.checkToFrom row21109Orientation.signs (fun _ => false) box21109_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box21109_11_gram33_run (by decide +kernel)

private def box21109_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram32_right.bind (run row21109Orientation.signs 24 0xa8b686717621a640614086baa6b8a05460526542a432813286718271543142317621652153215021a460712042103210))).map Grid.toRows)
private def box21109_11_gram34_run0 : Option (Grid 12) := box21109_11_gram34_run0Rows.map Grid.ofRows
private theorem box21109_11_gram34_run0_eq : (box21109_11_gram32_right.bind (run row21109Orientation.signs 24 0xa8b686717621a640614086baa6b8a05460526542a432813286718271543142317621652153215021a460712042103210)) = box21109_11_gram34_run0 := by decide +kernel

private theorem box21109_11_gram34_run : box21109_11_gram32_right.bind (run row21109Orientation.signs 24 0xa8b686717621a640614086baa6b8a05460526542a432813286718271543142317621652153215021a460712042103210) = box21109_11_gram34_run0 :=
  box21109_11_gram34_run0_eq

def box21109_11_gram34 : Tree 12 := .close 24 0xa8b686717621a640614086baa6b8a05460526542a432813286718271543142317621652153215021a460712042103210
private theorem box21109_11_gram34_checked : box21109_11_gram34.checkToFrom row21109Orientation.signs (fun _ => false) box21109_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box21109_11_gram34_run (by decide +kernel)

def box21109_11_gram32 : Tree 12 := .split 26 0x86baa6b8a054a162605281328271a460614086baa6b8867186baa6b8a18765436052813286718271a75176216521634061407120 1 2 (79948610035478) box21109_11_gram33 box21109_11_gram34
private theorem box21109_11_gram32_checked : box21109_11_gram32.checkToFrom row21109Orientation.signs (fun _ => false) box21109_11_gram31_left = true :=
  Tree.checkToFrom_split_eq box21109_11_gram32_run box21109_11_gram32_left_eq box21109_11_gram32_right_eq box21109_11_gram33_checked box21109_11_gram34_checked

private def box21109_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram31_right.bind (run row21109Orientation.signs 32 0xa8b686717621a640614086baa6b8a054a04360a2813286b186718271a261a460a6406140a6b8b1a5a054a043a1626052a132813286b18671b5718271a26176216521a460a6406140a6b8b1a5a0546543a043a1626052a13281328671b5718271a26176216521a4606340614086baa6b8b176b1a5b584a0546543a162605281328671827176216521a4606340614086baa6b8a187b486a054a79365436052813286718271762165217321a460634061407120))).map Grid.toRows)
private def box21109_11_gram35_run0 : Option (Grid 12) := box21109_11_gram35_run0Rows.map Grid.ofRows
private theorem box21109_11_gram35_run0_eq : (box21109_11_gram31_right.bind (run row21109Orientation.signs 32 0xa8b686717621a640614086baa6b8a054a04360a2813286b186718271a261a460a6406140a6b8b1a5a054a043a1626052a132813286b18671b5718271a26176216521a460a6406140a6b8b1a5a0546543a043a1626052a13281328671b5718271a26176216521a4606340614086baa6b8b176b1a5b584a0546543a162605281328671827176216521a4606340614086baa6b8a187b486a054a79365436052813286718271762165217321a460634061407120)) = box21109_11_gram35_run0 := by decide +kernel

private def box21109_11_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram35_run0.bind (run row21109Orientation.signs 32 0xa8b686717621a640614086baa6b8a054a04360a2813286b186718271a261a460a6406140a6b8b1a5a054a043a1626052a132813286b18671b5718271a26176216521a460a6406140a6b8b1a5a0546543a043a1626052a13281328671b5718271a26176216521a4606340614086baa6b8b176))).map Grid.toRows)
private def box21109_11_gram35_run32 : Option (Grid 12) := box21109_11_gram35_run32Rows.map Grid.ofRows
private theorem box21109_11_gram35_run32_eq : (box21109_11_gram35_run0.bind (run row21109Orientation.signs 32 0xa8b686717621a640614086baa6b8a054a04360a2813286b186718271a261a460a6406140a6b8b1a5a054a043a1626052a132813286b18671b5718271a26176216521a460a6406140a6b8b1a5a0546543a043a1626052a13281328671b5718271a26176216521a4606340614086baa6b8b176)) = box21109_11_gram35_run32 := by decide +kernel

private def box21109_11_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram35_run32.bind (run row21109Orientation.signs 25 0xa8b686717621a640614086baa6b8a054a04360a2813286b186718271a261a460a6406140a6b8b1a5a054a043a1626052a132))).map Grid.toRows)
private def box21109_11_gram35_run64 : Option (Grid 12) := box21109_11_gram35_run64Rows.map Grid.ofRows
private theorem box21109_11_gram35_run64_eq : (box21109_11_gram35_run32.bind (run row21109Orientation.signs 25 0xa8b686717621a640614086baa6b8a054a04360a2813286b186718271a261a460a6406140a6b8b1a5a054a043a1626052a132)) = box21109_11_gram35_run64 := by decide +kernel

private theorem box21109_11_gram35_run : box21109_11_gram31_right.bind (run row21109Orientation.signs 89 0xa8b686717621a640614086baa6b8a054a04360a2813286b186718271a261a460a6406140a6b8b1a5a054a043a1626052a132813286b18671b5718271a26176216521a460a6406140a6b8b1a5a0546543a043a1626052a13281328671b5718271a26176216521a4606340614086baa6b8b176b1a5b584a0546543a162605281328671827176216521a4606340614086baa6b8a187b486a054a79365436052813286718271762165217321a460634061407120) = box21109_11_gram35_run64 :=
  run_from_eq row21109Orientation.signs 32 57 0xa8b686717621a640614086baa6b8a054a04360a2813286b186718271a261a460a6406140a6b8b1a5a054a043a1626052a132813286b18671b5718271a26176216521a460a6406140a6b8b1a5a0546543a043a1626052a13281328671b5718271a26176216521a4606340614086baa6b8b176b1a5b584a0546543a162605281328671827176216521a4606340614086baa6b8a187b486a054a79365436052813286718271762165217321a460634061407120 box21109_11_gram35_run0_eq (run_from_eq row21109Orientation.signs 32 25 0xa8b686717621a640614086baa6b8a054a04360a2813286b186718271a261a460a6406140a6b8b1a5a054a043a1626052a132813286b18671b5718271a26176216521a460a6406140a6b8b1a5a0546543a043a1626052a13281328671b5718271a26176216521a4606340614086baa6b8b176 box21109_11_gram35_run32_eq (box21109_11_gram35_run64_eq))

def box21109_11_gram35 : Tree 12 := .close 89 0xa8b686717621a640614086baa6b8a054a04360a2813286b186718271a261a460a6406140a6b8b1a5a054a043a1626052a132813286b18671b5718271a26176216521a460a6406140a6b8b1a5a0546543a043a1626052a13281328671b5718271a26176216521a4606340614086baa6b8b176b1a5b584a0546543a162605281328671827176216521a4606340614086baa6b8a187b486a054a79365436052813286718271762165217321a460634061407120
private theorem box21109_11_gram35_checked : box21109_11_gram35.checkToFrom row21109Orientation.signs (fun _ => false) box21109_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box21109_11_gram35_run (by decide +kernel)

def box21109_11_gram31 : Tree 12 := .split 91 0x86baa6b8605281328671827176216521614086baa6b865436052813286718271762165216340614086baa6b8a054654360528671762165216340614086baa6b865436052813286718271762165216340614086baa6b886baa6b865436052813286718271762165216340614086baa6b865436052813286718271762165216340614086baa6b86543605281328671827176216521634061406052813282716521614054108453a2536543a43253215021712042103210 0 7 (201024604775524) box21109_11_gram32 box21109_11_gram35
private theorem box21109_11_gram31_checked : box21109_11_gram31.checkToFrom row21109Orientation.signs (fun _ => false) box21109_11_gram29_right = true :=
  Tree.checkToFrom_split_eq box21109_11_gram31_run box21109_11_gram31_left_eq box21109_11_gram31_right_eq box21109_11_gram32_checked box21109_11_gram35_checked

def box21109_11_gram29 : Tree 12 := .split 0 0x0 1 2 (72483387262767) box21109_11_gram30 box21109_11_gram31
private theorem box21109_11_gram29_checked : box21109_11_gram29.checkToFrom row21109Orientation.signs (fun _ => false) box21109_11_gram19_right = true :=
  Tree.checkToFrom_split_eq box21109_11_gram29_run box21109_11_gram29_left_eq box21109_11_gram29_right_eq box21109_11_gram30_checked box21109_11_gram31_checked

def box21109_11_gram19 : Tree 12 := .split 0 0x0 0 7 (192719787808542) box21109_11_gram20 box21109_11_gram29
theorem box21109_11_gram19_checked : box21109_11_gram19.checkToFrom row21109Orientation.signs (fun _ => false) box21109_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box21109_11_gram19_run box21109_11_gram19_left_eq box21109_11_gram19_right_eq box21109_11_gram20_checked box21109_11_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
