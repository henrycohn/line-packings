module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box12.Bounds

/-! # Gram checks for row 21109 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21109_12_gram19_run : box21109_12_gram5_right.bind (run row21109Orientation.signs 0 0x0) = box21109_12_gram5_right :=
  run_from_zero row21109Orientation.signs 0 box21109_12_gram5_right

private def box21109_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram5_right 0 0 0 7 (192974183545266) false).map Grid.toRows)
private def box21109_12_gram19_left : Option (Grid 12) := box21109_12_gram19_leftRows.map Grid.ofRows
private theorem box21109_12_gram19_left_eq : splitChild? row21109Orientation.signs box21109_12_gram5_right 0 0 0 7 (192974183545266) false = box21109_12_gram19_left := by decide +kernel

private def box21109_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram5_right 0 0 0 7 (192974183545266) true).map Grid.toRows)
private def box21109_12_gram19_right : Option (Grid 12) := box21109_12_gram19_rightRows.map Grid.ofRows
private theorem box21109_12_gram19_right_eq : splitChild? row21109Orientation.signs box21109_12_gram5_right 0 0 0 7 (192974183545266) true = box21109_12_gram19_right := by decide +kernel

private theorem box21109_12_gram20_run : box21109_12_gram19_left.bind (run row21109Orientation.signs 0 0x0) = box21109_12_gram19_left :=
  run_from_zero row21109Orientation.signs 0 box21109_12_gram19_left

private def box21109_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram19_left 0 0 1 2 (73336734555358) false).map Grid.toRows)
private def box21109_12_gram20_left : Option (Grid 12) := box21109_12_gram20_leftRows.map Grid.ofRows
private theorem box21109_12_gram20_left_eq : splitChild? row21109Orientation.signs box21109_12_gram19_left 0 0 1 2 (73336734555358) false = box21109_12_gram20_left := by decide +kernel

private def box21109_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram19_left 0 0 1 2 (73336734555358) true).map Grid.toRows)
private def box21109_12_gram20_right : Option (Grid 12) := box21109_12_gram20_rightRows.map Grid.ofRows
private theorem box21109_12_gram20_right_eq : splitChild? row21109Orientation.signs box21109_12_gram19_left 0 0 1 2 (73336734555358) true = box21109_12_gram20_right := by decide +kernel

private def box21109_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram20_left.bind (run row21109Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21109_12_gram21_run0 : Option (Grid 12) := box21109_12_gram21_run0Rows.map Grid.ofRows
private theorem box21109_12_gram21_run0_eq : (box21109_12_gram20_left.bind (run row21109Orientation.signs 2 0x10323251)) = box21109_12_gram21_run0 := by decide +kernel

private theorem box21109_12_gram21_run : box21109_12_gram20_left.bind (run row21109Orientation.signs 2 0x10323251) = box21109_12_gram21_run0 :=
  box21109_12_gram21_run0_eq

def box21109_12_gram21 : Tree 12 := .close 2 0x10323251
private theorem box21109_12_gram21_checked : box21109_12_gram21.checkToFrom row21109Orientation.signs (fun _ => false) box21109_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box21109_12_gram21_run (by decide +kernel)

private def box21109_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram20_right.bind (run row21109Orientation.signs 5 0x65436340825353213210))).map Grid.toRows)
private def box21109_12_gram22_run0 : Option (Grid 12) := box21109_12_gram22_run0Rows.map Grid.ofRows
private theorem box21109_12_gram22_run0_eq : (box21109_12_gram20_right.bind (run row21109Orientation.signs 5 0x65436340825353213210)) = box21109_12_gram22_run0 := by decide +kernel

private theorem box21109_12_gram22_run : box21109_12_gram20_right.bind (run row21109Orientation.signs 5 0x65436340825353213210) = box21109_12_gram22_run0 :=
  box21109_12_gram22_run0_eq

private def box21109_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram22_run0 0 0 0 7 (184611846493180) false).map Grid.toRows)
private def box21109_12_gram22_left : Option (Grid 12) := box21109_12_gram22_leftRows.map Grid.ofRows
private theorem box21109_12_gram22_left_eq : splitChild? row21109Orientation.signs box21109_12_gram22_run0 0 0 0 7 (184611846493180) false = box21109_12_gram22_left := by decide +kernel

private def box21109_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram22_run0 0 0 0 7 (184611846493180) true).map Grid.toRows)
private def box21109_12_gram22_right : Option (Grid 12) := box21109_12_gram22_rightRows.map Grid.ofRows
private theorem box21109_12_gram22_right_eq : splitChild? row21109Orientation.signs box21109_12_gram22_run0 0 0 0 7 (184611846493180) true = box21109_12_gram22_right := by decide +kernel

private def box21109_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram22_left.bind (run row21109Orientation.signs 31 0x6340614060526521614065436052652163406140654360526521634061406543605265216340614060526521614065438132827163406052652161407120))).map Grid.toRows)
private def box21109_12_gram23_run0 : Option (Grid 12) := box21109_12_gram23_run0Rows.map Grid.ofRows
private theorem box21109_12_gram23_run0_eq : (box21109_12_gram22_left.bind (run row21109Orientation.signs 31 0x6340614060526521614065436052652163406140654360526521634061406543605265216340614060526521614065438132827163406052652161407120)) = box21109_12_gram23_run0 := by decide +kernel

private theorem box21109_12_gram23_run : box21109_12_gram22_left.bind (run row21109Orientation.signs 31 0x6340614060526521614065436052652163406140654360526521634061406543605265216340614060526521614065438132827163406052652161407120) = box21109_12_gram23_run0 :=
  box21109_12_gram23_run0_eq

private def box21109_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram23_run0 0 0 1 2 (80769722226788) false).map Grid.toRows)
private def box21109_12_gram23_left : Option (Grid 12) := box21109_12_gram23_leftRows.map Grid.ofRows
private theorem box21109_12_gram23_left_eq : splitChild? row21109Orientation.signs box21109_12_gram23_run0 0 0 1 2 (80769722226788) false = box21109_12_gram23_left := by decide +kernel

private def box21109_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram23_run0 0 0 1 2 (80769722226788) true).map Grid.toRows)
private def box21109_12_gram23_right : Option (Grid 12) := box21109_12_gram23_rightRows.map Grid.ofRows
private theorem box21109_12_gram23_right_eq : splitChild? row21109Orientation.signs box21109_12_gram23_run0 0 0 1 2 (80769722226788) true = box21109_12_gram23_right := by decide +kernel

private def box21109_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram23_left.bind (run row21109Orientation.signs 26 0xa8b686717621a640614086baa6b8a054a653a4536543635260526542813286718271543142317621652153215021712042103210))).map Grid.toRows)
private def box21109_12_gram24_run0 : Option (Grid 12) := box21109_12_gram24_run0Rows.map Grid.ofRows
private theorem box21109_12_gram24_run0_eq : (box21109_12_gram23_left.bind (run row21109Orientation.signs 26 0xa8b686717621a640614086baa6b8a054a653a4536543635260526542813286718271543142317621652153215021712042103210)) = box21109_12_gram24_run0 := by decide +kernel

private theorem box21109_12_gram24_run : box21109_12_gram23_left.bind (run row21109Orientation.signs 26 0xa8b686717621a640614086baa6b8a054a653a4536543635260526542813286718271543142317621652153215021712042103210) = box21109_12_gram24_run0 :=
  box21109_12_gram24_run0_eq

def box21109_12_gram24 : Tree 12 := .close 26 0xa8b686717621a640614086baa6b8a054a653a4536543635260526542813286718271543142317621652153215021712042103210
private theorem box21109_12_gram24_checked : box21109_12_gram24.checkToFrom row21109Orientation.signs (fun _ => false) box21109_12_gram23_left = true :=
  Tree.checkToFrom_close_eq box21109_12_gram24_run (by decide +kernel)

private def box21109_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram23_right.bind (run row21109Orientation.signs 32 0x20979287908798a5987595a485a492a490a4a2648264a054805495a3a453a04384a2a382a4628532a261826186baa6b8a18786baa6b88671a7517621a640614086baa6b86052a432a13281328671827176216521a6406140a054a2538253605265427532a43281328271543142316521732153215021712042103210))).map Grid.toRows)
private def box21109_12_gram25_run0 : Option (Grid 12) := box21109_12_gram25_run0Rows.map Grid.ofRows
private theorem box21109_12_gram25_run0_eq : (box21109_12_gram23_right.bind (run row21109Orientation.signs 32 0x20979287908798a5987595a485a492a490a4a2648264a054805495a3a453a04384a2a382a4628532a261826186baa6b8a18786baa6b88671a7517621a640614086baa6b86052a432a13281328671827176216521a6406140a054a2538253605265427532a43281328271543142316521732153215021712042103210)) = box21109_12_gram25_run0 := by decide +kernel

private def box21109_12_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram25_run0.bind (run row21109Orientation.signs 30 0x20979287908798a5987595a485a492a490a4a2648264a054805495a3a453a04384a2a382a4628532a261826186baa6b8a18786baa6b88671a7517621))).map Grid.toRows)
private def box21109_12_gram25_run32 : Option (Grid 12) := box21109_12_gram25_run32Rows.map Grid.ofRows
private theorem box21109_12_gram25_run32_eq : (box21109_12_gram25_run0.bind (run row21109Orientation.signs 30 0x20979287908798a5987595a485a492a490a4a2648264a054805495a3a453a04384a2a382a4628532a261826186baa6b8a18786baa6b88671a7517621)) = box21109_12_gram25_run32 := by decide +kernel

private theorem box21109_12_gram25_run : box21109_12_gram23_right.bind (run row21109Orientation.signs 62 0x20979287908798a5987595a485a492a490a4a2648264a054805495a3a453a04384a2a382a4628532a261826186baa6b8a18786baa6b88671a7517621a640614086baa6b86052a432a13281328671827176216521a6406140a054a2538253605265427532a43281328271543142316521732153215021712042103210) = box21109_12_gram25_run32 :=
  run_from_eq row21109Orientation.signs 32 30 0x20979287908798a5987595a485a492a490a4a2648264a054805495a3a453a04384a2a382a4628532a261826186baa6b8a18786baa6b88671a7517621a640614086baa6b86052a432a13281328671827176216521a6406140a054a2538253605265427532a43281328271543142316521732153215021712042103210 box21109_12_gram25_run0_eq (box21109_12_gram25_run32_eq)

def box21109_12_gram25 : Tree 12 := .close 62 0x20979287908798a5987595a485a492a490a4a2648264a054805495a3a453a04384a2a382a4628532a261826186baa6b8a18786baa6b88671a7517621a640614086baa6b86052a432a13281328671827176216521a6406140a054a2538253605265427532a43281328271543142316521732153215021712042103210
private theorem box21109_12_gram25_checked : box21109_12_gram25.checkToFrom row21109Orientation.signs (fun _ => false) box21109_12_gram23_right = true :=
  Tree.checkToFrom_close_eq box21109_12_gram25_run (by decide +kernel)

def box21109_12_gram23 : Tree 12 := .split 31 0x6340614060526521614065436052652163406140654360526521634061406543605265216340614060526521614065438132827163406052652161407120 1 2 (80769722226788) box21109_12_gram24 box21109_12_gram25
private theorem box21109_12_gram23_checked : box21109_12_gram23.checkToFrom row21109Orientation.signs (fun _ => false) box21109_12_gram22_left = true :=
  Tree.checkToFrom_split_eq box21109_12_gram23_run box21109_12_gram23_left_eq box21109_12_gram23_right_eq box21109_12_gram24_checked box21109_12_gram25_checked

private def box21109_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram22_right.bind (run row21109Orientation.signs 31 0x8132827161406052813282716521614065436052813282716340654360528132827165216340614060528132654382716521634061406052652161407120))).map Grid.toRows)
private def box21109_12_gram26_run0 : Option (Grid 12) := box21109_12_gram26_run0Rows.map Grid.ofRows
private theorem box21109_12_gram26_run0_eq : (box21109_12_gram22_right.bind (run row21109Orientation.signs 31 0x8132827161406052813282716521614065436052813282716340654360528132827165216340614060528132654382716521634061406052652161407120)) = box21109_12_gram26_run0 := by decide +kernel

private theorem box21109_12_gram26_run : box21109_12_gram22_right.bind (run row21109Orientation.signs 31 0x8132827161406052813282716521614065436052813282716340654360528132827165216340614060528132654382716521634061406052652161407120) = box21109_12_gram26_run0 :=
  box21109_12_gram26_run0_eq

private def box21109_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram26_run0 0 0 1 2 (80769722226788) false).map Grid.toRows)
private def box21109_12_gram26_left : Option (Grid 12) := box21109_12_gram26_leftRows.map Grid.ofRows
private theorem box21109_12_gram26_left_eq : splitChild? row21109Orientation.signs box21109_12_gram26_run0 0 0 1 2 (80769722226788) false = box21109_12_gram26_left := by decide +kernel

private def box21109_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram26_run0 0 0 1 2 (80769722226788) true).map Grid.toRows)
private def box21109_12_gram26_right : Option (Grid 12) := box21109_12_gram26_rightRows.map Grid.ofRows
private theorem box21109_12_gram26_right_eq : splitChild? row21109Orientation.signs box21109_12_gram26_run0 0 0 1 2 (80769722226788) true = box21109_12_gram26_right := by decide +kernel

private def box21109_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram26_left.bind (run row21109Orientation.signs 19 0xa8b686717621a6406140a6b8a054a45360526542813286718271543142317621652153215021))).map Grid.toRows)
private def box21109_12_gram27_run0 : Option (Grid 12) := box21109_12_gram27_run0Rows.map Grid.ofRows
private theorem box21109_12_gram27_run0_eq : (box21109_12_gram26_left.bind (run row21109Orientation.signs 19 0xa8b686717621a6406140a6b8a054a45360526542813286718271543142317621652153215021)) = box21109_12_gram27_run0 := by decide +kernel

private theorem box21109_12_gram27_run : box21109_12_gram26_left.bind (run row21109Orientation.signs 19 0xa8b686717621a6406140a6b8a054a45360526542813286718271543142317621652153215021) = box21109_12_gram27_run0 :=
  box21109_12_gram27_run0_eq

def box21109_12_gram27 : Tree 12 := .close 19 0xa8b686717621a6406140a6b8a054a45360526542813286718271543142317621652153215021
private theorem box21109_12_gram27_checked : box21109_12_gram27.checkToFrom row21109Orientation.signs (fun _ => false) box21109_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box21109_12_gram27_run (by decide +kernel)

private def box21109_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram26_right.bind (run row21109Orientation.signs 32 0x8162813282718261614086baa6b8605281328671827176216521a640614086baa6b8a0546052a43281328671827176216521a460a6406140a6b8a054a25360526542a432813286718271543142317621652153215021712042103210))).map Grid.toRows)
private def box21109_12_gram28_run0 : Option (Grid 12) := box21109_12_gram28_run0Rows.map Grid.ofRows
private theorem box21109_12_gram28_run0_eq : (box21109_12_gram26_right.bind (run row21109Orientation.signs 32 0x8162813282718261614086baa6b8605281328671827176216521a640614086baa6b8a0546052a43281328671827176216521a460a6406140a6b8a054a25360526542a432813286718271543142317621652153215021712042103210)) = box21109_12_gram28_run0 := by decide +kernel

private def box21109_12_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram28_run0.bind (run row21109Orientation.signs 14 0x8162813282718261614086baa6b8605281328671827176216521a640))).map Grid.toRows)
private def box21109_12_gram28_run32 : Option (Grid 12) := box21109_12_gram28_run32Rows.map Grid.ofRows
private theorem box21109_12_gram28_run32_eq : (box21109_12_gram28_run0.bind (run row21109Orientation.signs 14 0x8162813282718261614086baa6b8605281328671827176216521a640)) = box21109_12_gram28_run32 := by decide +kernel

private theorem box21109_12_gram28_run : box21109_12_gram26_right.bind (run row21109Orientation.signs 46 0x8162813282718261614086baa6b8605281328671827176216521a640614086baa6b8a0546052a43281328671827176216521a460a6406140a6b8a054a25360526542a432813286718271543142317621652153215021712042103210) = box21109_12_gram28_run32 :=
  run_from_eq row21109Orientation.signs 32 14 0x8162813282718261614086baa6b8605281328671827176216521a640614086baa6b8a0546052a43281328671827176216521a460a6406140a6b8a054a25360526542a432813286718271543142317621652153215021712042103210 box21109_12_gram28_run0_eq (box21109_12_gram28_run32_eq)

def box21109_12_gram28 : Tree 12 := .close 46 0x8162813282718261614086baa6b8605281328671827176216521a640614086baa6b8a0546052a43281328671827176216521a460a6406140a6b8a054a25360526542a432813286718271543142317621652153215021712042103210
private theorem box21109_12_gram28_checked : box21109_12_gram28.checkToFrom row21109Orientation.signs (fun _ => false) box21109_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box21109_12_gram28_run (by decide +kernel)

def box21109_12_gram26 : Tree 12 := .split 31 0x8132827161406052813282716521614065436052813282716340654360528132827165216340614060528132654382716521634061406052652161407120 1 2 (80769722226788) box21109_12_gram27 box21109_12_gram28
private theorem box21109_12_gram26_checked : box21109_12_gram26.checkToFrom row21109Orientation.signs (fun _ => false) box21109_12_gram22_right = true :=
  Tree.checkToFrom_split_eq box21109_12_gram26_run box21109_12_gram26_left_eq box21109_12_gram26_right_eq box21109_12_gram27_checked box21109_12_gram28_checked

def box21109_12_gram22 : Tree 12 := .split 5 0x65436340825353213210 0 7 (184611846493180) box21109_12_gram23 box21109_12_gram26
private theorem box21109_12_gram22_checked : box21109_12_gram22.checkToFrom row21109Orientation.signs (fun _ => false) box21109_12_gram20_right = true :=
  Tree.checkToFrom_split_eq box21109_12_gram22_run box21109_12_gram22_left_eq box21109_12_gram22_right_eq box21109_12_gram23_checked box21109_12_gram26_checked

def box21109_12_gram20 : Tree 12 := .split 0 0x0 1 2 (73336734555358) box21109_12_gram21 box21109_12_gram22
private theorem box21109_12_gram20_checked : box21109_12_gram20.checkToFrom row21109Orientation.signs (fun _ => false) box21109_12_gram19_left = true :=
  Tree.checkToFrom_split_eq box21109_12_gram20_run box21109_12_gram20_left_eq box21109_12_gram20_right_eq box21109_12_gram21_checked box21109_12_gram22_checked

private theorem box21109_12_gram29_run : box21109_12_gram19_right.bind (run row21109Orientation.signs 0 0x0) = box21109_12_gram19_right :=
  run_from_zero row21109Orientation.signs 0 box21109_12_gram19_right

private def box21109_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram19_right 0 0 1 2 (73336734555358) false).map Grid.toRows)
private def box21109_12_gram29_left : Option (Grid 12) := box21109_12_gram29_leftRows.map Grid.ofRows
private theorem box21109_12_gram29_left_eq : splitChild? row21109Orientation.signs box21109_12_gram19_right 0 0 1 2 (73336734555358) false = box21109_12_gram29_left := by decide +kernel

private def box21109_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram19_right 0 0 1 2 (73336734555358) true).map Grid.toRows)
private def box21109_12_gram29_right : Option (Grid 12) := box21109_12_gram29_rightRows.map Grid.ofRows
private theorem box21109_12_gram29_right_eq : splitChild? row21109Orientation.signs box21109_12_gram19_right 0 0 1 2 (73336734555358) true = box21109_12_gram29_right := by decide +kernel

private def box21109_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram29_left.bind (run row21109Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21109_12_gram30_run0 : Option (Grid 12) := box21109_12_gram30_run0Rows.map Grid.ofRows
private theorem box21109_12_gram30_run0_eq : (box21109_12_gram29_left.bind (run row21109Orientation.signs 2 0x10323251)) = box21109_12_gram30_run0 := by decide +kernel

private theorem box21109_12_gram30_run : box21109_12_gram29_left.bind (run row21109Orientation.signs 2 0x10323251) = box21109_12_gram30_run0 :=
  box21109_12_gram30_run0_eq

def box21109_12_gram30 : Tree 12 := .close 2 0x10323251
private theorem box21109_12_gram30_checked : box21109_12_gram30.checkToFrom row21109Orientation.signs (fun _ => false) box21109_12_gram29_left = true :=
  Tree.checkToFrom_close_eq box21109_12_gram30_run (by decide +kernel)

private def box21109_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram29_right.bind (run row21109Orientation.signs 32 0x86baa6b8654360528671762165216340614086baa6b865436052813286718271762165216340614086baa6b8654360528671762165216340614060528132827165438132827165216340614060528132827165216543a13263406140a2535321502171203210))).map Grid.toRows)
private def box21109_12_gram31_run0 : Option (Grid 12) := box21109_12_gram31_run0Rows.map Grid.ofRows
private theorem box21109_12_gram31_run0_eq : (box21109_12_gram29_right.bind (run row21109Orientation.signs 32 0x86baa6b8654360528671762165216340614086baa6b865436052813286718271762165216340614086baa6b8654360528671762165216340614060528132827165438132827165216340614060528132827165216543a13263406140a2535321502171203210)) = box21109_12_gram31_run0 := by decide +kernel

private def box21109_12_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram31_run0.bind (run row21109Orientation.signs 19 0x86baa6b8654360528671762165216340614086baa6b865436052813286718271762165216340))).map Grid.toRows)
private def box21109_12_gram31_run32 : Option (Grid 12) := box21109_12_gram31_run32Rows.map Grid.ofRows
private theorem box21109_12_gram31_run32_eq : (box21109_12_gram31_run0.bind (run row21109Orientation.signs 19 0x86baa6b8654360528671762165216340614086baa6b865436052813286718271762165216340)) = box21109_12_gram31_run32 := by decide +kernel

private theorem box21109_12_gram31_run : box21109_12_gram29_right.bind (run row21109Orientation.signs 51 0x86baa6b8654360528671762165216340614086baa6b865436052813286718271762165216340614086baa6b8654360528671762165216340614060528132827165438132827165216340614060528132827165216543a13263406140a2535321502171203210) = box21109_12_gram31_run32 :=
  run_from_eq row21109Orientation.signs 32 19 0x86baa6b8654360528671762165216340614086baa6b865436052813286718271762165216340614086baa6b8654360528671762165216340614060528132827165438132827165216340614060528132827165216543a13263406140a2535321502171203210 box21109_12_gram31_run0_eq (box21109_12_gram31_run32_eq)

private def box21109_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram31_run32 0 0 0 7 (201336520597352) false).map Grid.toRows)
private def box21109_12_gram31_left : Option (Grid 12) := box21109_12_gram31_leftRows.map Grid.ofRows
private theorem box21109_12_gram31_left_eq : splitChild? row21109Orientation.signs box21109_12_gram31_run32 0 0 0 7 (201336520597352) false = box21109_12_gram31_left := by decide +kernel

private def box21109_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram31_run32 0 0 0 7 (201336520597352) true).map Grid.toRows)
private def box21109_12_gram31_right : Option (Grid 12) := box21109_12_gram31_rightRows.map Grid.ofRows
private theorem box21109_12_gram31_right_eq : splitChild? row21109Orientation.signs box21109_12_gram31_run32 0 0 0 7 (201336520597352) true = box21109_12_gram31_right := by decide +kernel

private def box21109_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram31_left.bind (run row21109Orientation.signs 25 0x614086baa6b8605281328671827176216521614086baa6b886baa6b8a18765436052813286718271a7517621634061407120))).map Grid.toRows)
private def box21109_12_gram32_run0 : Option (Grid 12) := box21109_12_gram32_run0Rows.map Grid.ofRows
private theorem box21109_12_gram32_run0_eq : (box21109_12_gram31_left.bind (run row21109Orientation.signs 25 0x614086baa6b8605281328671827176216521614086baa6b886baa6b8a18765436052813286718271a7517621634061407120)) = box21109_12_gram32_run0 := by decide +kernel

private theorem box21109_12_gram32_run : box21109_12_gram31_left.bind (run row21109Orientation.signs 25 0x614086baa6b8605281328671827176216521614086baa6b886baa6b8a18765436052813286718271a7517621634061407120) = box21109_12_gram32_run0 :=
  box21109_12_gram32_run0_eq

private def box21109_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram32_run0 0 0 1 2 (80769722226788) false).map Grid.toRows)
private def box21109_12_gram32_left : Option (Grid 12) := box21109_12_gram32_leftRows.map Grid.ofRows
private theorem box21109_12_gram32_left_eq : splitChild? row21109Orientation.signs box21109_12_gram32_run0 0 0 1 2 (80769722226788) false = box21109_12_gram32_left := by decide +kernel

private def box21109_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram32_run0 0 0 1 2 (80769722226788) true).map Grid.toRows)
private def box21109_12_gram32_right : Option (Grid 12) := box21109_12_gram32_rightRows.map Grid.ofRows
private theorem box21109_12_gram32_right_eq : splitChild? row21109Orientation.signs box21109_12_gram32_run0 0 0 1 2 (80769722226788) true = box21109_12_gram32_right := by decide +kernel

private def box21109_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram32_left.bind (run row21109Orientation.signs 32 0xa0b6b0a6b086b076b0848053a04380436072a4628462768186718271a2617621a640614086baa6b8b7a8a187b0a6b486a054a793a453a25360526542813286718271a75154314231a62176217521652173215321502171203210))).map Grid.toRows)
private def box21109_12_gram33_run0 : Option (Grid 12) := box21109_12_gram33_run0Rows.map Grid.ofRows
private theorem box21109_12_gram33_run0_eq : (box21109_12_gram32_left.bind (run row21109Orientation.signs 32 0xa0b6b0a6b086b076b0848053a04380436072a4628462768186718271a2617621a640614086baa6b8b7a8a187b0a6b486a054a793a453a25360526542813286718271a75154314231a62176217521652173215321502171203210)) = box21109_12_gram33_run0 := by decide +kernel

private def box21109_12_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram33_run0.bind (run row21109Orientation.signs 13 0xa0b6b0a6b086b076b0848053a04380436072a462846276818671))).map Grid.toRows)
private def box21109_12_gram33_run32 : Option (Grid 12) := box21109_12_gram33_run32Rows.map Grid.ofRows
private theorem box21109_12_gram33_run32_eq : (box21109_12_gram33_run0.bind (run row21109Orientation.signs 13 0xa0b6b0a6b086b076b0848053a04380436072a462846276818671)) = box21109_12_gram33_run32 := by decide +kernel

private theorem box21109_12_gram33_run : box21109_12_gram32_left.bind (run row21109Orientation.signs 45 0xa0b6b0a6b086b076b0848053a04380436072a4628462768186718271a2617621a640614086baa6b8b7a8a187b0a6b486a054a793a453a25360526542813286718271a75154314231a62176217521652173215321502171203210) = box21109_12_gram33_run32 :=
  run_from_eq row21109Orientation.signs 32 13 0xa0b6b0a6b086b076b0848053a04380436072a4628462768186718271a2617621a640614086baa6b8b7a8a187b0a6b486a054a793a453a25360526542813286718271a75154314231a62176217521652173215321502171203210 box21109_12_gram33_run0_eq (box21109_12_gram33_run32_eq)

def box21109_12_gram33 : Tree 12 := .close 45 0xa0b6b0a6b086b076b0848053a04380436072a4628462768186718271a2617621a640614086baa6b8b7a8a187b0a6b486a054a793a453a25360526542813286718271a75154314231a62176217521652173215321502171203210
private theorem box21109_12_gram33_checked : box21109_12_gram33.checkToFrom row21109Orientation.signs (fun _ => false) box21109_12_gram32_left = true :=
  Tree.checkToFrom_close_eq box21109_12_gram33_run (by decide +kernel)

private def box21109_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram32_right.bind (run row21109Orientation.signs 28 0xa8b686717621a640614086baa6b8a432a64086baa6b8a054a25360526542a432813286718271543142317621652153215021712042103210))).map Grid.toRows)
private def box21109_12_gram34_run0 : Option (Grid 12) := box21109_12_gram34_run0Rows.map Grid.ofRows
private theorem box21109_12_gram34_run0_eq : (box21109_12_gram32_right.bind (run row21109Orientation.signs 28 0xa8b686717621a640614086baa6b8a432a64086baa6b8a054a25360526542a432813286718271543142317621652153215021712042103210)) = box21109_12_gram34_run0 := by decide +kernel

private theorem box21109_12_gram34_run : box21109_12_gram32_right.bind (run row21109Orientation.signs 28 0xa8b686717621a640614086baa6b8a432a64086baa6b8a054a25360526542a432813286718271543142317621652153215021712042103210) = box21109_12_gram34_run0 :=
  box21109_12_gram34_run0_eq

def box21109_12_gram34 : Tree 12 := .close 28 0xa8b686717621a640614086baa6b8a432a64086baa6b8a054a25360526542a432813286718271543142317621652153215021712042103210
private theorem box21109_12_gram34_checked : box21109_12_gram34.checkToFrom row21109Orientation.signs (fun _ => false) box21109_12_gram32_right = true :=
  Tree.checkToFrom_close_eq box21109_12_gram34_run (by decide +kernel)

def box21109_12_gram32 : Tree 12 := .split 25 0x614086baa6b8605281328671827176216521614086baa6b886baa6b8a18765436052813286718271a7517621634061407120 1 2 (80769722226788) box21109_12_gram33 box21109_12_gram34
private theorem box21109_12_gram32_checked : box21109_12_gram32.checkToFrom row21109Orientation.signs (fun _ => false) box21109_12_gram31_left = true :=
  Tree.checkToFrom_split_eq box21109_12_gram32_run box21109_12_gram32_left_eq box21109_12_gram32_right_eq box21109_12_gram33_checked box21109_12_gram34_checked

private def box21109_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram31_right.bind (run row21109Orientation.signs 32 0xa6b8a13286b1a261a6b8b1a5a162a13286b18671b571a261a6b8b7a8b176b1a5a162a132813286b176b1b5718271a261a751a6b8b7a8b176b1a5a162a13286b1b571a261a751a6b8b7a8b176b1a5a16286b18671b571a261a75176216140a6b8b7a8b176b1a5a1626052813286b18671b5718271a261a751762165216140a6b8b7a8b176b1a56543a162605281328671b5718271a261a75176216340614086baa6b8b7a8b176b1a56543a162605281328671b5718271a261a751762165216340614086baa6b8b176b1a56543a1626052813286718271762165216340614086baa6b8b5766543b5626052813286718271762165216340614086baa6b8b7a8b2a865436052813286718271a751762165216340614086baa6b8a187a793654360528132867182717621652173216340614075207120))).map Grid.toRows)
private def box21109_12_gram35_run0 : Option (Grid 12) := box21109_12_gram35_run0Rows.map Grid.ofRows
private theorem box21109_12_gram35_run0_eq : (box21109_12_gram31_right.bind (run row21109Orientation.signs 32 0xa6b8a13286b1a261a6b8b1a5a162a13286b18671b571a261a6b8b7a8b176b1a5a162a132813286b176b1b5718271a261a751a6b8b7a8b176b1a5a162a13286b1b571a261a751a6b8b7a8b176b1a5a16286b18671b571a261a75176216140a6b8b7a8b176b1a5a1626052813286b18671b5718271a261a751762165216140a6b8b7a8b176b1a56543a162605281328671b5718271a261a75176216340614086baa6b8b7a8b176b1a56543a162605281328671b5718271a261a751762165216340614086baa6b8b176b1a56543a1626052813286718271762165216340614086baa6b8b5766543b5626052813286718271762165216340614086baa6b8b7a8b2a865436052813286718271a751762165216340614086baa6b8a187a793654360528132867182717621652173216340614075207120)) = box21109_12_gram35_run0 := by decide +kernel

private def box21109_12_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram35_run0.bind (run row21109Orientation.signs 32 0xa6b8a13286b1a261a6b8b1a5a162a13286b18671b571a261a6b8b7a8b176b1a5a162a132813286b176b1b5718271a261a751a6b8b7a8b176b1a5a162a13286b1b571a261a751a6b8b7a8b176b1a5a16286b18671b571a261a75176216140a6b8b7a8b176b1a5a1626052813286b18671b5718271a261a751762165216140a6b8b7a8b176b1a56543a162605281328671b5718271a261a75176216340614086baa6b8b7a8b176b1a56543a162605281328671b5718271a261a751762165216340614086baa6b8b176b1a56543a1626052813286718271762165216340614086baa6b8b5766543b562605281328671827176216521))).map Grid.toRows)
private def box21109_12_gram35_run32 : Option (Grid 12) := box21109_12_gram35_run32Rows.map Grid.ofRows
private theorem box21109_12_gram35_run32_eq : (box21109_12_gram35_run0.bind (run row21109Orientation.signs 32 0xa6b8a13286b1a261a6b8b1a5a162a13286b18671b571a261a6b8b7a8b176b1a5a162a132813286b176b1b5718271a261a751a6b8b7a8b176b1a5a162a13286b1b571a261a751a6b8b7a8b176b1a5a16286b18671b571a261a75176216140a6b8b7a8b176b1a5a1626052813286b18671b5718271a261a751762165216140a6b8b7a8b176b1a56543a162605281328671b5718271a261a75176216340614086baa6b8b7a8b176b1a56543a162605281328671b5718271a261a751762165216340614086baa6b8b176b1a56543a1626052813286718271762165216340614086baa6b8b5766543b562605281328671827176216521)) = box21109_12_gram35_run32 := by decide +kernel

private def box21109_12_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram35_run32.bind (run row21109Orientation.signs 32 0xa6b8a13286b1a261a6b8b1a5a162a13286b18671b571a261a6b8b7a8b176b1a5a162a132813286b176b1b5718271a261a751a6b8b7a8b176b1a5a162a13286b1b571a261a751a6b8b7a8b176b1a5a16286b18671b571a261a75176216140a6b8b7a8b176b1a5a1626052813286b18671b5718271a261a751762165216140a6b8b7a8b176b1a56543a162605281328671b5718271a261a75176216340614086baa6b8b7a8b176b1a56543a162605281328671b571))).map Grid.toRows)
private def box21109_12_gram35_run64 : Option (Grid 12) := box21109_12_gram35_run64Rows.map Grid.ofRows
private theorem box21109_12_gram35_run64_eq : (box21109_12_gram35_run32.bind (run row21109Orientation.signs 32 0xa6b8a13286b1a261a6b8b1a5a162a13286b18671b571a261a6b8b7a8b176b1a5a162a132813286b176b1b5718271a261a751a6b8b7a8b176b1a5a162a13286b1b571a261a751a6b8b7a8b176b1a5a16286b18671b571a261a75176216140a6b8b7a8b176b1a5a1626052813286b18671b5718271a261a751762165216140a6b8b7a8b176b1a56543a162605281328671b5718271a261a75176216340614086baa6b8b7a8b176b1a56543a162605281328671b571)) = box21109_12_gram35_run64 := by decide +kernel

private def box21109_12_gram35_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram35_run64.bind (run row21109Orientation.signs 32 0xa6b8a13286b1a261a6b8b1a5a162a13286b18671b571a261a6b8b7a8b176b1a5a162a132813286b176b1b5718271a261a751a6b8b7a8b176b1a5a162a13286b1b571a261a751a6b8b7a8b176b1a5a16286b18671b571a261a75176216140a6b8b7a8b176b1a5a1626052813286b18671b5718271))).map Grid.toRows)
private def box21109_12_gram35_run96 : Option (Grid 12) := box21109_12_gram35_run96Rows.map Grid.ofRows
private theorem box21109_12_gram35_run96_eq : (box21109_12_gram35_run64.bind (run row21109Orientation.signs 32 0xa6b8a13286b1a261a6b8b1a5a162a13286b18671b571a261a6b8b7a8b176b1a5a162a132813286b176b1b5718271a261a751a6b8b7a8b176b1a5a162a13286b1b571a261a751a6b8b7a8b176b1a5a16286b18671b571a261a75176216140a6b8b7a8b176b1a5a1626052813286b18671b5718271)) = box21109_12_gram35_run96 := by decide +kernel

private def box21109_12_gram35_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram35_run96.bind (run row21109Orientation.signs 26 0xa6b8a13286b1a261a6b8b1a5a162a13286b18671b571a261a6b8b7a8b176b1a5a162a132813286b176b1b5718271a261a751a6b8))).map Grid.toRows)
private def box21109_12_gram35_run128 : Option (Grid 12) := box21109_12_gram35_run128Rows.map Grid.ofRows
private theorem box21109_12_gram35_run128_eq : (box21109_12_gram35_run96.bind (run row21109Orientation.signs 26 0xa6b8a13286b1a261a6b8b1a5a162a13286b18671b571a261a6b8b7a8b176b1a5a162a132813286b176b1b5718271a261a751a6b8)) = box21109_12_gram35_run128 := by decide +kernel

private theorem box21109_12_gram35_run : box21109_12_gram31_right.bind (run row21109Orientation.signs 154 0xa6b8a13286b1a261a6b8b1a5a162a13286b18671b571a261a6b8b7a8b176b1a5a162a132813286b176b1b5718271a261a751a6b8b7a8b176b1a5a162a13286b1b571a261a751a6b8b7a8b176b1a5a16286b18671b571a261a75176216140a6b8b7a8b176b1a5a1626052813286b18671b5718271a261a751762165216140a6b8b7a8b176b1a56543a162605281328671b5718271a261a75176216340614086baa6b8b7a8b176b1a56543a162605281328671b5718271a261a751762165216340614086baa6b8b176b1a56543a1626052813286718271762165216340614086baa6b8b5766543b5626052813286718271762165216340614086baa6b8b7a8b2a865436052813286718271a751762165216340614086baa6b8a187a793654360528132867182717621652173216340614075207120) = box21109_12_gram35_run128 :=
  run_from_eq row21109Orientation.signs 32 122 0xa6b8a13286b1a261a6b8b1a5a162a13286b18671b571a261a6b8b7a8b176b1a5a162a132813286b176b1b5718271a261a751a6b8b7a8b176b1a5a162a13286b1b571a261a751a6b8b7a8b176b1a5a16286b18671b571a261a75176216140a6b8b7a8b176b1a5a1626052813286b18671b5718271a261a751762165216140a6b8b7a8b176b1a56543a162605281328671b5718271a261a75176216340614086baa6b8b7a8b176b1a56543a162605281328671b5718271a261a751762165216340614086baa6b8b176b1a56543a1626052813286718271762165216340614086baa6b8b5766543b5626052813286718271762165216340614086baa6b8b7a8b2a865436052813286718271a751762165216340614086baa6b8a187a793654360528132867182717621652173216340614075207120 box21109_12_gram35_run0_eq (run_from_eq row21109Orientation.signs 32 90 0xa6b8a13286b1a261a6b8b1a5a162a13286b18671b571a261a6b8b7a8b176b1a5a162a132813286b176b1b5718271a261a751a6b8b7a8b176b1a5a162a13286b1b571a261a751a6b8b7a8b176b1a5a16286b18671b571a261a75176216140a6b8b7a8b176b1a5a1626052813286b18671b5718271a261a751762165216140a6b8b7a8b176b1a56543a162605281328671b5718271a261a75176216340614086baa6b8b7a8b176b1a56543a162605281328671b5718271a261a751762165216340614086baa6b8b176b1a56543a1626052813286718271762165216340614086baa6b8b5766543b562605281328671827176216521 box21109_12_gram35_run32_eq (run_from_eq row21109Orientation.signs 32 58 0xa6b8a13286b1a261a6b8b1a5a162a13286b18671b571a261a6b8b7a8b176b1a5a162a132813286b176b1b5718271a261a751a6b8b7a8b176b1a5a162a13286b1b571a261a751a6b8b7a8b176b1a5a16286b18671b571a261a75176216140a6b8b7a8b176b1a5a1626052813286b18671b5718271a261a751762165216140a6b8b7a8b176b1a56543a162605281328671b5718271a261a75176216340614086baa6b8b7a8b176b1a56543a162605281328671b571 box21109_12_gram35_run64_eq (run_from_eq row21109Orientation.signs 32 26 0xa6b8a13286b1a261a6b8b1a5a162a13286b18671b571a261a6b8b7a8b176b1a5a162a132813286b176b1b5718271a261a751a6b8b7a8b176b1a5a162a13286b1b571a261a751a6b8b7a8b176b1a5a16286b18671b571a261a75176216140a6b8b7a8b176b1a5a1626052813286b18671b5718271 box21109_12_gram35_run96_eq (box21109_12_gram35_run128_eq))))

private def box21109_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram35_run128 0 0 1 2 (80769722226788) false).map Grid.toRows)
private def box21109_12_gram35_left : Option (Grid 12) := box21109_12_gram35_leftRows.map Grid.ofRows
private theorem box21109_12_gram35_left_eq : splitChild? row21109Orientation.signs box21109_12_gram35_run128 0 0 1 2 (80769722226788) false = box21109_12_gram35_left := by decide +kernel

private def box21109_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram35_run128 0 0 1 2 (80769722226788) true).map Grid.toRows)
private def box21109_12_gram35_right : Option (Grid 12) := box21109_12_gram35_rightRows.map Grid.ofRows
private theorem box21109_12_gram35_right_eq : splitChild? row21109Orientation.signs box21109_12_gram35_run128 0 0 1 2 (80769722226788) true = box21109_12_gram35_right := by decide +kernel

private def box21109_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram35_left.bind (run row21109Orientation.signs 15 0xa264a453a253a382a462a642a4328271a261543142315321712042103210))).map Grid.toRows)
private def box21109_12_gram36_run0 : Option (Grid 12) := box21109_12_gram36_run0Rows.map Grid.ofRows
private theorem box21109_12_gram36_run0_eq : (box21109_12_gram35_left.bind (run row21109Orientation.signs 15 0xa264a453a253a382a462a642a4328271a261543142315321712042103210)) = box21109_12_gram36_run0 := by decide +kernel

private theorem box21109_12_gram36_run : box21109_12_gram35_left.bind (run row21109Orientation.signs 15 0xa264a453a253a382a462a642a4328271a261543142315321712042103210) = box21109_12_gram36_run0 :=
  box21109_12_gram36_run0_eq

def box21109_12_gram36 : Tree 12 := .close 15 0xa264a453a253a382a462a642a4328271a261543142315321712042103210
private theorem box21109_12_gram36_checked : box21109_12_gram36.checkToFrom row21109Orientation.signs (fun _ => false) box21109_12_gram35_left = true :=
  Tree.checkToFrom_close_eq box21109_12_gram36_run (by decide +kernel)

private def box21109_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram35_right.bind (run row21109Orientation.signs 19 0xa8b686717621a640614086baa0546052a6426542a432a2615431423165215321502171203210))).map Grid.toRows)
private def box21109_12_gram37_run0 : Option (Grid 12) := box21109_12_gram37_run0Rows.map Grid.ofRows
private theorem box21109_12_gram37_run0_eq : (box21109_12_gram35_right.bind (run row21109Orientation.signs 19 0xa8b686717621a640614086baa0546052a6426542a432a2615431423165215321502171203210)) = box21109_12_gram37_run0 := by decide +kernel

private theorem box21109_12_gram37_run : box21109_12_gram35_right.bind (run row21109Orientation.signs 19 0xa8b686717621a640614086baa0546052a6426542a432a2615431423165215321502171203210) = box21109_12_gram37_run0 :=
  box21109_12_gram37_run0_eq

def box21109_12_gram37 : Tree 12 := .close 19 0xa8b686717621a640614086baa0546052a6426542a432a2615431423165215321502171203210
private theorem box21109_12_gram37_checked : box21109_12_gram37.checkToFrom row21109Orientation.signs (fun _ => false) box21109_12_gram35_right = true :=
  Tree.checkToFrom_close_eq box21109_12_gram37_run (by decide +kernel)

def box21109_12_gram35 : Tree 12 := .split 154 0xa6b8a13286b1a261a6b8b1a5a162a13286b18671b571a261a6b8b7a8b176b1a5a162a132813286b176b1b5718271a261a751a6b8b7a8b176b1a5a162a13286b1b571a261a751a6b8b7a8b176b1a5a16286b18671b571a261a75176216140a6b8b7a8b176b1a5a1626052813286b18671b5718271a261a751762165216140a6b8b7a8b176b1a56543a162605281328671b5718271a261a75176216340614086baa6b8b7a8b176b1a56543a162605281328671b5718271a261a751762165216340614086baa6b8b176b1a56543a1626052813286718271762165216340614086baa6b8b5766543b5626052813286718271762165216340614086baa6b8b7a8b2a865436052813286718271a751762165216340614086baa6b8a187a793654360528132867182717621652173216340614075207120 1 2 (80769722226788) box21109_12_gram36 box21109_12_gram37
private theorem box21109_12_gram35_checked : box21109_12_gram35.checkToFrom row21109Orientation.signs (fun _ => false) box21109_12_gram31_right = true :=
  Tree.checkToFrom_split_eq box21109_12_gram35_run box21109_12_gram35_left_eq box21109_12_gram35_right_eq box21109_12_gram36_checked box21109_12_gram37_checked

def box21109_12_gram31 : Tree 12 := .split 51 0x86baa6b8654360528671762165216340614086baa6b865436052813286718271762165216340614086baa6b8654360528671762165216340614060528132827165438132827165216340614060528132827165216543a13263406140a2535321502171203210 0 7 (201336520597352) box21109_12_gram32 box21109_12_gram35
private theorem box21109_12_gram31_checked : box21109_12_gram31.checkToFrom row21109Orientation.signs (fun _ => false) box21109_12_gram29_right = true :=
  Tree.checkToFrom_split_eq box21109_12_gram31_run box21109_12_gram31_left_eq box21109_12_gram31_right_eq box21109_12_gram32_checked box21109_12_gram35_checked

def box21109_12_gram29 : Tree 12 := .split 0 0x0 1 2 (73336734555358) box21109_12_gram30 box21109_12_gram31
private theorem box21109_12_gram29_checked : box21109_12_gram29.checkToFrom row21109Orientation.signs (fun _ => false) box21109_12_gram19_right = true :=
  Tree.checkToFrom_split_eq box21109_12_gram29_run box21109_12_gram29_left_eq box21109_12_gram29_right_eq box21109_12_gram30_checked box21109_12_gram31_checked

def box21109_12_gram19 : Tree 12 := .split 0 0x0 0 7 (192974183545266) box21109_12_gram20 box21109_12_gram29
theorem box21109_12_gram19_checked : box21109_12_gram19.checkToFrom row21109Orientation.signs (fun _ => false) box21109_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box21109_12_gram19_run box21109_12_gram19_left_eq box21109_12_gram19_right_eq box21109_12_gram20_checked box21109_12_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
