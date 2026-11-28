module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box08.Bounds

/-! # Gram checks for row 21109 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21109_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram3_right.bind (run row21109Orientation.signs 16 0x6543864063406140605265436340605265436340605265436340605265436340))).map Grid.toRows)
private def box21109_8_gram13_run0 : Option (Grid 12) := box21109_8_gram13_run0Rows.map Grid.ofRows
private theorem box21109_8_gram13_run0_eq : (box21109_8_gram3_right.bind (run row21109Orientation.signs 16 0x6543864063406140605265436340605265436340605265436340605265436340)) = box21109_8_gram13_run0 := by decide +kernel

private theorem box21109_8_gram13_run : box21109_8_gram3_right.bind (run row21109Orientation.signs 16 0x6543864063406140605265436340605265436340605265436340605265436340) = box21109_8_gram13_run0 :=
  box21109_8_gram13_run0_eq

private def box21109_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_8_gram13_run0 0 0 0 7 (191943119806550) false).map Grid.toRows)
private def box21109_8_gram13_left : Option (Grid 12) := box21109_8_gram13_leftRows.map Grid.ofRows
private theorem box21109_8_gram13_left_eq : splitChild? row21109Orientation.signs box21109_8_gram13_run0 0 0 0 7 (191943119806550) false = box21109_8_gram13_left := by decide +kernel

private def box21109_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_8_gram13_run0 0 0 0 7 (191943119806550) true).map Grid.toRows)
private def box21109_8_gram13_right : Option (Grid 12) := box21109_8_gram13_rightRows.map Grid.ofRows
private theorem box21109_8_gram13_right_eq : splitChild? row21109Orientation.signs box21109_8_gram13_run0 0 0 0 7 (191943119806550) true = box21109_8_gram13_right := by decide +kernel

private theorem box21109_8_gram14_run : box21109_8_gram13_left.bind (run row21109Orientation.signs 0 0x0) = box21109_8_gram13_left :=
  run_from_zero row21109Orientation.signs 0 box21109_8_gram13_left

private def box21109_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_8_gram13_left 0 0 1 2 (69939485011014) false).map Grid.toRows)
private def box21109_8_gram14_left : Option (Grid 12) := box21109_8_gram14_leftRows.map Grid.ofRows
private theorem box21109_8_gram14_left_eq : splitChild? row21109Orientation.signs box21109_8_gram13_left 0 0 1 2 (69939485011014) false = box21109_8_gram14_left := by decide +kernel

private def box21109_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_8_gram13_left 0 0 1 2 (69939485011014) true).map Grid.toRows)
private def box21109_8_gram14_right : Option (Grid 12) := box21109_8_gram14_rightRows.map Grid.ofRows
private theorem box21109_8_gram14_right_eq : splitChild? row21109Orientation.signs box21109_8_gram13_left 0 0 1 2 (69939485011014) true = box21109_8_gram14_right := by decide +kernel

private def box21109_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram14_left.bind (run row21109Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21109_8_gram15_run0 : Option (Grid 12) := box21109_8_gram15_run0Rows.map Grid.ofRows
private theorem box21109_8_gram15_run0_eq : (box21109_8_gram14_left.bind (run row21109Orientation.signs 2 0x31203251)) = box21109_8_gram15_run0 := by decide +kernel

private theorem box21109_8_gram15_run : box21109_8_gram14_left.bind (run row21109Orientation.signs 2 0x31203251) = box21109_8_gram15_run0 :=
  box21109_8_gram15_run0_eq

def box21109_8_gram15 : Tree 12 := .close 2 0x31203251
private theorem box21109_8_gram15_checked : box21109_8_gram15.checkToFrom row21109Orientation.signs (fun _ => false) box21109_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box21109_8_gram15_run (by decide +kernel)

private def box21109_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram14_right.bind (run row21109Orientation.signs 32 0x86baa6b86052813286baa6b8654386718271a62176216340614086baa6b86052813286718271a62176216521614086baa6b865436052a62165216340614086baa6b865436052813286718271a621762165216340614086baa6b865436052813286718271a62176216521634061406543605281328271652163406140905465436052a13263405410a0548453a25365436052a43254314231652153215021712042103210))).map Grid.toRows)
private def box21109_8_gram16_run0 : Option (Grid 12) := box21109_8_gram16_run0Rows.map Grid.ofRows
private theorem box21109_8_gram16_run0_eq : (box21109_8_gram14_right.bind (run row21109Orientation.signs 32 0x86baa6b86052813286baa6b8654386718271a62176216340614086baa6b86052813286718271a62176216521614086baa6b865436052a62165216340614086baa6b865436052813286718271a621762165216340614086baa6b865436052813286718271a62176216521634061406543605281328271652163406140905465436052a13263405410a0548453a25365436052a43254314231652153215021712042103210)) = box21109_8_gram16_run0 := by decide +kernel

private def box21109_8_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram16_run0.bind (run row21109Orientation.signs 32 0x86baa6b86052813286baa6b8654386718271a62176216340614086baa6b86052813286718271a62176216521614086baa6b865436052a62165216340614086baa6b865436052813286718271a621762165216340614086baa6b865436052813286718271))).map Grid.toRows)
private def box21109_8_gram16_run32 : Option (Grid 12) := box21109_8_gram16_run32Rows.map Grid.ofRows
private theorem box21109_8_gram16_run32_eq : (box21109_8_gram16_run0.bind (run row21109Orientation.signs 32 0x86baa6b86052813286baa6b8654386718271a62176216340614086baa6b86052813286718271a62176216521614086baa6b865436052a62165216340614086baa6b865436052813286718271a621762165216340614086baa6b865436052813286718271)) = box21109_8_gram16_run32 := by decide +kernel

private def box21109_8_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram16_run32.bind (run row21109Orientation.signs 18 0x86baa6b86052813286baa6b8654386718271a62176216340614086baa6b8605281328671))).map Grid.toRows)
private def box21109_8_gram16_run64 : Option (Grid 12) := box21109_8_gram16_run64Rows.map Grid.ofRows
private theorem box21109_8_gram16_run64_eq : (box21109_8_gram16_run32.bind (run row21109Orientation.signs 18 0x86baa6b86052813286baa6b8654386718271a62176216340614086baa6b8605281328671)) = box21109_8_gram16_run64 := by decide +kernel

private theorem box21109_8_gram16_run : box21109_8_gram14_right.bind (run row21109Orientation.signs 82 0x86baa6b86052813286baa6b8654386718271a62176216340614086baa6b86052813286718271a62176216521614086baa6b865436052a62165216340614086baa6b865436052813286718271a621762165216340614086baa6b865436052813286718271a62176216521634061406543605281328271652163406140905465436052a13263405410a0548453a25365436052a43254314231652153215021712042103210) = box21109_8_gram16_run64 :=
  run_from_eq row21109Orientation.signs 32 50 0x86baa6b86052813286baa6b8654386718271a62176216340614086baa6b86052813286718271a62176216521614086baa6b865436052a62165216340614086baa6b865436052813286718271a621762165216340614086baa6b865436052813286718271a62176216521634061406543605281328271652163406140905465436052a13263405410a0548453a25365436052a43254314231652153215021712042103210 box21109_8_gram16_run0_eq (run_from_eq row21109Orientation.signs 32 18 0x86baa6b86052813286baa6b8654386718271a62176216340614086baa6b86052813286718271a62176216521614086baa6b865436052a62165216340614086baa6b865436052813286718271a621762165216340614086baa6b865436052813286718271 box21109_8_gram16_run32_eq (box21109_8_gram16_run64_eq))

private def box21109_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_8_gram16_run64 0 0 0 7 (183804122698971) false).map Grid.toRows)
private def box21109_8_gram16_left : Option (Grid 12) := box21109_8_gram16_leftRows.map Grid.ofRows
private theorem box21109_8_gram16_left_eq : splitChild? row21109Orientation.signs box21109_8_gram16_run64 0 0 0 7 (183804122698971) false = box21109_8_gram16_left := by decide +kernel

private def box21109_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_8_gram16_run64 0 0 0 7 (183804122698971) true).map Grid.toRows)
private def box21109_8_gram16_right : Option (Grid 12) := box21109_8_gram16_rightRows.map Grid.ofRows
private theorem box21109_8_gram16_right_eq : splitChild? row21109Orientation.signs box21109_8_gram16_run64 0 0 0 7 (183804122698971) true = box21109_8_gram16_right := by decide +kernel

private def box21109_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram16_left.bind (run row21109Orientation.signs 30 0x86baa6b890768132964086baa6b89076a054964086baa6b89076964086baa6b890768271964090768671964086baa6b8907696409076762196407120))).map Grid.toRows)
private def box21109_8_gram17_run0 : Option (Grid 12) := box21109_8_gram17_run0Rows.map Grid.ofRows
private theorem box21109_8_gram17_run0_eq : (box21109_8_gram16_left.bind (run row21109Orientation.signs 30 0x86baa6b890768132964086baa6b89076a054964086baa6b89076964086baa6b890768271964090768671964086baa6b8907696409076762196407120)) = box21109_8_gram17_run0 := by decide +kernel

private theorem box21109_8_gram17_run : box21109_8_gram16_left.bind (run row21109Orientation.signs 30 0x86baa6b890768132964086baa6b89076a054964086baa6b89076964086baa6b890768271964090768671964086baa6b8907696409076762196407120) = box21109_8_gram17_run0 :=
  box21109_8_gram17_run0_eq

private def box21109_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_8_gram17_run0 0 0 1 2 (77501236686043) false).map Grid.toRows)
private def box21109_8_gram17_left : Option (Grid 12) := box21109_8_gram17_leftRows.map Grid.ofRows
private theorem box21109_8_gram17_left_eq : splitChild? row21109Orientation.signs box21109_8_gram17_run0 0 0 1 2 (77501236686043) false = box21109_8_gram17_left := by decide +kernel

private def box21109_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_8_gram17_run0 0 0 1 2 (77501236686043) true).map Grid.toRows)
private def box21109_8_gram17_right : Option (Grid 12) := box21109_8_gram17_rightRows.map Grid.ofRows
private theorem box21109_8_gram17_right_eq : splitChild? row21109Orientation.signs box21109_8_gram17_run0 0 0 1 2 (77501236686043) true = box21109_8_gram17_right := by decide +kernel

private def box21109_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram17_left.bind (run row21109Orientation.signs 32 0xa794a784a45384537453a3827462768186718271a2618261a460541086ba85baa6b8b576a054b573a45360526542753281328671827154314231a62176216521732153215021a46071203210))).map Grid.toRows)
private def box21109_8_gram18_run0 : Option (Grid 12) := box21109_8_gram18_run0Rows.map Grid.ofRows
private theorem box21109_8_gram18_run0_eq : (box21109_8_gram17_left.bind (run row21109Orientation.signs 32 0xa794a784a45384537453a3827462768186718271a2618261a460541086ba85baa6b8b576a054b573a45360526542753281328671827154314231a62176216521732153215021a46071203210)) = box21109_8_gram18_run0 := by decide +kernel

private def box21109_8_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram18_run0.bind (run row21109Orientation.signs 6 0xa794a784a45384537453a382))).map Grid.toRows)
private def box21109_8_gram18_run32 : Option (Grid 12) := box21109_8_gram18_run32Rows.map Grid.ofRows
private theorem box21109_8_gram18_run32_eq : (box21109_8_gram18_run0.bind (run row21109Orientation.signs 6 0xa794a784a45384537453a382)) = box21109_8_gram18_run32 := by decide +kernel

private theorem box21109_8_gram18_run : box21109_8_gram17_left.bind (run row21109Orientation.signs 38 0xa794a784a45384537453a3827462768186718271a2618261a460541086ba85baa6b8b576a054b573a45360526542753281328671827154314231a62176216521732153215021a46071203210) = box21109_8_gram18_run32 :=
  run_from_eq row21109Orientation.signs 32 6 0xa794a784a45384537453a3827462768186718271a2618261a460541086ba85baa6b8b576a054b573a45360526542753281328671827154314231a62176216521732153215021a46071203210 box21109_8_gram18_run0_eq (box21109_8_gram18_run32_eq)

def box21109_8_gram18 : Tree 12 := .close 38 0xa794a784a45384537453a3827462768186718271a2618261a460541086ba85baa6b8b576a054b573a45360526542753281328671827154314231a62176216521732153215021a46071203210
private theorem box21109_8_gram18_checked : box21109_8_gram18.checkToFrom row21109Orientation.signs (fun _ => false) box21109_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box21109_8_gram18_run (by decide +kernel)

private def box21109_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram17_right.bind (run row21109Orientation.signs 28 0xa8b686717621a6909640614086baa6b89076a05460526542a43281328671827154314231a6217621652153215021a4609640712042103210))).map Grid.toRows)
private def box21109_8_gram19_run0 : Option (Grid 12) := box21109_8_gram19_run0Rows.map Grid.ofRows
private theorem box21109_8_gram19_run0_eq : (box21109_8_gram17_right.bind (run row21109Orientation.signs 28 0xa8b686717621a6909640614086baa6b89076a05460526542a43281328671827154314231a6217621652153215021a4609640712042103210)) = box21109_8_gram19_run0 := by decide +kernel

private theorem box21109_8_gram19_run : box21109_8_gram17_right.bind (run row21109Orientation.signs 28 0xa8b686717621a6909640614086baa6b89076a05460526542a43281328671827154314231a6217621652153215021a4609640712042103210) = box21109_8_gram19_run0 :=
  box21109_8_gram19_run0_eq

def box21109_8_gram19 : Tree 12 := .close 28 0xa8b686717621a6909640614086baa6b89076a05460526542a43281328671827154314231a6217621652153215021a4609640712042103210
private theorem box21109_8_gram19_checked : box21109_8_gram19.checkToFrom row21109Orientation.signs (fun _ => false) box21109_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box21109_8_gram19_run (by decide +kernel)

def box21109_8_gram17 : Tree 12 := .split 30 0x86baa6b890768132964086baa6b89076a054964086baa6b89076964086baa6b890768271964090768671964086baa6b8907696409076762196407120 1 2 (77501236686043) box21109_8_gram18 box21109_8_gram19
private theorem box21109_8_gram17_checked : box21109_8_gram17.checkToFrom row21109Orientation.signs (fun _ => false) box21109_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box21109_8_gram17_run box21109_8_gram17_left_eq box21109_8_gram17_right_eq box21109_8_gram18_checked box21109_8_gram19_checked

private def box21109_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram16_right.bind (run row21109Orientation.signs 32 0xa0949074a0646072a4627462764276818671a261a690a4907460964086ba74a9a6b890b790a4b084a054a043b0a2b462a1328132803276b18671b2718271b761b261a261b0617621a760a460a640614086baa6b8b176b1a5b584b084a054a043a1626052813286718271a621a460614086baa6b8b486a05465436052813286718271a62176216521a4606340614086baa6b86052813286718271a6217621652161407120))).map Grid.toRows)
private def box21109_8_gram20_run0 : Option (Grid 12) := box21109_8_gram20_run0Rows.map Grid.ofRows
private theorem box21109_8_gram20_run0_eq : (box21109_8_gram16_right.bind (run row21109Orientation.signs 32 0xa0949074a0646072a4627462764276818671a261a690a4907460964086ba74a9a6b890b790a4b084a054a043b0a2b462a1328132803276b18671b2718271b761b261a261b0617621a760a460a640614086baa6b8b176b1a5b584b084a054a043a1626052813286718271a621a460614086baa6b8b486a05465436052813286718271a62176216521a4606340614086baa6b86052813286718271a6217621652161407120)) = box21109_8_gram20_run0 := by decide +kernel

private def box21109_8_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram20_run0.bind (run row21109Orientation.signs 32 0xa0949074a0646072a4627462764276818671a261a690a4907460964086ba74a9a6b890b790a4b084a054a043b0a2b462a1328132803276b18671b2718271b761b261a261b0617621a760a460a640614086baa6b8b176b1a5b584b084a054a043a1626052))).map Grid.toRows)
private def box21109_8_gram20_run32 : Option (Grid 12) := box21109_8_gram20_run32Rows.map Grid.ofRows
private theorem box21109_8_gram20_run32_eq : (box21109_8_gram20_run0.bind (run row21109Orientation.signs 32 0xa0949074a0646072a4627462764276818671a261a690a4907460964086ba74a9a6b890b790a4b084a054a043b0a2b462a1328132803276b18671b2718271b761b261a261b0617621a760a460a640614086baa6b8b176b1a5b584b084a054a043a1626052)) = box21109_8_gram20_run32 := by decide +kernel

private def box21109_8_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram20_run32.bind (run row21109Orientation.signs 18 0xa0949074a0646072a4627462764276818671a261a690a4907460964086ba74a9a6b890b7))).map Grid.toRows)
private def box21109_8_gram20_run64 : Option (Grid 12) := box21109_8_gram20_run64Rows.map Grid.ofRows
private theorem box21109_8_gram20_run64_eq : (box21109_8_gram20_run32.bind (run row21109Orientation.signs 18 0xa0949074a0646072a4627462764276818671a261a690a4907460964086ba74a9a6b890b7)) = box21109_8_gram20_run64 := by decide +kernel

private theorem box21109_8_gram20_run : box21109_8_gram16_right.bind (run row21109Orientation.signs 82 0xa0949074a0646072a4627462764276818671a261a690a4907460964086ba74a9a6b890b790a4b084a054a043b0a2b462a1328132803276b18671b2718271b761b261a261b0617621a760a460a640614086baa6b8b176b1a5b584b084a054a043a1626052813286718271a621a460614086baa6b8b486a05465436052813286718271a62176216521a4606340614086baa6b86052813286718271a6217621652161407120) = box21109_8_gram20_run64 :=
  run_from_eq row21109Orientation.signs 32 50 0xa0949074a0646072a4627462764276818671a261a690a4907460964086ba74a9a6b890b790a4b084a054a043b0a2b462a1328132803276b18671b2718271b761b261a261b0617621a760a460a640614086baa6b8b176b1a5b584b084a054a043a1626052813286718271a621a460614086baa6b8b486a05465436052813286718271a62176216521a4606340614086baa6b86052813286718271a6217621652161407120 box21109_8_gram20_run0_eq (run_from_eq row21109Orientation.signs 32 18 0xa0949074a0646072a4627462764276818671a261a690a4907460964086ba74a9a6b890b790a4b084a054a043b0a2b462a1328132803276b18671b2718271b761b261a261b0617621a760a460a640614086baa6b8b176b1a5b584b084a054a043a1626052 box21109_8_gram20_run32_eq (box21109_8_gram20_run64_eq))

def box21109_8_gram20 : Tree 12 := .close 82 0xa0949074a0646072a4627462764276818671a261a690a4907460964086ba74a9a6b890b790a4b084a054a043b0a2b462a1328132803276b18671b2718271b761b261a261b0617621a760a460a640614086baa6b8b176b1a5b584b084a054a043a1626052813286718271a621a460614086baa6b8b486a05465436052813286718271a62176216521a4606340614086baa6b86052813286718271a6217621652161407120
private theorem box21109_8_gram20_checked : box21109_8_gram20.checkToFrom row21109Orientation.signs (fun _ => false) box21109_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box21109_8_gram20_run (by decide +kernel)

def box21109_8_gram16 : Tree 12 := .split 82 0x86baa6b86052813286baa6b8654386718271a62176216340614086baa6b86052813286718271a62176216521614086baa6b865436052a62165216340614086baa6b865436052813286718271a621762165216340614086baa6b865436052813286718271a62176216521634061406543605281328271652163406140905465436052a13263405410a0548453a25365436052a43254314231652153215021712042103210 0 7 (183804122698971) box21109_8_gram17 box21109_8_gram20
private theorem box21109_8_gram16_checked : box21109_8_gram16.checkToFrom row21109Orientation.signs (fun _ => false) box21109_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box21109_8_gram16_run box21109_8_gram16_left_eq box21109_8_gram16_right_eq box21109_8_gram17_checked box21109_8_gram20_checked

def box21109_8_gram14 : Tree 12 := .split 0 0x0 1 2 (69939485011014) box21109_8_gram15 box21109_8_gram16
private theorem box21109_8_gram14_checked : box21109_8_gram14.checkToFrom row21109Orientation.signs (fun _ => false) box21109_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box21109_8_gram14_run box21109_8_gram14_left_eq box21109_8_gram14_right_eq box21109_8_gram15_checked box21109_8_gram16_checked

private def box21109_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram13_right.bind (run row21109Orientation.signs 32 0x86baa6b881328671827186baa6b881328671827186baa6b886baa6b881328671827186baa6b881328671827186baa6b886baa6b881328671827186baa6b881328671827186baa6b886baa6b881328671827186baa6b881328671827186baa6b881328671827176217120))).map Grid.toRows)
private def box21109_8_gram21_run0 : Option (Grid 12) := box21109_8_gram21_run0Rows.map Grid.ofRows
private theorem box21109_8_gram21_run0_eq : (box21109_8_gram13_right.bind (run row21109Orientation.signs 32 0x86baa6b881328671827186baa6b881328671827186baa6b886baa6b881328671827186baa6b881328671827186baa6b886baa6b881328671827186baa6b881328671827186baa6b886baa6b881328671827186baa6b881328671827186baa6b881328671827176217120)) = box21109_8_gram21_run0 := by decide +kernel

private def box21109_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram21_run0.bind (run row21109Orientation.signs 21 0x86baa6b881328671827186baa6b881328671827186baa6b886baa6b881328671827186baa6b881328671))).map Grid.toRows)
private def box21109_8_gram21_run32 : Option (Grid 12) := box21109_8_gram21_run32Rows.map Grid.ofRows
private theorem box21109_8_gram21_run32_eq : (box21109_8_gram21_run0.bind (run row21109Orientation.signs 21 0x86baa6b881328671827186baa6b881328671827186baa6b886baa6b881328671827186baa6b881328671)) = box21109_8_gram21_run32 := by decide +kernel

private theorem box21109_8_gram21_run : box21109_8_gram13_right.bind (run row21109Orientation.signs 53 0x86baa6b881328671827186baa6b881328671827186baa6b886baa6b881328671827186baa6b881328671827186baa6b886baa6b881328671827186baa6b881328671827186baa6b886baa6b881328671827186baa6b881328671827186baa6b881328671827176217120) = box21109_8_gram21_run32 :=
  run_from_eq row21109Orientation.signs 32 21 0x86baa6b881328671827186baa6b881328671827186baa6b886baa6b881328671827186baa6b881328671827186baa6b886baa6b881328671827186baa6b881328671827186baa6b886baa6b881328671827186baa6b881328671827186baa6b881328671827176217120 box21109_8_gram21_run0_eq (box21109_8_gram21_run32_eq)

private def box21109_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_8_gram21_run32 0 0 1 2 (69939485011014) false).map Grid.toRows)
private def box21109_8_gram21_left : Option (Grid 12) := box21109_8_gram21_leftRows.map Grid.ofRows
private theorem box21109_8_gram21_left_eq : splitChild? row21109Orientation.signs box21109_8_gram21_run32 0 0 1 2 (69939485011014) false = box21109_8_gram21_left := by decide +kernel

private def box21109_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_8_gram21_run32 0 0 1 2 (69939485011014) true).map Grid.toRows)
private def box21109_8_gram21_right : Option (Grid 12) := box21109_8_gram21_rightRows.map Grid.ofRows
private theorem box21109_8_gram21_right_eq : splitChild? row21109Orientation.signs box21109_8_gram21_run32 0 0 1 2 (69939485011014) true = box21109_8_gram21_right := by decide +kernel

private def box21109_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram21_left.bind (run row21109Orientation.signs 12 0x86baa6b8a653654363528671325154317621652153217120))).map Grid.toRows)
private def box21109_8_gram22_run0 : Option (Grid 12) := box21109_8_gram22_run0Rows.map Grid.ofRows
private theorem box21109_8_gram22_run0_eq : (box21109_8_gram21_left.bind (run row21109Orientation.signs 12 0x86baa6b8a653654363528671325154317621652153217120)) = box21109_8_gram22_run0 := by decide +kernel

private theorem box21109_8_gram22_run : box21109_8_gram21_left.bind (run row21109Orientation.signs 12 0x86baa6b8a653654363528671325154317621652153217120) = box21109_8_gram22_run0 :=
  box21109_8_gram22_run0_eq

def box21109_8_gram22 : Tree 12 := .close 12 0x86baa6b8a653654363528671325154317621652153217120
private theorem box21109_8_gram22_checked : box21109_8_gram22.checkToFrom row21109Orientation.signs (fun _ => false) box21109_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box21109_8_gram22_run (by decide +kernel)

private def box21109_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram21_right.bind (run row21109Orientation.signs 32 0x41838462816282718261614086baa6b860a2813286718271a2617621a640614086baa6b8a054a0436052813286b18671827176216521a460a6406140a6b8b1a5a0546543a1626052813286718271a62176216521a4606340614086baa6b8b576a0546543b5626052a132813286718271a62176216521a46063406140541086baa6b8b2a8a054a253654360527532a432a132813286718271543176216521732153215021712042103210))).map Grid.toRows)
private def box21109_8_gram23_run0 : Option (Grid 12) := box21109_8_gram23_run0Rows.map Grid.ofRows
private theorem box21109_8_gram23_run0_eq : (box21109_8_gram21_right.bind (run row21109Orientation.signs 32 0x41838462816282718261614086baa6b860a2813286718271a2617621a640614086baa6b8a054a0436052813286b18671827176216521a460a6406140a6b8b1a5a0546543a1626052813286718271a62176216521a4606340614086baa6b8b576a0546543b5626052a132813286718271a62176216521a46063406140541086baa6b8b2a8a054a253654360527532a432a132813286718271543176216521732153215021712042103210)) = box21109_8_gram23_run0 := by decide +kernel

private def box21109_8_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram23_run0.bind (run row21109Orientation.signs 32 0x41838462816282718261614086baa6b860a2813286718271a2617621a640614086baa6b8a054a0436052813286b18671827176216521a460a6406140a6b8b1a5a0546543a1626052813286718271a62176216521a4606340614086baa6b8b576a0546543b5626052a132))).map Grid.toRows)
private def box21109_8_gram23_run32 : Option (Grid 12) := box21109_8_gram23_run32Rows.map Grid.ofRows
private theorem box21109_8_gram23_run32_eq : (box21109_8_gram23_run0.bind (run row21109Orientation.signs 32 0x41838462816282718261614086baa6b860a2813286718271a2617621a640614086baa6b8a054a0436052813286b18671827176216521a460a6406140a6b8b1a5a0546543a1626052813286718271a62176216521a4606340614086baa6b8b576a0546543b5626052a132)) = box21109_8_gram23_run32 := by decide +kernel

private def box21109_8_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram23_run32.bind (run row21109Orientation.signs 21 0x41838462816282718261614086baa6b860a2813286718271a2617621a640614086baa6b8a054a0436052))).map Grid.toRows)
private def box21109_8_gram23_run64 : Option (Grid 12) := box21109_8_gram23_run64Rows.map Grid.ofRows
private theorem box21109_8_gram23_run64_eq : (box21109_8_gram23_run32.bind (run row21109Orientation.signs 21 0x41838462816282718261614086baa6b860a2813286718271a2617621a640614086baa6b8a054a0436052)) = box21109_8_gram23_run64 := by decide +kernel

private theorem box21109_8_gram23_run : box21109_8_gram21_right.bind (run row21109Orientation.signs 85 0x41838462816282718261614086baa6b860a2813286718271a2617621a640614086baa6b8a054a0436052813286b18671827176216521a460a6406140a6b8b1a5a0546543a1626052813286718271a62176216521a4606340614086baa6b8b576a0546543b5626052a132813286718271a62176216521a46063406140541086baa6b8b2a8a054a253654360527532a432a132813286718271543176216521732153215021712042103210) = box21109_8_gram23_run64 :=
  run_from_eq row21109Orientation.signs 32 53 0x41838462816282718261614086baa6b860a2813286718271a2617621a640614086baa6b8a054a0436052813286b18671827176216521a460a6406140a6b8b1a5a0546543a1626052813286718271a62176216521a4606340614086baa6b8b576a0546543b5626052a132813286718271a62176216521a46063406140541086baa6b8b2a8a054a253654360527532a432a132813286718271543176216521732153215021712042103210 box21109_8_gram23_run0_eq (run_from_eq row21109Orientation.signs 32 21 0x41838462816282718261614086baa6b860a2813286718271a2617621a640614086baa6b8a054a0436052813286b18671827176216521a460a6406140a6b8b1a5a0546543a1626052813286718271a62176216521a4606340614086baa6b8b576a0546543b5626052a132 box21109_8_gram23_run32_eq (box21109_8_gram23_run64_eq))

def box21109_8_gram23 : Tree 12 := .close 85 0x41838462816282718261614086baa6b860a2813286718271a2617621a640614086baa6b8a054a0436052813286b18671827176216521a460a6406140a6b8b1a5a0546543a1626052813286718271a62176216521a4606340614086baa6b8b576a0546543b5626052a132813286718271a62176216521a46063406140541086baa6b8b2a8a054a253654360527532a432a132813286718271543176216521732153215021712042103210
private theorem box21109_8_gram23_checked : box21109_8_gram23.checkToFrom row21109Orientation.signs (fun _ => false) box21109_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box21109_8_gram23_run (by decide +kernel)

def box21109_8_gram21 : Tree 12 := .split 53 0x86baa6b881328671827186baa6b881328671827186baa6b886baa6b881328671827186baa6b881328671827186baa6b886baa6b881328671827186baa6b881328671827186baa6b886baa6b881328671827186baa6b881328671827186baa6b881328671827176217120 1 2 (69939485011014) box21109_8_gram22 box21109_8_gram23
private theorem box21109_8_gram21_checked : box21109_8_gram21.checkToFrom row21109Orientation.signs (fun _ => false) box21109_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box21109_8_gram21_run box21109_8_gram21_left_eq box21109_8_gram21_right_eq box21109_8_gram22_checked box21109_8_gram23_checked

def box21109_8_gram13 : Tree 12 := .split 16 0x6543864063406140605265436340605265436340605265436340605265436340 0 7 (191943119806550) box21109_8_gram14 box21109_8_gram21
theorem box21109_8_gram13_checked : box21109_8_gram13.checkToFrom row21109Orientation.signs (fun _ => false) box21109_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box21109_8_gram13_run box21109_8_gram13_left_eq box21109_8_gram13_right_eq box21109_8_gram14_checked box21109_8_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
