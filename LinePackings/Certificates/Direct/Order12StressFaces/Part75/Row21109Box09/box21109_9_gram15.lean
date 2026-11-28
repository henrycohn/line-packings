module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box09.Bounds

/-! # Gram checks for row 21109 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21109_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram3_right.bind (run row21109Orientation.signs 4 0x6543634060526543))).map Grid.toRows)
private def box21109_9_gram15_run0 : Option (Grid 12) := box21109_9_gram15_run0Rows.map Grid.ofRows
private theorem box21109_9_gram15_run0_eq : (box21109_9_gram3_right.bind (run row21109Orientation.signs 4 0x6543634060526543)) = box21109_9_gram15_run0 := by decide +kernel

private theorem box21109_9_gram15_run : box21109_9_gram3_right.bind (run row21109Orientation.signs 4 0x6543634060526543) = box21109_9_gram15_run0 :=
  box21109_9_gram15_run0_eq

private def box21109_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_9_gram15_run0 0 0 0 7 (192203872186191) false).map Grid.toRows)
private def box21109_9_gram15_left : Option (Grid 12) := box21109_9_gram15_leftRows.map Grid.ofRows
private theorem box21109_9_gram15_left_eq : splitChild? row21109Orientation.signs box21109_9_gram15_run0 0 0 0 7 (192203872186191) false = box21109_9_gram15_left := by decide +kernel

private def box21109_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_9_gram15_run0 0 0 0 7 (192203872186191) true).map Grid.toRows)
private def box21109_9_gram15_right : Option (Grid 12) := box21109_9_gram15_rightRows.map Grid.ofRows
private theorem box21109_9_gram15_right_eq : splitChild? row21109Orientation.signs box21109_9_gram15_run0 0 0 0 7 (192203872186191) true = box21109_9_gram15_right := by decide +kernel

private theorem box21109_9_gram16_run : box21109_9_gram15_left.bind (run row21109Orientation.signs 0 0x0) = box21109_9_gram15_left :=
  run_from_zero row21109Orientation.signs 0 box21109_9_gram15_left

private def box21109_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_9_gram15_left 0 0 1 2 (70784755447350) false).map Grid.toRows)
private def box21109_9_gram16_left : Option (Grid 12) := box21109_9_gram16_leftRows.map Grid.ofRows
private theorem box21109_9_gram16_left_eq : splitChild? row21109Orientation.signs box21109_9_gram15_left 0 0 1 2 (70784755447350) false = box21109_9_gram16_left := by decide +kernel

private def box21109_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_9_gram15_left 0 0 1 2 (70784755447350) true).map Grid.toRows)
private def box21109_9_gram16_right : Option (Grid 12) := box21109_9_gram16_rightRows.map Grid.ofRows
private theorem box21109_9_gram16_right_eq : splitChild? row21109Orientation.signs box21109_9_gram15_left 0 0 1 2 (70784755447350) true = box21109_9_gram16_right := by decide +kernel

private def box21109_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram16_left.bind (run row21109Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21109_9_gram17_run0 : Option (Grid 12) := box21109_9_gram17_run0Rows.map Grid.ofRows
private theorem box21109_9_gram17_run0_eq : (box21109_9_gram16_left.bind (run row21109Orientation.signs 2 0x10323251)) = box21109_9_gram17_run0 := by decide +kernel

private theorem box21109_9_gram17_run : box21109_9_gram16_left.bind (run row21109Orientation.signs 2 0x10323251) = box21109_9_gram17_run0 :=
  box21109_9_gram17_run0_eq

def box21109_9_gram17 : Tree 12 := .close 2 0x10323251
private theorem box21109_9_gram17_checked : box21109_9_gram17.checkToFrom row21109Orientation.signs (fun _ => false) box21109_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box21109_9_gram17_run (by decide +kernel)

private def box21109_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram16_right.bind (run row21109Orientation.signs 10 0x90548453a253a432a13254315321502142103210))).map Grid.toRows)
private def box21109_9_gram18_run0 : Option (Grid 12) := box21109_9_gram18_run0Rows.map Grid.ofRows
private theorem box21109_9_gram18_run0_eq : (box21109_9_gram16_right.bind (run row21109Orientation.signs 10 0x90548453a253a432a13254315321502142103210)) = box21109_9_gram18_run0 := by decide +kernel

private theorem box21109_9_gram18_run : box21109_9_gram16_right.bind (run row21109Orientation.signs 10 0x90548453a253a432a13254315321502142103210) = box21109_9_gram18_run0 :=
  box21109_9_gram18_run0_eq

private def box21109_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_9_gram18_run0 0 0 0 7 (184010533314966) false).map Grid.toRows)
private def box21109_9_gram18_left : Option (Grid 12) := box21109_9_gram18_leftRows.map Grid.ofRows
private theorem box21109_9_gram18_left_eq : splitChild? row21109Orientation.signs box21109_9_gram18_run0 0 0 0 7 (184010533314966) false = box21109_9_gram18_left := by decide +kernel

private def box21109_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_9_gram18_run0 0 0 0 7 (184010533314966) true).map Grid.toRows)
private def box21109_9_gram18_right : Option (Grid 12) := box21109_9_gram18_rightRows.map Grid.ofRows
private theorem box21109_9_gram18_right_eq : splitChild? row21109Orientation.signs box21109_9_gram18_run0 0 0 0 7 (184010533314966) true = box21109_9_gram18_right := by decide +kernel

private def box21109_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram18_left.bind (run row21109Orientation.signs 32 0x9076964090769640907696409076964090769640907696409076605276216521964061409076b2836543605276219640634061409076654360527621652196406340614065436052652163406140654360526521827161407120))).map Grid.toRows)
private def box21109_9_gram19_run0 : Option (Grid 12) := box21109_9_gram19_run0Rows.map Grid.ofRows
private theorem box21109_9_gram19_run0_eq : (box21109_9_gram18_left.bind (run row21109Orientation.signs 32 0x9076964090769640907696409076964090769640907696409076605276216521964061409076b2836543605276219640634061409076654360527621652196406340614065436052652163406140654360526521827161407120)) = box21109_9_gram19_run0 := by decide +kernel

private def box21109_9_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram19_run0.bind (run row21109Orientation.signs 13 0x9076964090769640907696409076964090769640907696409076))).map Grid.toRows)
private def box21109_9_gram19_run32 : Option (Grid 12) := box21109_9_gram19_run32Rows.map Grid.ofRows
private theorem box21109_9_gram19_run32_eq : (box21109_9_gram19_run0.bind (run row21109Orientation.signs 13 0x9076964090769640907696409076964090769640907696409076)) = box21109_9_gram19_run32 := by decide +kernel

private theorem box21109_9_gram19_run : box21109_9_gram18_left.bind (run row21109Orientation.signs 45 0x9076964090769640907696409076964090769640907696409076605276216521964061409076b2836543605276219640634061409076654360527621652196406340614065436052652163406140654360526521827161407120) = box21109_9_gram19_run32 :=
  run_from_eq row21109Orientation.signs 32 13 0x9076964090769640907696409076964090769640907696409076605276216521964061409076b2836543605276219640634061409076654360527621652196406340614065436052652163406140654360526521827161407120 box21109_9_gram19_run0_eq (box21109_9_gram19_run32_eq)

private def box21109_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_9_gram19_run32 0 0 1 2 (78314381559855) false).map Grid.toRows)
private def box21109_9_gram19_left : Option (Grid 12) := box21109_9_gram19_leftRows.map Grid.ofRows
private theorem box21109_9_gram19_left_eq : splitChild? row21109Orientation.signs box21109_9_gram19_run32 0 0 1 2 (78314381559855) false = box21109_9_gram19_left := by decide +kernel

private def box21109_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_9_gram19_run32 0 0 1 2 (78314381559855) true).map Grid.toRows)
private def box21109_9_gram19_right : Option (Grid 12) := box21109_9_gram19_rightRows.map Grid.ofRows
private theorem box21109_9_gram19_right_eq : splitChild? row21109Orientation.signs box21109_9_gram19_run32 0 0 1 2 (78314381559855) true = box21109_9_gram19_right := by decide +kernel

private def box21109_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram19_left.bind (run row21109Orientation.signs 15 0xa8b68671a64086baa6b8a054a4538132867182715431a621762153215021))).map Grid.toRows)
private def box21109_9_gram20_run0 : Option (Grid 12) := box21109_9_gram20_run0Rows.map Grid.ofRows
private theorem box21109_9_gram20_run0_eq : (box21109_9_gram19_left.bind (run row21109Orientation.signs 15 0xa8b68671a64086baa6b8a054a4538132867182715431a621762153215021)) = box21109_9_gram20_run0 := by decide +kernel

private theorem box21109_9_gram20_run : box21109_9_gram19_left.bind (run row21109Orientation.signs 15 0xa8b68671a64086baa6b8a054a4538132867182715431a621762153215021) = box21109_9_gram20_run0 :=
  box21109_9_gram20_run0_eq

def box21109_9_gram20 : Tree 12 := .close 15 0xa8b68671a64086baa6b8a054a4538132867182715431a621762153215021
private theorem box21109_9_gram20_checked : box21109_9_gram20.checkToFrom row21109Orientation.signs (fun _ => false) box21109_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box21109_9_gram20_run (by decide +kernel)

private def box21109_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram19_right.bind (run row21109Orientation.signs 32 0x90b6b07690b4b094b064b462b05260527681b271b261762165219640614086baa6b8b7a8b497b1769076b1a5b573b1737453b3a26052a732a132813286718271a75176216521a640964061405410b7a8a1879076b1a5a054a793b283b573a253b3a260526542a7327532a4328132827154314231762165217321532150219640712042103210))).map Grid.toRows)
private def box21109_9_gram21_run0 : Option (Grid 12) := box21109_9_gram21_run0Rows.map Grid.ofRows
private theorem box21109_9_gram21_run0_eq : (box21109_9_gram19_right.bind (run row21109Orientation.signs 32 0x90b6b07690b4b094b064b462b05260527681b271b261762165219640614086baa6b8b7a8b497b1769076b1a5b573b1737453b3a26052a732a132813286718271a75176216521a640964061405410b7a8a1879076b1a5a054a793b283b573a253b3a260526542a7327532a4328132827154314231762165217321532150219640712042103210)) = box21109_9_gram21_run0 := by decide +kernel

private def box21109_9_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram21_run0.bind (run row21109Orientation.signs 32 0x90b6b07690b4b094b064b462b05260527681b271b261762165219640614086baa6b8b7a8b497b1769076b1a5b573b1737453b3a26052a732a132813286718271a75176216521))).map Grid.toRows)
private def box21109_9_gram21_run32 : Option (Grid 12) := box21109_9_gram21_run32Rows.map Grid.ofRows
private theorem box21109_9_gram21_run32_eq : (box21109_9_gram21_run0.bind (run row21109Orientation.signs 32 0x90b6b07690b4b094b064b462b05260527681b271b261762165219640614086baa6b8b7a8b497b1769076b1a5b573b1737453b3a26052a732a132813286718271a75176216521)) = box21109_9_gram21_run32 := by decide +kernel

private def box21109_9_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram21_run32.bind (run row21109Orientation.signs 3 0x90b6b07690b4))).map Grid.toRows)
private def box21109_9_gram21_run64 : Option (Grid 12) := box21109_9_gram21_run64Rows.map Grid.ofRows
private theorem box21109_9_gram21_run64_eq : (box21109_9_gram21_run32.bind (run row21109Orientation.signs 3 0x90b6b07690b4)) = box21109_9_gram21_run64 := by decide +kernel

private theorem box21109_9_gram21_run : box21109_9_gram19_right.bind (run row21109Orientation.signs 67 0x90b6b07690b4b094b064b462b05260527681b271b261762165219640614086baa6b8b7a8b497b1769076b1a5b573b1737453b3a26052a732a132813286718271a75176216521a640964061405410b7a8a1879076b1a5a054a793b283b573a253b3a260526542a7327532a4328132827154314231762165217321532150219640712042103210) = box21109_9_gram21_run64 :=
  run_from_eq row21109Orientation.signs 32 35 0x90b6b07690b4b094b064b462b05260527681b271b261762165219640614086baa6b8b7a8b497b1769076b1a5b573b1737453b3a26052a732a132813286718271a75176216521a640964061405410b7a8a1879076b1a5a054a793b283b573a253b3a260526542a7327532a4328132827154314231762165217321532150219640712042103210 box21109_9_gram21_run0_eq (run_from_eq row21109Orientation.signs 32 3 0x90b6b07690b4b094b064b462b05260527681b271b261762165219640614086baa6b8b7a8b497b1769076b1a5b573b1737453b3a26052a732a132813286718271a75176216521 box21109_9_gram21_run32_eq (box21109_9_gram21_run64_eq))

def box21109_9_gram21 : Tree 12 := .close 67 0x90b6b07690b4b094b064b462b05260527681b271b261762165219640614086baa6b8b7a8b497b1769076b1a5b573b1737453b3a26052a732a132813286718271a75176216521a640964061405410b7a8a1879076b1a5a054a793b283b573a253b3a260526542a7327532a4328132827154314231762165217321532150219640712042103210
private theorem box21109_9_gram21_checked : box21109_9_gram21.checkToFrom row21109Orientation.signs (fun _ => false) box21109_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box21109_9_gram21_run (by decide +kernel)

def box21109_9_gram19 : Tree 12 := .split 45 0x9076964090769640907696409076964090769640907696409076605276216521964061409076b2836543605276219640634061409076654360527621652196406340614065436052652163406140654360526521827161407120 1 2 (78314381559855) box21109_9_gram20 box21109_9_gram21
private theorem box21109_9_gram19_checked : box21109_9_gram19.checkToFrom row21109Orientation.signs (fun _ => false) box21109_9_gram18_left = true :=
  Tree.checkToFrom_split_eq box21109_9_gram19_run box21109_9_gram19_left_eq box21109_9_gram19_right_eq box21109_9_gram20_checked box21109_9_gram21_checked

private def box21109_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram18_right.bind (run row21109Orientation.signs 32 0x86baa6b8b486a054813286718271a460a64086baa6b8813286718271a460a64086baa6b8b3a5b1a5b584a054a460a64086baa6b8b486a054813286718271a460a64086baa6b8a054813286718271a46086baa6b881328671827186baa6b8a054605281328671827176216521a460614086baa6b8a0546543605281328671827176216521a4606340614086baa6b8a05465436052813286718271762165216340614086baa6b865436052813286718271762165216340614086baa6b86543605281328671827176216521634061406543605281328271652161407120))).map Grid.toRows)
private def box21109_9_gram22_run0 : Option (Grid 12) := box21109_9_gram22_run0Rows.map Grid.ofRows
private theorem box21109_9_gram22_run0_eq : (box21109_9_gram18_right.bind (run row21109Orientation.signs 32 0x86baa6b8b486a054813286718271a460a64086baa6b8813286718271a460a64086baa6b8b3a5b1a5b584a054a460a64086baa6b8b486a054813286718271a460a64086baa6b8a054813286718271a46086baa6b881328671827186baa6b8a054605281328671827176216521a460614086baa6b8a0546543605281328671827176216521a4606340614086baa6b8a05465436052813286718271762165216340614086baa6b865436052813286718271762165216340614086baa6b86543605281328671827176216521634061406543605281328271652161407120)) = box21109_9_gram22_run0 := by decide +kernel

private def box21109_9_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram22_run0.bind (run row21109Orientation.signs 32 0x86baa6b8b486a054813286718271a460a64086baa6b8813286718271a460a64086baa6b8b3a5b1a5b584a054a460a64086baa6b8b486a054813286718271a460a64086baa6b8a054813286718271a46086baa6b881328671827186baa6b8a054605281328671827176216521a460614086baa6b8a0546543605281328671827176216521a4606340614086baa6b8a054654360528132867182717621))).map Grid.toRows)
private def box21109_9_gram22_run32 : Option (Grid 12) := box21109_9_gram22_run32Rows.map Grid.ofRows
private theorem box21109_9_gram22_run32_eq : (box21109_9_gram22_run0.bind (run row21109Orientation.signs 32 0x86baa6b8b486a054813286718271a460a64086baa6b8813286718271a460a64086baa6b8b3a5b1a5b584a054a460a64086baa6b8b486a054813286718271a460a64086baa6b8a054813286718271a46086baa6b881328671827186baa6b8a054605281328671827176216521a460614086baa6b8a0546543605281328671827176216521a4606340614086baa6b8a054654360528132867182717621)) = box21109_9_gram22_run32 := by decide +kernel

private def box21109_9_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram22_run32.bind (run row21109Orientation.signs 32 0x86baa6b8b486a054813286718271a460a64086baa6b8813286718271a460a64086baa6b8b3a5b1a5b584a054a460a64086baa6b8b486a054813286718271a460a64086baa6b8a054813286718271a46086baa6b881328671827186ba))).map Grid.toRows)
private def box21109_9_gram22_run64 : Option (Grid 12) := box21109_9_gram22_run64Rows.map Grid.ofRows
private theorem box21109_9_gram22_run64_eq : (box21109_9_gram22_run32.bind (run row21109Orientation.signs 32 0x86baa6b8b486a054813286718271a460a64086baa6b8813286718271a460a64086baa6b8b3a5b1a5b584a054a460a64086baa6b8b486a054813286718271a460a64086baa6b8a054813286718271a46086baa6b881328671827186ba)) = box21109_9_gram22_run64 := by decide +kernel

private def box21109_9_gram22_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram22_run64.bind (run row21109Orientation.signs 14 0x86baa6b8b486a054813286718271a460a64086baa6b8813286718271))).map Grid.toRows)
private def box21109_9_gram22_run96 : Option (Grid 12) := box21109_9_gram22_run96Rows.map Grid.ofRows
private theorem box21109_9_gram22_run96_eq : (box21109_9_gram22_run64.bind (run row21109Orientation.signs 14 0x86baa6b8b486a054813286718271a460a64086baa6b8813286718271)) = box21109_9_gram22_run96 := by decide +kernel

private theorem box21109_9_gram22_run : box21109_9_gram18_right.bind (run row21109Orientation.signs 110 0x86baa6b8b486a054813286718271a460a64086baa6b8813286718271a460a64086baa6b8b3a5b1a5b584a054a460a64086baa6b8b486a054813286718271a460a64086baa6b8a054813286718271a46086baa6b881328671827186baa6b8a054605281328671827176216521a460614086baa6b8a0546543605281328671827176216521a4606340614086baa6b8a05465436052813286718271762165216340614086baa6b865436052813286718271762165216340614086baa6b86543605281328671827176216521634061406543605281328271652161407120) = box21109_9_gram22_run96 :=
  run_from_eq row21109Orientation.signs 32 78 0x86baa6b8b486a054813286718271a460a64086baa6b8813286718271a460a64086baa6b8b3a5b1a5b584a054a460a64086baa6b8b486a054813286718271a460a64086baa6b8a054813286718271a46086baa6b881328671827186baa6b8a054605281328671827176216521a460614086baa6b8a0546543605281328671827176216521a4606340614086baa6b8a05465436052813286718271762165216340614086baa6b865436052813286718271762165216340614086baa6b86543605281328671827176216521634061406543605281328271652161407120 box21109_9_gram22_run0_eq (run_from_eq row21109Orientation.signs 32 46 0x86baa6b8b486a054813286718271a460a64086baa6b8813286718271a460a64086baa6b8b3a5b1a5b584a054a460a64086baa6b8b486a054813286718271a460a64086baa6b8a054813286718271a46086baa6b881328671827186baa6b8a054605281328671827176216521a460614086baa6b8a0546543605281328671827176216521a4606340614086baa6b8a054654360528132867182717621 box21109_9_gram22_run32_eq (run_from_eq row21109Orientation.signs 32 14 0x86baa6b8b486a054813286718271a460a64086baa6b8813286718271a460a64086baa6b8b3a5b1a5b584a054a460a64086baa6b8b486a054813286718271a460a64086baa6b8a054813286718271a46086baa6b881328671827186ba box21109_9_gram22_run64_eq (box21109_9_gram22_run96_eq)))

private def box21109_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_9_gram22_run96 0 0 1 2 (78314381559855) false).map Grid.toRows)
private def box21109_9_gram22_left : Option (Grid 12) := box21109_9_gram22_leftRows.map Grid.ofRows
private theorem box21109_9_gram22_left_eq : splitChild? row21109Orientation.signs box21109_9_gram22_run96 0 0 1 2 (78314381559855) false = box21109_9_gram22_left := by decide +kernel

private def box21109_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_9_gram22_run96 0 0 1 2 (78314381559855) true).map Grid.toRows)
private def box21109_9_gram22_right : Option (Grid 12) := box21109_9_gram22_rightRows.map Grid.ofRows
private theorem box21109_9_gram22_right_eq : splitChild? row21109Orientation.signs box21109_9_gram22_run96 0 0 1 2 (78314381559855) true = box21109_9_gram22_right := by decide +kernel

private def box21109_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram22_left.bind (run row21109Orientation.signs 16 0x8162813282718261614086baa6b8605265428132867182714231a62176217120))).map Grid.toRows)
private def box21109_9_gram23_run0 : Option (Grid 12) := box21109_9_gram23_run0Rows.map Grid.ofRows
private theorem box21109_9_gram23_run0_eq : (box21109_9_gram22_left.bind (run row21109Orientation.signs 16 0x8162813282718261614086baa6b8605265428132867182714231a62176217120)) = box21109_9_gram23_run0 := by decide +kernel

private theorem box21109_9_gram23_run : box21109_9_gram22_left.bind (run row21109Orientation.signs 16 0x8162813282718261614086baa6b8605265428132867182714231a62176217120) = box21109_9_gram23_run0 :=
  box21109_9_gram23_run0_eq

def box21109_9_gram23 : Tree 12 := .close 16 0x8162813282718261614086baa6b8605265428132867182714231a62176217120
private theorem box21109_9_gram23_checked : box21109_9_gram23.checkToFrom row21109Orientation.signs (fun _ => false) box21109_9_gram22_left = true :=
  Tree.checkToFrom_close_eq box21109_9_gram23_run (by decide +kernel)

private def box21109_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram22_right.bind (run row21109Orientation.signs 32 0xa8b686b186717621a6406140a6b8b176b1a5b584a054b17360526542a4328432a1328132867182715431423176216521732153215021a460a640712042103210))).map Grid.toRows)
private def box21109_9_gram24_run0 : Option (Grid 12) := box21109_9_gram24_run0Rows.map Grid.ofRows
private theorem box21109_9_gram24_run0_eq : (box21109_9_gram22_right.bind (run row21109Orientation.signs 32 0xa8b686b186717621a6406140a6b8b176b1a5b584a054b17360526542a4328432a1328132867182715431423176216521732153215021a460a640712042103210)) = box21109_9_gram24_run0 := by decide +kernel

private theorem box21109_9_gram24_run : box21109_9_gram22_right.bind (run row21109Orientation.signs 32 0xa8b686b186717621a6406140a6b8b176b1a5b584a054b17360526542a4328432a1328132867182715431423176216521732153215021a460a640712042103210) = box21109_9_gram24_run0 :=
  box21109_9_gram24_run0_eq

def box21109_9_gram24 : Tree 12 := .close 32 0xa8b686b186717621a6406140a6b8b176b1a5b584a054b17360526542a4328432a1328132867182715431423176216521732153215021a460a640712042103210
private theorem box21109_9_gram24_checked : box21109_9_gram24.checkToFrom row21109Orientation.signs (fun _ => false) box21109_9_gram22_right = true :=
  Tree.checkToFrom_close_eq box21109_9_gram24_run (by decide +kernel)

def box21109_9_gram22 : Tree 12 := .split 110 0x86baa6b8b486a054813286718271a460a64086baa6b8813286718271a460a64086baa6b8b3a5b1a5b584a054a460a64086baa6b8b486a054813286718271a460a64086baa6b8a054813286718271a46086baa6b881328671827186baa6b8a054605281328671827176216521a460614086baa6b8a0546543605281328671827176216521a4606340614086baa6b8a05465436052813286718271762165216340614086baa6b865436052813286718271762165216340614086baa6b86543605281328671827176216521634061406543605281328271652161407120 1 2 (78314381559855) box21109_9_gram23 box21109_9_gram24
private theorem box21109_9_gram22_checked : box21109_9_gram22.checkToFrom row21109Orientation.signs (fun _ => false) box21109_9_gram18_right = true :=
  Tree.checkToFrom_split_eq box21109_9_gram22_run box21109_9_gram22_left_eq box21109_9_gram22_right_eq box21109_9_gram23_checked box21109_9_gram24_checked

def box21109_9_gram18 : Tree 12 := .split 10 0x90548453a253a432a13254315321502142103210 0 7 (184010533314966) box21109_9_gram19 box21109_9_gram22
private theorem box21109_9_gram18_checked : box21109_9_gram18.checkToFrom row21109Orientation.signs (fun _ => false) box21109_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box21109_9_gram18_run box21109_9_gram18_left_eq box21109_9_gram18_right_eq box21109_9_gram19_checked box21109_9_gram22_checked

def box21109_9_gram16 : Tree 12 := .split 0 0x0 1 2 (70784755447350) box21109_9_gram17 box21109_9_gram18
private theorem box21109_9_gram16_checked : box21109_9_gram16.checkToFrom row21109Orientation.signs (fun _ => false) box21109_9_gram15_left = true :=
  Tree.checkToFrom_split_eq box21109_9_gram16_run box21109_9_gram16_left_eq box21109_9_gram16_right_eq box21109_9_gram17_checked box21109_9_gram18_checked

private def box21109_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram15_right.bind (run row21109Orientation.signs 12 0x654381328271634061406052813265438271634060527120))).map Grid.toRows)
private def box21109_9_gram25_run0 : Option (Grid 12) := box21109_9_gram25_run0Rows.map Grid.ofRows
private theorem box21109_9_gram25_run0_eq : (box21109_9_gram15_right.bind (run row21109Orientation.signs 12 0x654381328271634061406052813265438271634060527120)) = box21109_9_gram25_run0 := by decide +kernel

private theorem box21109_9_gram25_run : box21109_9_gram15_right.bind (run row21109Orientation.signs 12 0x654381328271634061406052813265438271634060527120) = box21109_9_gram25_run0 :=
  box21109_9_gram25_run0_eq

private def box21109_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_9_gram25_run0 0 0 1 2 (70784755447350) false).map Grid.toRows)
private def box21109_9_gram25_left : Option (Grid 12) := box21109_9_gram25_leftRows.map Grid.ofRows
private theorem box21109_9_gram25_left_eq : splitChild? row21109Orientation.signs box21109_9_gram25_run0 0 0 1 2 (70784755447350) false = box21109_9_gram25_left := by decide +kernel

private def box21109_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_9_gram25_run0 0 0 1 2 (70784755447350) true).map Grid.toRows)
private def box21109_9_gram25_right : Option (Grid 12) := box21109_9_gram25_rightRows.map Grid.ofRows
private theorem box21109_9_gram25_right_eq : splitChild? row21109Orientation.signs box21109_9_gram25_run0 0 0 1 2 (70784755447350) true = box21109_9_gram25_right := by decide +kernel

private def box21109_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram25_left.bind (run row21109Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21109_9_gram26_run0 : Option (Grid 12) := box21109_9_gram26_run0Rows.map Grid.ofRows
private theorem box21109_9_gram26_run0_eq : (box21109_9_gram25_left.bind (run row21109Orientation.signs 2 0x10323251)) = box21109_9_gram26_run0 := by decide +kernel

private theorem box21109_9_gram26_run : box21109_9_gram25_left.bind (run row21109Orientation.signs 2 0x10323251) = box21109_9_gram26_run0 :=
  box21109_9_gram26_run0_eq

def box21109_9_gram26 : Tree 12 := .close 2 0x10323251
private theorem box21109_9_gram26_checked : box21109_9_gram26.checkToFrom row21109Orientation.signs (fun _ => false) box21109_9_gram25_left = true :=
  Tree.checkToFrom_close_eq box21109_9_gram26_run (by decide +kernel)

private def box21109_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram25_right.bind (run row21109Orientation.signs 32 0x609790a696a49674a04360a2a46274627681a26196a0a64086ba74a9a6b890b790a4b084a054a043b0a2a1328132803286718271b261a261b0617621a760a460a640614086baa6b8b084a054a0436052a132813286b186718271a26176216521a460a6406140a6b8b1a5a0546543a043b462a1626052813286b18671b571b2718271b26176216521a460a64063406140a6b8b176b1a5a0546543a162605281328671827176216521a4606340614086baa6b8b576a0546543b562605281328671827176216521a4606340614086baa6b8b2a8a05465436052a1328132867182717621652163406140541086baa6b8a253654360527532a432813286718271423176216521732153215021712042103210))).map Grid.toRows)
private def box21109_9_gram27_run0 : Option (Grid 12) := box21109_9_gram27_run0Rows.map Grid.ofRows
private theorem box21109_9_gram27_run0_eq : (box21109_9_gram25_right.bind (run row21109Orientation.signs 32 0x609790a696a49674a04360a2a46274627681a26196a0a64086ba74a9a6b890b790a4b084a054a043b0a2a1328132803286718271b261a261b0617621a760a460a640614086baa6b8b084a054a0436052a132813286b186718271a26176216521a460a6406140a6b8b1a5a0546543a043b462a1626052813286b18671b571b2718271b26176216521a460a64063406140a6b8b176b1a5a0546543a162605281328671827176216521a4606340614086baa6b8b576a0546543b562605281328671827176216521a4606340614086baa6b8b2a8a05465436052a1328132867182717621652163406140541086baa6b8a253654360527532a432813286718271423176216521732153215021712042103210)) = box21109_9_gram27_run0 := by decide +kernel

private def box21109_9_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram27_run0.bind (run row21109Orientation.signs 32 0x609790a696a49674a04360a2a46274627681a26196a0a64086ba74a9a6b890b790a4b084a054a043b0a2a1328132803286718271b261a261b0617621a760a460a640614086baa6b8b084a054a0436052a132813286b186718271a26176216521a460a6406140a6b8b1a5a0546543a043b462a1626052813286b18671b571b2718271b26176216521a460a64063406140a6b8b176b1a5a0546543a162605281328671827176216521a4606340614086baa6b8b576a0546543b562605281328671827176216521a4606340614086baa6b8))).map Grid.toRows)
private def box21109_9_gram27_run32 : Option (Grid 12) := box21109_9_gram27_run32Rows.map Grid.ofRows
private theorem box21109_9_gram27_run32_eq : (box21109_9_gram27_run0.bind (run row21109Orientation.signs 32 0x609790a696a49674a04360a2a46274627681a26196a0a64086ba74a9a6b890b790a4b084a054a043b0a2a1328132803286718271b261a261b0617621a760a460a640614086baa6b8b084a054a0436052a132813286b186718271a26176216521a460a6406140a6b8b1a5a0546543a043b462a1626052813286b18671b571b2718271b26176216521a460a64063406140a6b8b176b1a5a0546543a162605281328671827176216521a4606340614086baa6b8b576a0546543b562605281328671827176216521a4606340614086baa6b8)) = box21109_9_gram27_run32 := by decide +kernel

private def box21109_9_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram27_run32.bind (run row21109Orientation.signs 32 0x609790a696a49674a04360a2a46274627681a26196a0a64086ba74a9a6b890b790a4b084a054a043b0a2a1328132803286718271b261a261b0617621a760a460a640614086baa6b8b084a054a0436052a132813286b186718271a26176216521a460a6406140a6b8b1a5a0546543a043b462a1626052813286b18671b571b2718271b26176216521a460a64063406140))).map Grid.toRows)
private def box21109_9_gram27_run64 : Option (Grid 12) := box21109_9_gram27_run64Rows.map Grid.ofRows
private theorem box21109_9_gram27_run64_eq : (box21109_9_gram27_run32.bind (run row21109Orientation.signs 32 0x609790a696a49674a04360a2a46274627681a26196a0a64086ba74a9a6b890b790a4b084a054a043b0a2a1328132803286718271b261a261b0617621a760a460a640614086baa6b8b084a054a0436052a132813286b186718271a26176216521a460a6406140a6b8b1a5a0546543a043b462a1626052813286b18671b571b2718271b26176216521a460a64063406140)) = box21109_9_gram27_run64 := by decide +kernel

private def box21109_9_gram27_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram27_run64.bind (run row21109Orientation.signs 32 0x609790a696a49674a04360a2a46274627681a26196a0a64086ba74a9a6b890b790a4b084a054a043b0a2a1328132803286718271b261a261b0617621a760a460a640614086baa6b8b084a054a0436052))).map Grid.toRows)
private def box21109_9_gram27_run96 : Option (Grid 12) := box21109_9_gram27_run96Rows.map Grid.ofRows
private theorem box21109_9_gram27_run96_eq : (box21109_9_gram27_run64.bind (run row21109Orientation.signs 32 0x609790a696a49674a04360a2a46274627681a26196a0a64086ba74a9a6b890b790a4b084a054a043b0a2a1328132803286718271b261a261b0617621a760a460a640614086baa6b8b084a054a0436052)) = box21109_9_gram27_run96 := by decide +kernel

private def box21109_9_gram27_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram27_run96.bind (run row21109Orientation.signs 8 0x609790a696a49674a04360a2a4627462))).map Grid.toRows)
private def box21109_9_gram27_run128 : Option (Grid 12) := box21109_9_gram27_run128Rows.map Grid.ofRows
private theorem box21109_9_gram27_run128_eq : (box21109_9_gram27_run96.bind (run row21109Orientation.signs 8 0x609790a696a49674a04360a2a4627462)) = box21109_9_gram27_run128 := by decide +kernel

private theorem box21109_9_gram27_run : box21109_9_gram25_right.bind (run row21109Orientation.signs 136 0x609790a696a49674a04360a2a46274627681a26196a0a64086ba74a9a6b890b790a4b084a054a043b0a2a1328132803286718271b261a261b0617621a760a460a640614086baa6b8b084a054a0436052a132813286b186718271a26176216521a460a6406140a6b8b1a5a0546543a043b462a1626052813286b18671b571b2718271b26176216521a460a64063406140a6b8b176b1a5a0546543a162605281328671827176216521a4606340614086baa6b8b576a0546543b562605281328671827176216521a4606340614086baa6b8b2a8a05465436052a1328132867182717621652163406140541086baa6b8a253654360527532a432813286718271423176216521732153215021712042103210) = box21109_9_gram27_run128 :=
  run_from_eq row21109Orientation.signs 32 104 0x609790a696a49674a04360a2a46274627681a26196a0a64086ba74a9a6b890b790a4b084a054a043b0a2a1328132803286718271b261a261b0617621a760a460a640614086baa6b8b084a054a0436052a132813286b186718271a26176216521a460a6406140a6b8b1a5a0546543a043b462a1626052813286b18671b571b2718271b26176216521a460a64063406140a6b8b176b1a5a0546543a162605281328671827176216521a4606340614086baa6b8b576a0546543b562605281328671827176216521a4606340614086baa6b8b2a8a05465436052a1328132867182717621652163406140541086baa6b8a253654360527532a432813286718271423176216521732153215021712042103210 box21109_9_gram27_run0_eq (run_from_eq row21109Orientation.signs 32 72 0x609790a696a49674a04360a2a46274627681a26196a0a64086ba74a9a6b890b790a4b084a054a043b0a2a1328132803286718271b261a261b0617621a760a460a640614086baa6b8b084a054a0436052a132813286b186718271a26176216521a460a6406140a6b8b1a5a0546543a043b462a1626052813286b18671b571b2718271b26176216521a460a64063406140a6b8b176b1a5a0546543a162605281328671827176216521a4606340614086baa6b8b576a0546543b562605281328671827176216521a4606340614086baa6b8 box21109_9_gram27_run32_eq (run_from_eq row21109Orientation.signs 32 40 0x609790a696a49674a04360a2a46274627681a26196a0a64086ba74a9a6b890b790a4b084a054a043b0a2a1328132803286718271b261a261b0617621a760a460a640614086baa6b8b084a054a0436052a132813286b186718271a26176216521a460a6406140a6b8b1a5a0546543a043b462a1626052813286b18671b571b2718271b26176216521a460a64063406140 box21109_9_gram27_run64_eq (run_from_eq row21109Orientation.signs 32 8 0x609790a696a49674a04360a2a46274627681a26196a0a64086ba74a9a6b890b790a4b084a054a043b0a2a1328132803286718271b261a261b0617621a760a460a640614086baa6b8b084a054a0436052 box21109_9_gram27_run96_eq (box21109_9_gram27_run128_eq))))

def box21109_9_gram27 : Tree 12 := .close 136 0x609790a696a49674a04360a2a46274627681a26196a0a64086ba74a9a6b890b790a4b084a054a043b0a2a1328132803286718271b261a261b0617621a760a460a640614086baa6b8b084a054a0436052a132813286b186718271a26176216521a460a6406140a6b8b1a5a0546543a043b462a1626052813286b18671b571b2718271b26176216521a460a64063406140a6b8b176b1a5a0546543a162605281328671827176216521a4606340614086baa6b8b576a0546543b562605281328671827176216521a4606340614086baa6b8b2a8a05465436052a1328132867182717621652163406140541086baa6b8a253654360527532a432813286718271423176216521732153215021712042103210
private theorem box21109_9_gram27_checked : box21109_9_gram27.checkToFrom row21109Orientation.signs (fun _ => false) box21109_9_gram25_right = true :=
  Tree.checkToFrom_close_eq box21109_9_gram27_run (by decide +kernel)

def box21109_9_gram25 : Tree 12 := .split 12 0x654381328271634061406052813265438271634060527120 1 2 (70784755447350) box21109_9_gram26 box21109_9_gram27
private theorem box21109_9_gram25_checked : box21109_9_gram25.checkToFrom row21109Orientation.signs (fun _ => false) box21109_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box21109_9_gram25_run box21109_9_gram25_left_eq box21109_9_gram25_right_eq box21109_9_gram26_checked box21109_9_gram27_checked

def box21109_9_gram15 : Tree 12 := .split 4 0x6543634060526543 0 7 (192203872186191) box21109_9_gram16 box21109_9_gram25
theorem box21109_9_gram15_checked : box21109_9_gram15.checkToFrom row21109Orientation.signs (fun _ => false) box21109_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box21109_9_gram15_run box21109_9_gram15_left_eq box21109_9_gram15_right_eq box21109_9_gram16_checked box21109_9_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
