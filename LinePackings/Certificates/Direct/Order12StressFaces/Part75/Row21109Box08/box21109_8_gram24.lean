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
private def box21109_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram2_right.bind (run row21109Orientation.signs 12 0xa43250216540321021305410321021303210502121303210))).map Grid.toRows)
private def box21109_8_gram24_run0 : Option (Grid 12) := box21109_8_gram24_run0Rows.map Grid.ofRows
private theorem box21109_8_gram24_run0_eq : (box21109_8_gram2_right.bind (run row21109Orientation.signs 12 0xa43250216540321021305410321021303210502121303210)) = box21109_8_gram24_run0 := by decide +kernel

private theorem box21109_8_gram24_run : box21109_8_gram2_right.bind (run row21109Orientation.signs 12 0xa43250216540321021305410321021303210502121303210) = box21109_8_gram24_run0 :=
  box21109_8_gram24_run0_eq

private def box21109_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_8_gram24_run0 0 0 0 7 (175665125591393) false).map Grid.toRows)
private def box21109_8_gram24_left : Option (Grid 12) := box21109_8_gram24_leftRows.map Grid.ofRows
private theorem box21109_8_gram24_left_eq : splitChild? row21109Orientation.signs box21109_8_gram24_run0 0 0 0 7 (175665125591393) false = box21109_8_gram24_left := by decide +kernel

private def box21109_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_8_gram24_run0 0 0 0 7 (175665125591393) true).map Grid.toRows)
private def box21109_8_gram24_right : Option (Grid 12) := box21109_8_gram24_rightRows.map Grid.ofRows
private theorem box21109_8_gram24_right_eq : splitChild? row21109Orientation.signs box21109_8_gram24_run0 0 0 0 7 (175665125591393) true = box21109_8_gram24_right := by decide +kernel

private def box21109_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram24_left.bind (run row21109Orientation.signs 32 0xa05460526521a490614090b7a054b083654360526521a4906340614090b7b387b1a5a05465436052813271328032537182716521a49063406140b7a890b77385a054b083825365436052a73281328032537182716521a4906340614090b7b083b573a253825365436052813271328032b387738553718271a051652163406140b7a87385a732a132813271326540a793a25382536543607253718271762173217120))).map Grid.toRows)
private def box21109_8_gram25_run0 : Option (Grid 12) := box21109_8_gram25_run0Rows.map Grid.ofRows
private theorem box21109_8_gram25_run0_eq : (box21109_8_gram24_left.bind (run row21109Orientation.signs 32 0xa05460526521a490614090b7a054b083654360526521a4906340614090b7b387b1a5a05465436052813271328032537182716521a49063406140b7a890b77385a054b083825365436052a73281328032537182716521a4906340614090b7b083b573a253825365436052813271328032b387738553718271a051652163406140b7a87385a732a132813271326540a793a25382536543607253718271762173217120)) = box21109_8_gram25_run0 := by decide +kernel

private def box21109_8_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram25_run0.bind (run row21109Orientation.signs 32 0xa05460526521a490614090b7a054b083654360526521a4906340614090b7b387b1a5a05465436052813271328032537182716521a49063406140b7a890b77385a054b083825365436052a73281328032537182716521a4906340614090b7b083b573))).map Grid.toRows)
private def box21109_8_gram25_run32 : Option (Grid 12) := box21109_8_gram25_run32Rows.map Grid.ofRows
private theorem box21109_8_gram25_run32_eq : (box21109_8_gram25_run0.bind (run row21109Orientation.signs 32 0xa05460526521a490614090b7a054b083654360526521a4906340614090b7b387b1a5a05465436052813271328032537182716521a49063406140b7a890b77385a054b083825365436052a73281328032537182716521a4906340614090b7b083b573)) = box21109_8_gram25_run32 := by decide +kernel

private def box21109_8_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram25_run32.bind (run row21109Orientation.signs 17 0xa05460526521a490614090b7a054b083654360526521a4906340614090b7b387b1a5))).map Grid.toRows)
private def box21109_8_gram25_run64 : Option (Grid 12) := box21109_8_gram25_run64Rows.map Grid.ofRows
private theorem box21109_8_gram25_run64_eq : (box21109_8_gram25_run32.bind (run row21109Orientation.signs 17 0xa05460526521a490614090b7a054b083654360526521a4906340614090b7b387b1a5)) = box21109_8_gram25_run64 := by decide +kernel

private theorem box21109_8_gram25_run : box21109_8_gram24_left.bind (run row21109Orientation.signs 81 0xa05460526521a490614090b7a054b083654360526521a4906340614090b7b387b1a5a05465436052813271328032537182716521a49063406140b7a890b77385a054b083825365436052a73281328032537182716521a4906340614090b7b083b573a253825365436052813271328032b387738553718271a051652163406140b7a87385a732a132813271326540a793a25382536543607253718271762173217120) = box21109_8_gram25_run64 :=
  run_from_eq row21109Orientation.signs 32 49 0xa05460526521a490614090b7a054b083654360526521a4906340614090b7b387b1a5a05465436052813271328032537182716521a49063406140b7a890b77385a054b083825365436052a73281328032537182716521a4906340614090b7b083b573a253825365436052813271328032b387738553718271a051652163406140b7a87385a732a132813271326540a793a25382536543607253718271762173217120 box21109_8_gram25_run0_eq (run_from_eq row21109Orientation.signs 32 17 0xa05460526521a490614090b7a054b083654360526521a4906340614090b7b387b1a5a05465436052813271328032537182716521a49063406140b7a890b77385a054b083825365436052a73281328032537182716521a4906340614090b7b083b573 box21109_8_gram25_run32_eq (box21109_8_gram25_run64_eq))

private def box21109_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_8_gram25_run64 0 0 0 7 (159387131376236) false).map Grid.toRows)
private def box21109_8_gram25_left : Option (Grid 12) := box21109_8_gram25_leftRows.map Grid.ofRows
private theorem box21109_8_gram25_left_eq : splitChild? row21109Orientation.signs box21109_8_gram25_run64 0 0 0 7 (159387131376236) false = box21109_8_gram25_left := by decide +kernel

private def box21109_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_8_gram25_run64 0 0 0 7 (159387131376236) true).map Grid.toRows)
private def box21109_8_gram25_right : Option (Grid 12) := box21109_8_gram25_rightRows.map Grid.ofRows
private theorem box21109_8_gram25_right_eq : splitChild? row21109Orientation.signs box21109_8_gram25_run64 0 0 0 7 (159387131376236) true = box21109_8_gram25_right := by decide +kernel

private def box21109_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram25_left.bind (run row21109Orientation.signs 32 0xb9a0b960964060b990b7a0b6b096a054b0735073b3926072753276b153715431a690a490b96096406140b7a873a890b7b1a7a187b087b296a05492a3a793a783b2839273b173b073a073a2536072a732813280325371827176217321a49096407120))).map Grid.toRows)
private def box21109_8_gram26_run0 : Option (Grid 12) := box21109_8_gram26_run0Rows.map Grid.ofRows
private theorem box21109_8_gram26_run0_eq : (box21109_8_gram25_left.bind (run row21109Orientation.signs 32 0xb9a0b960964060b990b7a0b6b096a054b0735073b3926072753276b153715431a690a490b96096406140b7a873a890b7b1a7a187b087b296a05492a3a793a783b2839273b173b073a073a2536072a732813280325371827176217321a49096407120)) = box21109_8_gram26_run0 := by decide +kernel

private def box21109_8_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram26_run0.bind (run row21109Orientation.signs 17 0xb9a0b960964060b990b7a0b6b096a054b0735073b3926072753276b153715431a690))).map Grid.toRows)
private def box21109_8_gram26_run32 : Option (Grid 12) := box21109_8_gram26_run32Rows.map Grid.ofRows
private theorem box21109_8_gram26_run32_eq : (box21109_8_gram26_run0.bind (run row21109Orientation.signs 17 0xb9a0b960964060b990b7a0b6b096a054b0735073b3926072753276b153715431a690)) = box21109_8_gram26_run32 := by decide +kernel

private theorem box21109_8_gram26_run : box21109_8_gram25_left.bind (run row21109Orientation.signs 49 0xb9a0b960964060b990b7a0b6b096a054b0735073b3926072753276b153715431a690a490b96096406140b7a873a890b7b1a7a187b087b296a05492a3a793a783b2839273b173b073a073a2536072a732813280325371827176217321a49096407120) = box21109_8_gram26_run32 :=
  run_from_eq row21109Orientation.signs 32 17 0xb9a0b960964060b990b7a0b6b096a054b0735073b3926072753276b153715431a690a490b96096406140b7a873a890b7b1a7a187b087b296a05492a3a793a783b2839273b173b073a073a2536072a732813280325371827176217321a49096407120 box21109_8_gram26_run0_eq (box21109_8_gram26_run32_eq)

def box21109_8_gram26 : Tree 12 := .close 49 0xb9a0b960964060b990b7a0b6b096a054b0735073b3926072753276b153715431a690a490b96096406140b7a873a890b7b1a7a187b087b296a05492a3a793a783b2839273b173b073a073a2536072a732813280325371827176217321a49096407120
private theorem box21109_8_gram26_checked : box21109_8_gram26.checkToFrom row21109Orientation.signs (fun _ => false) box21109_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box21109_8_gram26_run (by decide +kernel)

private def box21109_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram25_right.bind (run row21109Orientation.signs 2 0xa054a490))).map Grid.toRows)
private def box21109_8_gram27_run0 : Option (Grid 12) := box21109_8_gram27_run0Rows.map Grid.ofRows
private theorem box21109_8_gram27_run0_eq : (box21109_8_gram25_right.bind (run row21109Orientation.signs 2 0xa054a490)) = box21109_8_gram27_run0 := by decide +kernel

private theorem box21109_8_gram27_run : box21109_8_gram25_right.bind (run row21109Orientation.signs 2 0xa054a490) = box21109_8_gram27_run0 :=
  box21109_8_gram27_run0_eq

private def box21109_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_8_gram27_run0 0 0 1 2 (95131475306680) false).map Grid.toRows)
private def box21109_8_gram27_left : Option (Grid 12) := box21109_8_gram27_leftRows.map Grid.ofRows
private theorem box21109_8_gram27_left_eq : splitChild? row21109Orientation.signs box21109_8_gram27_run0 0 0 1 2 (95131475306680) false = box21109_8_gram27_left := by decide +kernel

private def box21109_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_8_gram27_run0 0 0 1 2 (95131475306680) true).map Grid.toRows)
private def box21109_8_gram27_right : Option (Grid 12) := box21109_8_gram27_rightRows.map Grid.ofRows
private theorem box21109_8_gram27_right_eq : splitChild? row21109Orientation.signs box21109_8_gram27_run0 0 0 1 2 (95131475306680) true = box21109_8_gram27_right := by decide +kernel

private def box21109_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram27_left.bind (run row21109Orientation.signs 32 0x71b6b196b1846184762196a0b4608460b1609640614086baa6b8b7a891b790b7b096a054b0736052a7327132867176216521a690a4909640864061405410b7a890b7b3977385a054a793b0838453a25360526542a7327532813280328271543142316521732153215021a490712042103210))).map Grid.toRows)
private def box21109_8_gram28_run0 : Option (Grid 12) := box21109_8_gram28_run0Rows.map Grid.ofRows
private theorem box21109_8_gram28_run0_eq : (box21109_8_gram27_left.bind (run row21109Orientation.signs 32 0x71b6b196b1846184762196a0b4608460b1609640614086baa6b8b7a891b790b7b096a054b0736052a7327132867176216521a690a4909640864061405410b7a890b7b3977385a054a793b0838453a25360526542a7327532813280328271543142316521732153215021a490712042103210)) = box21109_8_gram28_run0 := by decide +kernel

private def box21109_8_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram28_run0.bind (run row21109Orientation.signs 25 0x71b6b196b1846184762196a0b4608460b1609640614086baa6b8b7a891b790b7b096a054b0736052a7327132867176216521))).map Grid.toRows)
private def box21109_8_gram28_run32 : Option (Grid 12) := box21109_8_gram28_run32Rows.map Grid.ofRows
private theorem box21109_8_gram28_run32_eq : (box21109_8_gram28_run0.bind (run row21109Orientation.signs 25 0x71b6b196b1846184762196a0b4608460b1609640614086baa6b8b7a891b790b7b096a054b0736052a7327132867176216521)) = box21109_8_gram28_run32 := by decide +kernel

private theorem box21109_8_gram28_run : box21109_8_gram27_left.bind (run row21109Orientation.signs 57 0x71b6b196b1846184762196a0b4608460b1609640614086baa6b8b7a891b790b7b096a054b0736052a7327132867176216521a690a4909640864061405410b7a890b7b3977385a054a793b0838453a25360526542a7327532813280328271543142316521732153215021a490712042103210) = box21109_8_gram28_run32 :=
  run_from_eq row21109Orientation.signs 32 25 0x71b6b196b1846184762196a0b4608460b1609640614086baa6b8b7a891b790b7b096a054b0736052a7327132867176216521a690a4909640864061405410b7a890b7b3977385a054a793b0838453a25360526542a7327532813280328271543142316521732153215021a490712042103210 box21109_8_gram28_run0_eq (box21109_8_gram28_run32_eq)

def box21109_8_gram28 : Tree 12 := .close 57 0x71b6b196b1846184762196a0b4608460b1609640614086baa6b8b7a891b790b7b096a054b0736052a7327132867176216521a690a4909640864061405410b7a890b7b3977385a054a793b0838453a25360526542a7327532813280328271543142316521732153215021a490712042103210
private theorem box21109_8_gram28_checked : box21109_8_gram28.checkToFrom row21109Orientation.signs (fun _ => false) box21109_8_gram27_left = true :=
  Tree.checkToFrom_close_eq box21109_8_gram28_run (by decide +kernel)

private def box21109_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram27_right.bind (run row21109Orientation.signs 27 0xb076b064b0736072764276b14210b7a873a8b1a7b497b3977495a17595a3a793a7839573b17375327321532121307420712042103210))).map Grid.toRows)
private def box21109_8_gram29_run0 : Option (Grid 12) := box21109_8_gram29_run0Rows.map Grid.ofRows
private theorem box21109_8_gram29_run0_eq : (box21109_8_gram27_right.bind (run row21109Orientation.signs 27 0xb076b064b0736072764276b14210b7a873a8b1a7b497b3977495a17595a3a793a7839573b17375327321532121307420712042103210)) = box21109_8_gram29_run0 := by decide +kernel

private theorem box21109_8_gram29_run : box21109_8_gram27_right.bind (run row21109Orientation.signs 27 0xb076b064b0736072764276b14210b7a873a8b1a7b497b3977495a17595a3a793a7839573b17375327321532121307420712042103210) = box21109_8_gram29_run0 :=
  box21109_8_gram29_run0_eq

def box21109_8_gram29 : Tree 12 := .close 27 0xb076b064b0736072764276b14210b7a873a8b1a7b497b3977495a17595a3a793a7839573b17375327321532121307420712042103210
private theorem box21109_8_gram29_checked : box21109_8_gram29.checkToFrom row21109Orientation.signs (fun _ => false) box21109_8_gram27_right = true :=
  Tree.checkToFrom_close_eq box21109_8_gram29_run (by decide +kernel)

def box21109_8_gram27 : Tree 12 := .split 2 0xa054a490 1 2 (95131475306680) box21109_8_gram28 box21109_8_gram29
private theorem box21109_8_gram27_checked : box21109_8_gram27.checkToFrom row21109Orientation.signs (fun _ => false) box21109_8_gram25_right = true :=
  Tree.checkToFrom_split_eq box21109_8_gram27_run box21109_8_gram27_left_eq box21109_8_gram27_right_eq box21109_8_gram28_checked box21109_8_gram29_checked

def box21109_8_gram25 : Tree 12 := .split 81 0xa05460526521a490614090b7a054b083654360526521a4906340614090b7b387b1a5a05465436052813271328032537182716521a49063406140b7a890b77385a054b083825365436052a73281328032537182716521a4906340614090b7b083b573a253825365436052813271328032b387738553718271a051652163406140b7a87385a732a132813271326540a793a25382536543607253718271762173217120 0 7 (159387131376236) box21109_8_gram26 box21109_8_gram27
private theorem box21109_8_gram25_checked : box21109_8_gram25.checkToFrom row21109Orientation.signs (fun _ => false) box21109_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box21109_8_gram25_run box21109_8_gram25_left_eq box21109_8_gram25_right_eq box21109_8_gram26_checked box21109_8_gram27_checked

private theorem box21109_8_gram30_run : box21109_8_gram24_right.bind (run row21109Orientation.signs 0 0x0) = box21109_8_gram24_right :=
  run_from_zero row21109Orientation.signs 0 box21109_8_gram24_right

private def box21109_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_8_gram24_right 0 0 0 7 (191943119806550) false).map Grid.toRows)
private def box21109_8_gram30_left : Option (Grid 12) := box21109_8_gram30_leftRows.map Grid.ofRows
private theorem box21109_8_gram30_left_eq : splitChild? row21109Orientation.signs box21109_8_gram24_right 0 0 0 7 (191943119806550) false = box21109_8_gram30_left := by decide +kernel

private def box21109_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_8_gram24_right 0 0 0 7 (191943119806550) true).map Grid.toRows)
private def box21109_8_gram30_right : Option (Grid 12) := box21109_8_gram30_rightRows.map Grid.ofRows
private theorem box21109_8_gram30_right_eq : splitChild? row21109Orientation.signs box21109_8_gram24_right 0 0 0 7 (191943119806550) true = box21109_8_gram30_right := by decide +kernel

private def box21109_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram30_left.bind (run row21109Orientation.signs 2 0xa2537320))).map Grid.toRows)
private def box21109_8_gram31_run0 : Option (Grid 12) := box21109_8_gram31_run0Rows.map Grid.ofRows
private theorem box21109_8_gram31_run0_eq : (box21109_8_gram30_left.bind (run row21109Orientation.signs 2 0xa2537320)) = box21109_8_gram31_run0 := by decide +kernel

private theorem box21109_8_gram31_run : box21109_8_gram30_left.bind (run row21109Orientation.signs 2 0xa2537320) = box21109_8_gram31_run0 :=
  box21109_8_gram31_run0_eq

private def box21109_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_8_gram31_run0 0 0 1 2 (95131475306680) false).map Grid.toRows)
private def box21109_8_gram31_left : Option (Grid 12) := box21109_8_gram31_leftRows.map Grid.ofRows
private theorem box21109_8_gram31_left_eq : splitChild? row21109Orientation.signs box21109_8_gram31_run0 0 0 1 2 (95131475306680) false = box21109_8_gram31_left := by decide +kernel

private def box21109_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_8_gram31_run0 0 0 1 2 (95131475306680) true).map Grid.toRows)
private def box21109_8_gram31_right : Option (Grid 12) := box21109_8_gram31_rightRows.map Grid.ofRows
private theorem box21109_8_gram31_right_eq : splitChild? row21109Orientation.signs box21109_8_gram31_run0 0 0 1 2 (95131475306680) true = box21109_8_gram31_right := by decide +kernel

private def box21109_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram31_left.bind (run row21109Orientation.signs 32 0x60a9a6b890b790b4b084a054b462b271b261b490a49096408640b140614086baa6b890b7b096b176b184b084a054605276216521a690b490a490b46096408640614090b7b064b083b4636543b3a260528671b2619041762163406140b7a891b7b497b1a5a054b283b573b173845365436052a732a13281328032827165216340614074205410b7a8b3a5b1a5a793b5737453a25360526542a7327532a432a13242316521732153215021712042103210))).map Grid.toRows)
private def box21109_8_gram32_run0 : Option (Grid 12) := box21109_8_gram32_run0Rows.map Grid.ofRows
private theorem box21109_8_gram32_run0_eq : (box21109_8_gram31_left.bind (run row21109Orientation.signs 32 0x60a9a6b890b790b4b084a054b462b271b261b490a49096408640b140614086baa6b890b7b096b176b184b084a054605276216521a690b490a490b46096408640614090b7b064b083b4636543b3a260528671b2619041762163406140b7a891b7b497b1a5a054b283b573b173845365436052a732a13281328032827165216340614074205410b7a8b3a5b1a5a793b5737453a25360526542a7327532a432a13242316521732153215021712042103210)) = box21109_8_gram32_run0 := by decide +kernel

private def box21109_8_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram32_run0.bind (run row21109Orientation.signs 32 0x60a9a6b890b790b4b084a054b462b271b261b490a49096408640b140614086baa6b890b7b096b176b184b084a054605276216521a690b490a490b46096408640614090b7b064b083b4636543b3a260528671b2619041762163406140b7a891b7b497b1a5a054b283b573b17384536543))).map Grid.toRows)
private def box21109_8_gram32_run32 : Option (Grid 12) := box21109_8_gram32_run32Rows.map Grid.ofRows
private theorem box21109_8_gram32_run32_eq : (box21109_8_gram32_run0.bind (run row21109Orientation.signs 32 0x60a9a6b890b790b4b084a054b462b271b261b490a49096408640b140614086baa6b890b7b096b176b184b084a054605276216521a690b490a490b46096408640614090b7b064b083b4636543b3a260528671b2619041762163406140b7a891b7b497b1a5a054b283b573b17384536543)) = box21109_8_gram32_run32 := by decide +kernel

private def box21109_8_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram32_run32.bind (run row21109Orientation.signs 24 0x60a9a6b890b790b4b084a054b462b271b261b490a49096408640b140614086baa6b890b7b096b176b184b084a0546052))).map Grid.toRows)
private def box21109_8_gram32_run64 : Option (Grid 12) := box21109_8_gram32_run64Rows.map Grid.ofRows
private theorem box21109_8_gram32_run64_eq : (box21109_8_gram32_run32.bind (run row21109Orientation.signs 24 0x60a9a6b890b790b4b084a054b462b271b261b490a49096408640b140614086baa6b890b7b096b176b184b084a0546052)) = box21109_8_gram32_run64 := by decide +kernel

private theorem box21109_8_gram32_run : box21109_8_gram31_left.bind (run row21109Orientation.signs 88 0x60a9a6b890b790b4b084a054b462b271b261b490a49096408640b140614086baa6b890b7b096b176b184b084a054605276216521a690b490a490b46096408640614090b7b064b083b4636543b3a260528671b2619041762163406140b7a891b7b497b1a5a054b283b573b173845365436052a732a13281328032827165216340614074205410b7a8b3a5b1a5a793b5737453a25360526542a7327532a432a13242316521732153215021712042103210) = box21109_8_gram32_run64 :=
  run_from_eq row21109Orientation.signs 32 56 0x60a9a6b890b790b4b084a054b462b271b261b490a49096408640b140614086baa6b890b7b096b176b184b084a054605276216521a690b490a490b46096408640614090b7b064b083b4636543b3a260528671b2619041762163406140b7a891b7b497b1a5a054b283b573b173845365436052a732a13281328032827165216340614074205410b7a8b3a5b1a5a793b5737453a25360526542a7327532a432a13242316521732153215021712042103210 box21109_8_gram32_run0_eq (run_from_eq row21109Orientation.signs 32 24 0x60a9a6b890b790b4b084a054b462b271b261b490a49096408640b140614086baa6b890b7b096b176b184b084a054605276216521a690b490a490b46096408640614090b7b064b083b4636543b3a260528671b2619041762163406140b7a891b7b497b1a5a054b283b573b17384536543 box21109_8_gram32_run32_eq (box21109_8_gram32_run64_eq))

def box21109_8_gram32 : Tree 12 := .close 88 0x60a9a6b890b790b4b084a054b462b271b261b490a49096408640b140614086baa6b890b7b096b176b184b084a054605276216521a690b490a490b46096408640614090b7b064b083b4636543b3a260528671b2619041762163406140b7a891b7b497b1a5a054b283b573b173845365436052a732a13281328032827165216340614074205410b7a8b3a5b1a5a793b5737453a25360526542a7327532a432a13242316521732153215021712042103210
private theorem box21109_8_gram32_checked : box21109_8_gram32.checkToFrom row21109Orientation.signs (fun _ => false) box21109_8_gram31_left = true :=
  Tree.checkToFrom_close_eq box21109_8_gram32_run (by decide +kernel)

private def box21109_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram31_right.bind (run row21109Orientation.signs 32 0xa8b686717621a6909640864061407120a6b890b7b064a054905495a3b08380536052a43284328132867182716521864061402130541042103210b497b3a5b573605276217521652153215021734021307420712042103210))).map Grid.toRows)
private def box21109_8_gram33_run0 : Option (Grid 12) := box21109_8_gram33_run0Rows.map Grid.ofRows
private theorem box21109_8_gram33_run0_eq : (box21109_8_gram31_right.bind (run row21109Orientation.signs 32 0xa8b686717621a6909640864061407120a6b890b7b064a054905495a3b08380536052a43284328132867182716521864061402130541042103210b497b3a5b573605276217521652153215021734021307420712042103210)) = box21109_8_gram33_run0 := by decide +kernel

private def box21109_8_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram33_run0.bind (run row21109Orientation.signs 12 0xa8b686717621a6909640864061407120a6b890b7b064a054))).map Grid.toRows)
private def box21109_8_gram33_run32 : Option (Grid 12) := box21109_8_gram33_run32Rows.map Grid.ofRows
private theorem box21109_8_gram33_run32_eq : (box21109_8_gram33_run0.bind (run row21109Orientation.signs 12 0xa8b686717621a6909640864061407120a6b890b7b064a054)) = box21109_8_gram33_run32 := by decide +kernel

private theorem box21109_8_gram33_run : box21109_8_gram31_right.bind (run row21109Orientation.signs 44 0xa8b686717621a6909640864061407120a6b890b7b064a054905495a3b08380536052a43284328132867182716521864061402130541042103210b497b3a5b573605276217521652153215021734021307420712042103210) = box21109_8_gram33_run32 :=
  run_from_eq row21109Orientation.signs 32 12 0xa8b686717621a6909640864061407120a6b890b7b064a054905495a3b08380536052a43284328132867182716521864061402130541042103210b497b3a5b573605276217521652153215021734021307420712042103210 box21109_8_gram33_run0_eq (box21109_8_gram33_run32_eq)

def box21109_8_gram33 : Tree 12 := .close 44 0xa8b686717621a6909640864061407120a6b890b7b064a054905495a3b08380536052a43284328132867182716521864061402130541042103210b497b3a5b573605276217521652153215021734021307420712042103210
private theorem box21109_8_gram33_checked : box21109_8_gram33.checkToFrom row21109Orientation.signs (fun _ => false) box21109_8_gram31_right = true :=
  Tree.checkToFrom_close_eq box21109_8_gram33_run (by decide +kernel)

def box21109_8_gram31 : Tree 12 := .split 2 0xa2537320 1 2 (95131475306680) box21109_8_gram32 box21109_8_gram33
private theorem box21109_8_gram31_checked : box21109_8_gram31.checkToFrom row21109Orientation.signs (fun _ => false) box21109_8_gram30_left = true :=
  Tree.checkToFrom_split_eq box21109_8_gram31_run box21109_8_gram31_left_eq box21109_8_gram31_right_eq box21109_8_gram32_checked box21109_8_gram33_checked

private def box21109_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram30_right.bind (run row21109Orientation.signs 1 0x7320))).map Grid.toRows)
private def box21109_8_gram34_run0 : Option (Grid 12) := box21109_8_gram34_run0Rows.map Grid.ofRows
private theorem box21109_8_gram34_run0_eq : (box21109_8_gram30_right.bind (run row21109Orientation.signs 1 0x7320)) = box21109_8_gram34_run0 := by decide +kernel

private theorem box21109_8_gram34_run : box21109_8_gram30_right.bind (run row21109Orientation.signs 1 0x7320) = box21109_8_gram34_run0 :=
  box21109_8_gram34_run0_eq

private def box21109_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_8_gram34_run0 0 0 1 2 (95131475306680) false).map Grid.toRows)
private def box21109_8_gram34_left : Option (Grid 12) := box21109_8_gram34_leftRows.map Grid.ofRows
private theorem box21109_8_gram34_left_eq : splitChild? row21109Orientation.signs box21109_8_gram34_run0 0 0 1 2 (95131475306680) false = box21109_8_gram34_left := by decide +kernel

private def box21109_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_8_gram34_run0 0 0 1 2 (95131475306680) true).map Grid.toRows)
private def box21109_8_gram34_right : Option (Grid 12) := box21109_8_gram34_rightRows.map Grid.ofRows
private theorem box21109_8_gram34_right_eq : splitChild? row21109Orientation.signs box21109_8_gram34_run0 0 0 1 2 (95131475306680) true = box21109_8_gram34_right := by decide +kernel

private def box21109_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram34_left.bind (run row21109Orientation.signs 32 0x90b690a6b0949064a04396b0b460a4609640a6b890b7b076b084a054803286b176b186718271b761b0617621b460a4606140b1a5b084a054b462605281328032b571b2718271b261b176b1a565437621652163406140a6b8b7a8b576b5626052813286718271a751762165216140b2a86052a732a13281328271a25365427532a432843281328271543142316521732153215021712042103210))).map Grid.toRows)
private def box21109_8_gram35_run0 : Option (Grid 12) := box21109_8_gram35_run0Rows.map Grid.ofRows
private theorem box21109_8_gram35_run0_eq : (box21109_8_gram34_left.bind (run row21109Orientation.signs 32 0x90b690a6b0949064a04396b0b460a4609640a6b890b7b076b084a054803286b176b186718271b761b0617621b460a4606140b1a5b084a054b462605281328032b571b2718271b261b176b1a565437621652163406140a6b8b7a8b576b5626052813286718271a751762165216140b2a86052a732a13281328271a25365427532a432843281328271543142316521732153215021712042103210)) = box21109_8_gram35_run0 := by decide +kernel

private def box21109_8_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram35_run0.bind (run row21109Orientation.signs 32 0x90b690a6b0949064a04396b0b460a4609640a6b890b7b076b084a054803286b176b186718271b761b0617621b460a4606140b1a5b084a054b462605281328032b571b2718271b261b176b1a565437621652163406140a6b8b7a8))).map Grid.toRows)
private def box21109_8_gram35_run32 : Option (Grid 12) := box21109_8_gram35_run32Rows.map Grid.ofRows
private theorem box21109_8_gram35_run32_eq : (box21109_8_gram35_run0.bind (run row21109Orientation.signs 32 0x90b690a6b0949064a04396b0b460a4609640a6b890b7b076b084a054803286b176b186718271b761b0617621b460a4606140b1a5b084a054b462605281328032b571b2718271b261b176b1a565437621652163406140a6b8b7a8)) = box21109_8_gram35_run32 := by decide +kernel

private def box21109_8_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram35_run32.bind (run row21109Orientation.signs 13 0x90b690a6b0949064a04396b0b460a4609640a6b890b7b076b084))).map Grid.toRows)
private def box21109_8_gram35_run64 : Option (Grid 12) := box21109_8_gram35_run64Rows.map Grid.ofRows
private theorem box21109_8_gram35_run64_eq : (box21109_8_gram35_run32.bind (run row21109Orientation.signs 13 0x90b690a6b0949064a04396b0b460a4609640a6b890b7b076b084)) = box21109_8_gram35_run64 := by decide +kernel

private theorem box21109_8_gram35_run : box21109_8_gram34_left.bind (run row21109Orientation.signs 77 0x90b690a6b0949064a04396b0b460a4609640a6b890b7b076b084a054803286b176b186718271b761b0617621b460a4606140b1a5b084a054b462605281328032b571b2718271b261b176b1a565437621652163406140a6b8b7a8b576b5626052813286718271a751762165216140b2a86052a732a13281328271a25365427532a432843281328271543142316521732153215021712042103210) = box21109_8_gram35_run64 :=
  run_from_eq row21109Orientation.signs 32 45 0x90b690a6b0949064a04396b0b460a4609640a6b890b7b076b084a054803286b176b186718271b761b0617621b460a4606140b1a5b084a054b462605281328032b571b2718271b261b176b1a565437621652163406140a6b8b7a8b576b5626052813286718271a751762165216140b2a86052a732a13281328271a25365427532a432843281328271543142316521732153215021712042103210 box21109_8_gram35_run0_eq (run_from_eq row21109Orientation.signs 32 13 0x90b690a6b0949064a04396b0b460a4609640a6b890b7b076b084a054803286b176b186718271b761b0617621b460a4606140b1a5b084a054b462605281328032b571b2718271b261b176b1a565437621652163406140a6b8b7a8 box21109_8_gram35_run32_eq (box21109_8_gram35_run64_eq))

def box21109_8_gram35 : Tree 12 := .close 77 0x90b690a6b0949064a04396b0b460a4609640a6b890b7b076b084a054803286b176b186718271b761b0617621b460a4606140b1a5b084a054b462605281328032b571b2718271b261b176b1a565437621652163406140a6b8b7a8b576b5626052813286718271a751762165216140b2a86052a732a13281328271a25365427532a432843281328271543142316521732153215021712042103210
private theorem box21109_8_gram35_checked : box21109_8_gram35.checkToFrom row21109Orientation.signs (fun _ => false) box21109_8_gram34_left = true :=
  Tree.checkToFrom_close_eq box21109_8_gram35_run (by decide +kernel)

private def box21109_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram34_right.bind (run row21109Orientation.signs 32 0xa9609640a6b890b790b6b096b076b084b462605286b176b18671b271b261b061a05176216521964061407120b7a890b7b176b1a5b064b583b083b173b46384536052a732a132813280328271a751762165217321502163406140213071203210b7a8b497b3a5b175b573a7537453a2538053605265427532a751652173215321502121307420712042103210))).map Grid.toRows)
private def box21109_8_gram36_run0 : Option (Grid 12) := box21109_8_gram36_run0Rows.map Grid.ofRows
private theorem box21109_8_gram36_run0_eq : (box21109_8_gram34_right.bind (run row21109Orientation.signs 32 0xa9609640a6b890b790b6b096b076b084b462605286b176b18671b271b261b061a05176216521964061407120b7a890b7b176b1a5b064b583b083b173b46384536052a732a132813280328271a751762165217321502163406140213071203210b7a8b497b3a5b175b573a7537453a2538053605265427532a751652173215321502121307420712042103210)) = box21109_8_gram36_run0 := by decide +kernel

private def box21109_8_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram36_run0.bind (run row21109Orientation.signs 32 0xa9609640a6b890b790b6b096b076b084b462605286b176b18671b271b261b061a05176216521964061407120b7a890b7b176b1a5b064b583b083b173b46384536052a732a132813280328271))).map Grid.toRows)
private def box21109_8_gram36_run32 : Option (Grid 12) := box21109_8_gram36_run32Rows.map Grid.ofRows
private theorem box21109_8_gram36_run32_eq : (box21109_8_gram36_run0.bind (run row21109Orientation.signs 32 0xa9609640a6b890b790b6b096b076b084b462605286b176b18671b271b261b061a05176216521964061407120b7a890b7b176b1a5b064b583b083b173b46384536052a732a132813280328271)) = box21109_8_gram36_run32 := by decide +kernel

private def box21109_8_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram36_run32.bind (run row21109Orientation.signs 6 0xa9609640a6b890b790b6b096))).map Grid.toRows)
private def box21109_8_gram36_run64 : Option (Grid 12) := box21109_8_gram36_run64Rows.map Grid.ofRows
private theorem box21109_8_gram36_run64_eq : (box21109_8_gram36_run32.bind (run row21109Orientation.signs 6 0xa9609640a6b890b790b6b096)) = box21109_8_gram36_run64 := by decide +kernel

private theorem box21109_8_gram36_run : box21109_8_gram34_right.bind (run row21109Orientation.signs 70 0xa9609640a6b890b790b6b096b076b084b462605286b176b18671b271b261b061a05176216521964061407120b7a890b7b176b1a5b064b583b083b173b46384536052a732a132813280328271a751762165217321502163406140213071203210b7a8b497b3a5b175b573a7537453a2538053605265427532a751652173215321502121307420712042103210) = box21109_8_gram36_run64 :=
  run_from_eq row21109Orientation.signs 32 38 0xa9609640a6b890b790b6b096b076b084b462605286b176b18671b271b261b061a05176216521964061407120b7a890b7b176b1a5b064b583b083b173b46384536052a732a132813280328271a751762165217321502163406140213071203210b7a8b497b3a5b175b573a7537453a2538053605265427532a751652173215321502121307420712042103210 box21109_8_gram36_run0_eq (run_from_eq row21109Orientation.signs 32 6 0xa9609640a6b890b790b6b096b076b084b462605286b176b18671b271b261b061a05176216521964061407120b7a890b7b176b1a5b064b583b083b173b46384536052a732a132813280328271 box21109_8_gram36_run32_eq (box21109_8_gram36_run64_eq))

def box21109_8_gram36 : Tree 12 := .close 70 0xa9609640a6b890b790b6b096b076b084b462605286b176b18671b271b261b061a05176216521964061407120b7a890b7b176b1a5b064b583b083b173b46384536052a732a132813280328271a751762165217321502163406140213071203210b7a8b497b3a5b175b573a7537453a2538053605265427532a751652173215321502121307420712042103210
private theorem box21109_8_gram36_checked : box21109_8_gram36.checkToFrom row21109Orientation.signs (fun _ => false) box21109_8_gram34_right = true :=
  Tree.checkToFrom_close_eq box21109_8_gram36_run (by decide +kernel)

def box21109_8_gram34 : Tree 12 := .split 1 0x7320 1 2 (95131475306680) box21109_8_gram35 box21109_8_gram36
private theorem box21109_8_gram34_checked : box21109_8_gram34.checkToFrom row21109Orientation.signs (fun _ => false) box21109_8_gram30_right = true :=
  Tree.checkToFrom_split_eq box21109_8_gram34_run box21109_8_gram34_left_eq box21109_8_gram34_right_eq box21109_8_gram35_checked box21109_8_gram36_checked

def box21109_8_gram30 : Tree 12 := .split 0 0x0 0 7 (191943119806550) box21109_8_gram31 box21109_8_gram34
private theorem box21109_8_gram30_checked : box21109_8_gram30.checkToFrom row21109Orientation.signs (fun _ => false) box21109_8_gram24_right = true :=
  Tree.checkToFrom_split_eq box21109_8_gram30_run box21109_8_gram30_left_eq box21109_8_gram30_right_eq box21109_8_gram31_checked box21109_8_gram34_checked

def box21109_8_gram24 : Tree 12 := .split 12 0xa43250216540321021305410321021303210502121303210 0 7 (175665125591393) box21109_8_gram25 box21109_8_gram30
theorem box21109_8_gram24_checked : box21109_8_gram24.checkToFrom row21109Orientation.signs (fun _ => false) box21109_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box21109_8_gram24_run box21109_8_gram24_left_eq box21109_8_gram24_right_eq box21109_8_gram25_checked box21109_8_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
