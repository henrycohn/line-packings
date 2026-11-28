module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box09.Bounds

/-! # Gram checks for row 27758 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_9_gram68_run : box27758_9_gram28_right.bind (run row27758Orientation.signs 0 0x0) = box27758_9_gram28_right :=
  run_from_zero row27758Orientation.signs 0 box27758_9_gram28_right

private def box27758_9_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram28_right 0 0 4 6 (-72551732516033) false).map Grid.toRows)
private def box27758_9_gram68_left : Option (Grid 12) := box27758_9_gram68_leftRows.map Grid.ofRows
private theorem box27758_9_gram68_left_eq : splitChild? row27758Orientation.signs box27758_9_gram28_right 0 0 4 6 (-72551732516033) false = box27758_9_gram68_left := by decide +kernel

private def box27758_9_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram28_right 0 0 4 6 (-72551732516033) true).map Grid.toRows)
private def box27758_9_gram68_right : Option (Grid 12) := box27758_9_gram68_rightRows.map Grid.ofRows
private theorem box27758_9_gram68_right_eq : splitChild? row27758Orientation.signs box27758_9_gram28_right 0 0 4 6 (-72551732516033) true = box27758_9_gram68_right := by decide +kernel

private theorem box27758_9_gram69_run : box27758_9_gram68_left.bind (run row27758Orientation.signs 0 0x0) = box27758_9_gram68_left :=
  run_from_zero row27758Orientation.signs 0 box27758_9_gram68_left

private def box27758_9_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram68_left 0 0 1 9 (168742723994950) false).map Grid.toRows)
private def box27758_9_gram69_left : Option (Grid 12) := box27758_9_gram69_leftRows.map Grid.ofRows
private theorem box27758_9_gram69_left_eq : splitChild? row27758Orientation.signs box27758_9_gram68_left 0 0 1 9 (168742723994950) false = box27758_9_gram69_left := by decide +kernel

private def box27758_9_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram68_left 0 0 1 9 (168742723994950) true).map Grid.toRows)
private def box27758_9_gram69_right : Option (Grid 12) := box27758_9_gram69_rightRows.map Grid.ofRows
private theorem box27758_9_gram69_right_eq : splitChild? row27758Orientation.signs box27758_9_gram68_left 0 0 1 9 (168742723994950) true = box27758_9_gram69_right := by decide +kernel

private def box27758_9_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram69_left.bind (run row27758Orientation.signs 2 0x43818193))).map Grid.toRows)
private def box27758_9_gram70_run0 : Option (Grid 12) := box27758_9_gram70_run0Rows.map Grid.ofRows
private theorem box27758_9_gram70_run0_eq : (box27758_9_gram69_left.bind (run row27758Orientation.signs 2 0x43818193)) = box27758_9_gram70_run0 := by decide +kernel

private theorem box27758_9_gram70_run : box27758_9_gram69_left.bind (run row27758Orientation.signs 2 0x43818193) = box27758_9_gram70_run0 :=
  box27758_9_gram70_run0_eq

private def box27758_9_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram70_run0 0 0 4 6 (-95040150798001) false).map Grid.toRows)
private def box27758_9_gram70_left : Option (Grid 12) := box27758_9_gram70_leftRows.map Grid.ofRows
private theorem box27758_9_gram70_left_eq : splitChild? row27758Orientation.signs box27758_9_gram70_run0 0 0 4 6 (-95040150798001) false = box27758_9_gram70_left := by decide +kernel

private def box27758_9_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram70_run0 0 0 4 6 (-95040150798001) true).map Grid.toRows)
private def box27758_9_gram70_right : Option (Grid 12) := box27758_9_gram70_rightRows.map Grid.ofRows
private theorem box27758_9_gram70_right_eq : splitChild? row27758Orientation.signs box27758_9_gram70_run0 0 0 4 6 (-95040150798001) true = box27758_9_gram70_right := by decide +kernel

private theorem box27758_9_gram71_run : box27758_9_gram70_left.bind (run row27758Orientation.signs 0 0x0) = box27758_9_gram70_left :=
  run_from_zero row27758Orientation.signs 0 box27758_9_gram70_left

private def box27758_9_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram70_left 0 0 1 9 (149372964888504) false).map Grid.toRows)
private def box27758_9_gram71_left : Option (Grid 12) := box27758_9_gram71_leftRows.map Grid.ofRows
private theorem box27758_9_gram71_left_eq : splitChild? row27758Orientation.signs box27758_9_gram70_left 0 0 1 9 (149372964888504) false = box27758_9_gram71_left := by decide +kernel

private def box27758_9_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram70_left 0 0 1 9 (149372964888504) true).map Grid.toRows)
private def box27758_9_gram71_right : Option (Grid 12) := box27758_9_gram71_rightRows.map Grid.ofRows
private theorem box27758_9_gram71_right_eq : splitChild? row27758Orientation.signs box27758_9_gram70_left 0 0 1 9 (149372964888504) true = box27758_9_gram71_right := by decide +kernel

private def box27758_9_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram71_left.bind (run row27758Orientation.signs 17 0x53414031762060944381708187414031709484938193809380434391509195419031))).map Grid.toRows)
private def box27758_9_gram72_run0 : Option (Grid 12) := box27758_9_gram72_run0Rows.map Grid.ofRows
private theorem box27758_9_gram72_run0_eq : (box27758_9_gram71_left.bind (run row27758Orientation.signs 17 0x53414031762060944381708187414031709484938193809380434391509195419031)) = box27758_9_gram72_run0 := by decide +kernel

private theorem box27758_9_gram72_run : box27758_9_gram71_left.bind (run row27758Orientation.signs 17 0x53414031762060944381708187414031709484938193809380434391509195419031) = box27758_9_gram72_run0 :=
  box27758_9_gram72_run0_eq

private def box27758_9_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram72_run0 0 0 4 6 (-106284359938985) false).map Grid.toRows)
private def box27758_9_gram72_left : Option (Grid 12) := box27758_9_gram72_leftRows.map Grid.ofRows
private theorem box27758_9_gram72_left_eq : splitChild? row27758Orientation.signs box27758_9_gram72_run0 0 0 4 6 (-106284359938985) false = box27758_9_gram72_left := by decide +kernel

private def box27758_9_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram72_run0 0 0 4 6 (-106284359938985) true).map Grid.toRows)
private def box27758_9_gram72_right : Option (Grid 12) := box27758_9_gram72_rightRows.map Grid.ofRows
private theorem box27758_9_gram72_right_eq : splitChild? row27758Orientation.signs box27758_9_gram72_run0 0 0 4 6 (-106284359938985) true = box27758_9_gram72_right := by decide +kernel

private def box27758_9_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram72_left.bind (run row27758Orientation.signs 24 0xa861a841a461a061a16571946574976476206072706275949764a1647054869176417621216075946594619460949764))).map Grid.toRows)
private def box27758_9_gram73_run0 : Option (Grid 12) := box27758_9_gram73_run0Rows.map Grid.ofRows
private theorem box27758_9_gram73_run0_eq : (box27758_9_gram72_left.bind (run row27758Orientation.signs 24 0xa861a841a461a061a16571946574976476206072706275949764a1647054869176417621216075946594619460949764)) = box27758_9_gram73_run0 := by decide +kernel

private theorem box27758_9_gram73_run : box27758_9_gram72_left.bind (run row27758Orientation.signs 24 0xa861a841a461a061a16571946574976476206072706275949764a1647054869176417621216075946594619460949764) = box27758_9_gram73_run0 :=
  box27758_9_gram73_run0_eq

private def box27758_9_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram73_run0 0 0 1 9 (139688085335281) false).map Grid.toRows)
private def box27758_9_gram73_left : Option (Grid 12) := box27758_9_gram73_leftRows.map Grid.ofRows
private theorem box27758_9_gram73_left_eq : splitChild? row27758Orientation.signs box27758_9_gram73_run0 0 0 1 9 (139688085335281) false = box27758_9_gram73_left := by decide +kernel

private def box27758_9_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram73_run0 0 0 1 9 (139688085335281) true).map Grid.toRows)
private def box27758_9_gram73_right : Option (Grid 12) := box27758_9_gram73_rightRows.map Grid.ofRows
private theorem box27758_9_gram73_right_eq : splitChild? row27758Orientation.signs box27758_9_gram73_run0 0 0 1 9 (139688085335281) true = box27758_9_gram73_right := by decide +kernel

private def box27758_9_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram73_left.bind (run row27758Orientation.signs 7 0x7062709197417641619460949031))).map Grid.toRows)
private def box27758_9_gram74_run0 : Option (Grid 12) := box27758_9_gram74_run0Rows.map Grid.ofRows
private theorem box27758_9_gram74_run0_eq : (box27758_9_gram73_left.bind (run row27758Orientation.signs 7 0x7062709197417641619460949031)) = box27758_9_gram74_run0 := by decide +kernel

private theorem box27758_9_gram74_run : box27758_9_gram73_left.bind (run row27758Orientation.signs 7 0x7062709197417641619460949031) = box27758_9_gram74_run0 :=
  box27758_9_gram74_run0_eq

def box27758_9_gram74 : Tree 12 := .close 7 0x7062709197417641619460949031
private theorem box27758_9_gram74_checked : box27758_9_gram74.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram73_left = true :=
  Tree.checkToFrom_close_eq box27758_9_gram74_run (by decide +kernel)

private def box27758_9_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram73_right.bind (run row27758Orientation.signs 32 0x41a5a185a18282a1a2818271a2618261a8418741854182702160a45085baa085a165659461946094b584a0848593819380936072849170915091974195419031))).map Grid.toRows)
private def box27758_9_gram75_run0 : Option (Grid 12) := box27758_9_gram75_run0Rows.map Grid.ofRows
private theorem box27758_9_gram75_run0_eq : (box27758_9_gram73_right.bind (run row27758Orientation.signs 32 0x41a5a185a18282a1a2818271a2618261a8418741854182702160a45085baa085a165659461946094b584a0848593819380936072849170915091974195419031)) = box27758_9_gram75_run0 := by decide +kernel

private theorem box27758_9_gram75_run : box27758_9_gram73_right.bind (run row27758Orientation.signs 32 0x41a5a185a18282a1a2818271a2618261a8418741854182702160a45085baa085a165659461946094b584a0848593819380936072849170915091974195419031) = box27758_9_gram75_run0 :=
  box27758_9_gram75_run0_eq

def box27758_9_gram75 : Tree 12 := .close 32 0x41a5a185a18282a1a2818271a2618261a8418741854182702160a45085baa085a165659461946094b584a0848593819380936072849170915091974195419031
private theorem box27758_9_gram75_checked : box27758_9_gram75.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram73_right = true :=
  Tree.checkToFrom_close_eq box27758_9_gram75_run (by decide +kernel)

def box27758_9_gram73 : Tree 12 := .split 24 0xa861a841a461a061a16571946574976476206072706275949764a1647054869176417621216075946594619460949764 1 9 (139688085335281) box27758_9_gram74 box27758_9_gram75
private theorem box27758_9_gram73_checked : box27758_9_gram73.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram72_left = true :=
  Tree.checkToFrom_split_eq box27758_9_gram73_run box27758_9_gram73_left_eq box27758_9_gram73_right_eq box27758_9_gram74_checked box27758_9_gram75_checked

private def box27758_9_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram72_right.bind (run row27758Orientation.signs 6 0x976476212160762061946094))).map Grid.toRows)
private def box27758_9_gram76_run0 : Option (Grid 12) := box27758_9_gram76_run0Rows.map Grid.ofRows
private theorem box27758_9_gram76_run0_eq : (box27758_9_gram72_right.bind (run row27758Orientation.signs 6 0x976476212160762061946094)) = box27758_9_gram76_run0 := by decide +kernel

private theorem box27758_9_gram76_run : box27758_9_gram72_right.bind (run row27758Orientation.signs 6 0x976476212160762061946094) = box27758_9_gram76_run0 :=
  box27758_9_gram76_run0_eq

private def box27758_9_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram76_run0 0 0 1 9 (139688085335281) false).map Grid.toRows)
private def box27758_9_gram76_left : Option (Grid 12) := box27758_9_gram76_leftRows.map Grid.ofRows
private theorem box27758_9_gram76_left_eq : splitChild? row27758Orientation.signs box27758_9_gram76_run0 0 0 1 9 (139688085335281) false = box27758_9_gram76_left := by decide +kernel

private def box27758_9_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram76_run0 0 0 1 9 (139688085335281) true).map Grid.toRows)
private def box27758_9_gram76_right : Option (Grid 12) := box27758_9_gram76_rightRows.map Grid.ofRows
private theorem box27758_9_gram76_right_eq : splitChild? row27758Orientation.signs box27758_9_gram76_run0 0 0 1 9 (139688085335281) true = box27758_9_gram76_right := by decide +kernel

private def box27758_9_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram76_left.bind (run row27758Orientation.signs 30 0x85b7b5748741b480874075407194976470548593b073b072706276415341803140317621216061946094736470548493819375914391509195419031))).map Grid.toRows)
private def box27758_9_gram77_run0 : Option (Grid 12) := box27758_9_gram77_run0Rows.map Grid.ofRows
private theorem box27758_9_gram77_run0_eq : (box27758_9_gram76_left.bind (run row27758Orientation.signs 30 0x85b7b5748741b480874075407194976470548593b073b072706276415341803140317621216061946094736470548493819375914391509195419031)) = box27758_9_gram77_run0 := by decide +kernel

private theorem box27758_9_gram77_run : box27758_9_gram76_left.bind (run row27758Orientation.signs 30 0x85b7b5748741b480874075407194976470548593b073b072706276415341803140317621216061946094736470548493819375914391509195419031) = box27758_9_gram77_run0 :=
  box27758_9_gram77_run0_eq

def box27758_9_gram77 : Tree 12 := .close 30 0x85b7b5748741b480874075407194976470548593b073b072706276415341803140317621216061946094736470548493819375914391509195419031
private theorem box27758_9_gram77_checked : box27758_9_gram77.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram76_left = true :=
  Tree.checkToFrom_close_eq box27758_9_gram77_run (by decide +kernel)

private def box27758_9_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram76_right.bind (run row27758Orientation.signs 32 0xa165657465a3a382a18282a1a28132818271a2618261a8418741a34176212180a160a450a350a085a165759471946094a08465749764a871a4618261a0618641854180314031762121608230a895a395a165759465946194609485938493819365434391509195419031))).map Grid.toRows)
private def box27758_9_gram78_run0 : Option (Grid 12) := box27758_9_gram78_run0Rows.map Grid.ofRows
private theorem box27758_9_gram78_run0_eq : (box27758_9_gram76_right.bind (run row27758Orientation.signs 32 0xa165657465a3a382a18282a1a28132818271a2618261a8418741a34176212180a160a450a350a085a165759471946094a08465749764a871a4618261a0618641854180314031762121608230a895a395a165759465946194609485938493819365434391509195419031)) = box27758_9_gram78_run0 := by decide +kernel

private def box27758_9_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram78_run0.bind (run row27758Orientation.signs 21 0xa165657465a3a382a18282a1a28132818271a2618261a8418741a34176212180a160a450a350a085a165))).map Grid.toRows)
private def box27758_9_gram78_run32 : Option (Grid 12) := box27758_9_gram78_run32Rows.map Grid.ofRows
private theorem box27758_9_gram78_run32_eq : (box27758_9_gram78_run0.bind (run row27758Orientation.signs 21 0xa165657465a3a382a18282a1a28132818271a2618261a8418741a34176212180a160a450a350a085a165)) = box27758_9_gram78_run32 := by decide +kernel

private theorem box27758_9_gram78_run : box27758_9_gram76_right.bind (run row27758Orientation.signs 53 0xa165657465a3a382a18282a1a28132818271a2618261a8418741a34176212180a160a450a350a085a165759471946094a08465749764a871a4618261a0618641854180314031762121608230a895a395a165759465946194609485938493819365434391509195419031) = box27758_9_gram78_run32 :=
  run_from_eq row27758Orientation.signs 32 21 0xa165657465a3a382a18282a1a28132818271a2618261a8418741a34176212180a160a450a350a085a165759471946094a08465749764a871a4618261a0618641854180314031762121608230a895a395a165759465946194609485938493819365434391509195419031 box27758_9_gram78_run0_eq (box27758_9_gram78_run32_eq)

def box27758_9_gram78 : Tree 12 := .close 53 0xa165657465a3a382a18282a1a28132818271a2618261a8418741a34176212180a160a450a350a085a165759471946094a08465749764a871a4618261a0618641854180314031762121608230a895a395a165759465946194609485938493819365434391509195419031
private theorem box27758_9_gram78_checked : box27758_9_gram78.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram76_right = true :=
  Tree.checkToFrom_close_eq box27758_9_gram78_run (by decide +kernel)

def box27758_9_gram76 : Tree 12 := .split 6 0x976476212160762061946094 1 9 (139688085335281) box27758_9_gram77 box27758_9_gram78
private theorem box27758_9_gram76_checked : box27758_9_gram76.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram72_right = true :=
  Tree.checkToFrom_split_eq box27758_9_gram76_run box27758_9_gram76_left_eq box27758_9_gram76_right_eq box27758_9_gram77_checked box27758_9_gram78_checked

def box27758_9_gram72 : Tree 12 := .split 17 0x53414031762060944381708187414031709484938193809380434391509195419031 4 6 (-106284359938985) box27758_9_gram73 box27758_9_gram76
private theorem box27758_9_gram72_checked : box27758_9_gram72.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram71_left = true :=
  Tree.checkToFrom_split_eq box27758_9_gram72_run box27758_9_gram72_left_eq box27758_9_gram72_right_eq box27758_9_gram73_checked box27758_9_gram76_checked

private def box27758_9_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram71_right.bind (run row27758Orientation.signs 32 0x85baa896a9b5b593b980b095b054b593b083b4808640b3985041b980b083b3986094b98450848490b4804081854153418490b083b07243817081408187418031849381934391809195419031))).map Grid.toRows)
private def box27758_9_gram79_run0 : Option (Grid 12) := box27758_9_gram79_run0Rows.map Grid.ofRows
private theorem box27758_9_gram79_run0_eq : (box27758_9_gram71_right.bind (run row27758Orientation.signs 32 0x85baa896a9b5b593b980b095b054b593b083b4808640b3985041b980b083b3986094b98450848490b4804081854153418490b083b07243817081408187418031849381934391809195419031)) = box27758_9_gram79_run0 := by decide +kernel

private def box27758_9_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram79_run0.bind (run row27758Orientation.signs 6 0x85baa896a9b5b593b980b095))).map Grid.toRows)
private def box27758_9_gram79_run32 : Option (Grid 12) := box27758_9_gram79_run32Rows.map Grid.ofRows
private theorem box27758_9_gram79_run32_eq : (box27758_9_gram79_run0.bind (run row27758Orientation.signs 6 0x85baa896a9b5b593b980b095)) = box27758_9_gram79_run32 := by decide +kernel

private theorem box27758_9_gram79_run : box27758_9_gram71_right.bind (run row27758Orientation.signs 38 0x85baa896a9b5b593b980b095b054b593b083b4808640b3985041b980b083b3986094b98450848490b4804081854153418490b083b07243817081408187418031849381934391809195419031) = box27758_9_gram79_run32 :=
  run_from_eq row27758Orientation.signs 32 6 0x85baa896a9b5b593b980b095b054b593b083b4808640b3985041b980b083b3986094b98450848490b4804081854153418490b083b07243817081408187418031849381934391809195419031 box27758_9_gram79_run0_eq (box27758_9_gram79_run32_eq)

def box27758_9_gram79 : Tree 12 := .close 38 0x85baa896a9b5b593b980b095b054b593b083b4808640b3985041b980b083b3986094b98450848490b4804081854153418490b083b07243817081408187418031849381934391809195419031
private theorem box27758_9_gram79_checked : box27758_9_gram79.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram71_right = true :=
  Tree.checkToFrom_close_eq box27758_9_gram79_run (by decide +kernel)

def box27758_9_gram71 : Tree 12 := .split 0 0x0 1 9 (149372964888504) box27758_9_gram72 box27758_9_gram79
private theorem box27758_9_gram71_checked : box27758_9_gram71.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram70_left = true :=
  Tree.checkToFrom_split_eq box27758_9_gram71_run box27758_9_gram71_left_eq box27758_9_gram71_right_eq box27758_9_gram72_checked box27758_9_gram79_checked

private theorem box27758_9_gram80_run : box27758_9_gram70_right.bind (run row27758Orientation.signs 0 0x0) = box27758_9_gram70_right :=
  run_from_zero row27758Orientation.signs 0 box27758_9_gram70_right

private def box27758_9_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram70_right 0 0 1 9 (149372964888504) false).map Grid.toRows)
private def box27758_9_gram80_left : Option (Grid 12) := box27758_9_gram80_leftRows.map Grid.ofRows
private theorem box27758_9_gram80_left_eq : splitChild? row27758Orientation.signs box27758_9_gram70_right 0 0 1 9 (149372964888504) false = box27758_9_gram80_left := by decide +kernel

private def box27758_9_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram70_right 0 0 1 9 (149372964888504) true).map Grid.toRows)
private def box27758_9_gram80_right : Option (Grid 12) := box27758_9_gram80_rightRows.map Grid.ofRows
private theorem box27758_9_gram80_right_eq : splitChild? row27758Orientation.signs box27758_9_gram70_right 0 0 1 9 (149372964888504) true = box27758_9_gram80_right := by decide +kernel

private def box27758_9_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram80_left.bind (run row27758Orientation.signs 15 0x321042812160609453414031823061948193809384914391978195419031))).map Grid.toRows)
private def box27758_9_gram81_run0 : Option (Grid 12) := box27758_9_gram81_run0Rows.map Grid.ofRows
private theorem box27758_9_gram81_run0_eq : (box27758_9_gram80_left.bind (run row27758Orientation.signs 15 0x321042812160609453414031823061948193809384914391978195419031)) = box27758_9_gram81_run0 := by decide +kernel

private theorem box27758_9_gram81_run : box27758_9_gram80_left.bind (run row27758Orientation.signs 15 0x321042812160609453414031823061948193809384914391978195419031) = box27758_9_gram81_run0 :=
  box27758_9_gram81_run0_eq

private def box27758_9_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram81_run0 0 0 4 6 (-83795941657017) false).map Grid.toRows)
private def box27758_9_gram81_left : Option (Grid 12) := box27758_9_gram81_leftRows.map Grid.ofRows
private theorem box27758_9_gram81_left_eq : splitChild? row27758Orientation.signs box27758_9_gram81_run0 0 0 4 6 (-83795941657017) false = box27758_9_gram81_left := by decide +kernel

private def box27758_9_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram81_run0 0 0 4 6 (-83795941657017) true).map Grid.toRows)
private def box27758_9_gram81_right : Option (Grid 12) := box27758_9_gram81_rightRows.map Grid.ofRows
private theorem box27758_9_gram81_right_eq : splitChild? row27758Orientation.signs box27758_9_gram81_run0 0 0 4 6 (-83795941657017) true = box27758_9_gram81_right := by decide +kernel

private theorem box27758_9_gram82_run : box27758_9_gram81_left.bind (run row27758Orientation.signs 0 0x0) = box27758_9_gram81_left :=
  run_from_zero row27758Orientation.signs 0 box27758_9_gram81_left

private def box27758_9_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram81_left 0 0 1 9 (139688085335281) false).map Grid.toRows)
private def box27758_9_gram82_left : Option (Grid 12) := box27758_9_gram82_leftRows.map Grid.ofRows
private theorem box27758_9_gram82_left_eq : splitChild? row27758Orientation.signs box27758_9_gram81_left 0 0 1 9 (139688085335281) false = box27758_9_gram82_left := by decide +kernel

private def box27758_9_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram81_left 0 0 1 9 (139688085335281) true).map Grid.toRows)
private def box27758_9_gram82_right : Option (Grid 12) := box27758_9_gram82_rightRows.map Grid.ofRows
private theorem box27758_9_gram82_right_eq : splitChild? row27758Orientation.signs box27758_9_gram81_left 0 0 1 9 (139688085335281) true = box27758_9_gram82_right := by decide +kernel

private def box27758_9_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram82_left.bind (run row27758Orientation.signs 32 0x41a5a185a184a841a45085baa1656574a061a82176212160a1656094b5847584a0628271a26182618741864185416541403121607620a495a1656594619470946094705484938193654375914391509195419031))).map Grid.toRows)
private def box27758_9_gram83_run0 : Option (Grid 12) := box27758_9_gram83_run0Rows.map Grid.ofRows
private theorem box27758_9_gram83_run0_eq : (box27758_9_gram82_left.bind (run row27758Orientation.signs 32 0x41a5a185a184a841a45085baa1656574a061a82176212160a1656094b5847584a0628271a26182618741864185416541403121607620a495a1656594619470946094705484938193654375914391509195419031)) = box27758_9_gram83_run0 := by decide +kernel

private def box27758_9_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram83_run0.bind (run row27758Orientation.signs 10 0x41a5a185a184a841a45085baa1656574a061a821))).map Grid.toRows)
private def box27758_9_gram83_run32 : Option (Grid 12) := box27758_9_gram83_run32Rows.map Grid.ofRows
private theorem box27758_9_gram83_run32_eq : (box27758_9_gram83_run0.bind (run row27758Orientation.signs 10 0x41a5a185a184a841a45085baa1656574a061a821)) = box27758_9_gram83_run32 := by decide +kernel

private theorem box27758_9_gram83_run : box27758_9_gram82_left.bind (run row27758Orientation.signs 42 0x41a5a185a184a841a45085baa1656574a061a82176212160a1656094b5847584a0628271a26182618741864185416541403121607620a495a1656594619470946094705484938193654375914391509195419031) = box27758_9_gram83_run32 :=
  run_from_eq row27758Orientation.signs 32 10 0x41a5a185a184a841a45085baa1656574a061a82176212160a1656094b5847584a0628271a26182618741864185416541403121607620a495a1656594619470946094705484938193654375914391509195419031 box27758_9_gram83_run0_eq (box27758_9_gram83_run32_eq)

def box27758_9_gram83 : Tree 12 := .close 42 0x41a5a185a184a841a45085baa1656574a061a82176212160a1656094b5847584a0628271a26182618741864185416541403121607620a495a1656594619470946094705484938193654375914391509195419031
private theorem box27758_9_gram83_checked : box27758_9_gram83.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram82_left = true :=
  Tree.checkToFrom_close_eq box27758_9_gram83_run (by decide +kernel)

private def box27758_9_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram82_right.bind (run row27758Orientation.signs 32 0xa4818490a460a160a45060a5a085a1656094a0848593a06284914081a461a061a8418541654153418031a495a16565946194609484938193654343918091509195419031))).map Grid.toRows)
private def box27758_9_gram84_run0 : Option (Grid 12) := box27758_9_gram84_run0Rows.map Grid.ofRows
private theorem box27758_9_gram84_run0_eq : (box27758_9_gram82_right.bind (run row27758Orientation.signs 32 0xa4818490a460a160a45060a5a085a1656094a0848593a06284914081a461a061a8418541654153418031a495a16565946194609484938193654343918091509195419031)) = box27758_9_gram84_run0 := by decide +kernel

private def box27758_9_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram84_run0.bind (run row27758Orientation.signs 2 0xa4818490))).map Grid.toRows)
private def box27758_9_gram84_run32 : Option (Grid 12) := box27758_9_gram84_run32Rows.map Grid.ofRows
private theorem box27758_9_gram84_run32_eq : (box27758_9_gram84_run0.bind (run row27758Orientation.signs 2 0xa4818490)) = box27758_9_gram84_run32 := by decide +kernel

private theorem box27758_9_gram84_run : box27758_9_gram82_right.bind (run row27758Orientation.signs 34 0xa4818490a460a160a45060a5a085a1656094a0848593a06284914081a461a061a8418541654153418031a495a16565946194609484938193654343918091509195419031) = box27758_9_gram84_run32 :=
  run_from_eq row27758Orientation.signs 32 2 0xa4818490a460a160a45060a5a085a1656094a0848593a06284914081a461a061a8418541654153418031a495a16565946194609484938193654343918091509195419031 box27758_9_gram84_run0_eq (box27758_9_gram84_run32_eq)

def box27758_9_gram84 : Tree 12 := .close 34 0xa4818490a460a160a45060a5a085a1656094a0848593a06284914081a461a061a8418541654153418031a495a16565946194609484938193654343918091509195419031
private theorem box27758_9_gram84_checked : box27758_9_gram84.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram82_right = true :=
  Tree.checkToFrom_close_eq box27758_9_gram84_run (by decide +kernel)

def box27758_9_gram82 : Tree 12 := .split 0 0x0 1 9 (139688085335281) box27758_9_gram83 box27758_9_gram84
private theorem box27758_9_gram82_checked : box27758_9_gram82.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram81_left = true :=
  Tree.checkToFrom_split_eq box27758_9_gram82_run box27758_9_gram82_left_eq box27758_9_gram82_right_eq box27758_9_gram83_checked box27758_9_gram84_checked

private def box27758_9_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram81_right.bind (run row27758Orientation.signs 13 0x8261864121608296639461946094926492535261864165414260))).map Grid.toRows)
private def box27758_9_gram85_run0 : Option (Grid 12) := box27758_9_gram85_run0Rows.map Grid.ofRows
private theorem box27758_9_gram85_run0_eq : (box27758_9_gram81_right.bind (run row27758Orientation.signs 13 0x8261864121608296639461946094926492535261864165414260)) = box27758_9_gram85_run0 := by decide +kernel

private theorem box27758_9_gram85_run : box27758_9_gram81_right.bind (run row27758Orientation.signs 13 0x8261864121608296639461946094926492535261864165414260) = box27758_9_gram85_run0 :=
  box27758_9_gram85_run0_eq

private def box27758_9_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram85_run0 0 0 1 9 (139688085335281) false).map Grid.toRows)
private def box27758_9_gram85_left : Option (Grid 12) := box27758_9_gram85_leftRows.map Grid.ofRows
private theorem box27758_9_gram85_left_eq : splitChild? row27758Orientation.signs box27758_9_gram85_run0 0 0 1 9 (139688085335281) false = box27758_9_gram85_left := by decide +kernel

private def box27758_9_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram85_run0 0 0 1 9 (139688085335281) true).map Grid.toRows)
private def box27758_9_gram85_right : Option (Grid 12) := box27758_9_gram85_rightRows.map Grid.ofRows
private theorem box27758_9_gram85_right_eq : splitChild? row27758Orientation.signs box27758_9_gram85_run0 0 0 1 9 (139688085335281) true = box27758_9_gram85_right := by decide +kernel

private def box27758_9_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram85_left.bind (run row27758Orientation.signs 23 0x41a5a185a184a841a450a165a062a061854165414031a495a1656594619460948493819365434391509195419031))).map Grid.toRows)
private def box27758_9_gram86_run0 : Option (Grid 12) := box27758_9_gram86_run0Rows.map Grid.ofRows
private theorem box27758_9_gram86_run0_eq : (box27758_9_gram85_left.bind (run row27758Orientation.signs 23 0x41a5a185a184a841a450a165a062a061854165414031a495a1656594619460948493819365434391509195419031)) = box27758_9_gram86_run0 := by decide +kernel

private theorem box27758_9_gram86_run : box27758_9_gram85_left.bind (run row27758Orientation.signs 23 0x41a5a185a184a841a450a165a062a061854165414031a495a1656594619460948493819365434391509195419031) = box27758_9_gram86_run0 :=
  box27758_9_gram86_run0_eq

def box27758_9_gram86 : Tree 12 := .close 23 0x41a5a185a184a841a450a165a062a061854165414031a495a1656594619460948493819365434391509195419031
private theorem box27758_9_gram86_checked : box27758_9_gram86.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram85_left = true :=
  Tree.checkToFrom_close_eq box27758_9_gram86_run (by decide +kernel)

private def box27758_9_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram85_right.bind (run row27758Orientation.signs 30 0x409660a5a08560948593a062a2818261a061a8418641854165415341803140312180a495a16565946194609481938093654380434391509195419031))).map Grid.toRows)
private def box27758_9_gram87_run0 : Option (Grid 12) := box27758_9_gram87_run0Rows.map Grid.ofRows
private theorem box27758_9_gram87_run0_eq : (box27758_9_gram85_right.bind (run row27758Orientation.signs 30 0x409660a5a08560948593a062a2818261a061a8418641854165415341803140312180a495a16565946194609481938093654380434391509195419031)) = box27758_9_gram87_run0 := by decide +kernel

private theorem box27758_9_gram87_run : box27758_9_gram85_right.bind (run row27758Orientation.signs 30 0x409660a5a08560948593a062a2818261a061a8418641854165415341803140312180a495a16565946194609481938093654380434391509195419031) = box27758_9_gram87_run0 :=
  box27758_9_gram87_run0_eq

def box27758_9_gram87 : Tree 12 := .close 30 0x409660a5a08560948593a062a2818261a061a8418641854165415341803140312180a495a16565946194609481938093654380434391509195419031
private theorem box27758_9_gram87_checked : box27758_9_gram87.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram85_right = true :=
  Tree.checkToFrom_close_eq box27758_9_gram87_run (by decide +kernel)

def box27758_9_gram85 : Tree 12 := .split 13 0x8261864121608296639461946094926492535261864165414260 1 9 (139688085335281) box27758_9_gram86 box27758_9_gram87
private theorem box27758_9_gram85_checked : box27758_9_gram85.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram81_right = true :=
  Tree.checkToFrom_split_eq box27758_9_gram85_run box27758_9_gram85_left_eq box27758_9_gram85_right_eq box27758_9_gram86_checked box27758_9_gram87_checked

def box27758_9_gram81 : Tree 12 := .split 15 0x321042812160609453414031823061948193809384914391978195419031 4 6 (-83795941657017) box27758_9_gram82 box27758_9_gram85
private theorem box27758_9_gram81_checked : box27758_9_gram81.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram80_left = true :=
  Tree.checkToFrom_split_eq box27758_9_gram81_run box27758_9_gram81_left_eq box27758_9_gram81_right_eq box27758_9_gram82_checked box27758_9_gram85_checked

private def box27758_9_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram80_right.bind (run row27758Orientation.signs 32 0x85baa821a165b5848271a26182618541b48021806543408182618490216086408230a16563946094618460846593b0836543b07243817081408187418641534180316194849381934391809195419031))).map Grid.toRows)
private def box27758_9_gram88_run0 : Option (Grid 12) := box27758_9_gram88_run0Rows.map Grid.ofRows
private theorem box27758_9_gram88_run0_eq : (box27758_9_gram80_right.bind (run row27758Orientation.signs 32 0x85baa821a165b5848271a26182618541b48021806543408182618490216086408230a16563946094618460846593b0836543b07243817081408187418641534180316194849381934391809195419031)) = box27758_9_gram88_run0 := by decide +kernel

private def box27758_9_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram88_run0.bind (run row27758Orientation.signs 8 0x85baa821a165b5848271a26182618541))).map Grid.toRows)
private def box27758_9_gram88_run32 : Option (Grid 12) := box27758_9_gram88_run32Rows.map Grid.ofRows
private theorem box27758_9_gram88_run32_eq : (box27758_9_gram88_run0.bind (run row27758Orientation.signs 8 0x85baa821a165b5848271a26182618541)) = box27758_9_gram88_run32 := by decide +kernel

private theorem box27758_9_gram88_run : box27758_9_gram80_right.bind (run row27758Orientation.signs 40 0x85baa821a165b5848271a26182618541b48021806543408182618490216086408230a16563946094618460846593b0836543b07243817081408187418641534180316194849381934391809195419031) = box27758_9_gram88_run32 :=
  run_from_eq row27758Orientation.signs 32 8 0x85baa821a165b5848271a26182618541b48021806543408182618490216086408230a16563946094618460846593b0836543b07243817081408187418641534180316194849381934391809195419031 box27758_9_gram88_run0_eq (box27758_9_gram88_run32_eq)

def box27758_9_gram88 : Tree 12 := .close 40 0x85baa821a165b5848271a26182618541b48021806543408182618490216086408230a16563946094618460846593b0836543b07243817081408187418641534180316194849381934391809195419031
private theorem box27758_9_gram88_checked : box27758_9_gram88.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram80_right = true :=
  Tree.checkToFrom_close_eq box27758_9_gram88_run (by decide +kernel)

def box27758_9_gram80 : Tree 12 := .split 0 0x0 1 9 (149372964888504) box27758_9_gram81 box27758_9_gram88
private theorem box27758_9_gram80_checked : box27758_9_gram80.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram70_right = true :=
  Tree.checkToFrom_split_eq box27758_9_gram80_run box27758_9_gram80_left_eq box27758_9_gram80_right_eq box27758_9_gram81_checked box27758_9_gram88_checked

def box27758_9_gram70 : Tree 12 := .split 2 0x43818193 4 6 (-95040150798001) box27758_9_gram71 box27758_9_gram80
private theorem box27758_9_gram70_checked : box27758_9_gram70.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram69_left = true :=
  Tree.checkToFrom_split_eq box27758_9_gram70_run box27758_9_gram70_left_eq box27758_9_gram70_right_eq box27758_9_gram71_checked box27758_9_gram80_checked

private def box27758_9_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram69_right.bind (run row27758Orientation.signs 8 0x40818490823040818031819380919031))).map Grid.toRows)
private def box27758_9_gram89_run0 : Option (Grid 12) := box27758_9_gram89_run0Rows.map Grid.ofRows
private theorem box27758_9_gram89_run0_eq : (box27758_9_gram69_right.bind (run row27758Orientation.signs 8 0x40818490823040818031819380919031)) = box27758_9_gram89_run0 := by decide +kernel

private theorem box27758_9_gram89_run : box27758_9_gram69_right.bind (run row27758Orientation.signs 8 0x40818490823040818031819380919031) = box27758_9_gram89_run0 :=
  box27758_9_gram89_run0_eq

private def box27758_9_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram89_run0 0 0 4 6 (-95040150798001) false).map Grid.toRows)
private def box27758_9_gram89_left : Option (Grid 12) := box27758_9_gram89_leftRows.map Grid.ofRows
private theorem box27758_9_gram89_left_eq : splitChild? row27758Orientation.signs box27758_9_gram89_run0 0 0 4 6 (-95040150798001) false = box27758_9_gram89_left := by decide +kernel

private def box27758_9_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram89_run0 0 0 4 6 (-95040150798001) true).map Grid.toRows)
private def box27758_9_gram89_right : Option (Grid 12) := box27758_9_gram89_rightRows.map Grid.ofRows
private theorem box27758_9_gram89_right_eq : splitChild? row27758Orientation.signs box27758_9_gram89_run0 0 0 4 6 (-95040150798001) true = box27758_9_gram89_right := by decide +kernel

private def box27758_9_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram89_left.bind (run row27758Orientation.signs 1 0x6194))).map Grid.toRows)
private def box27758_9_gram90_run0 : Option (Grid 12) := box27758_9_gram90_run0Rows.map Grid.ofRows
private theorem box27758_9_gram90_run0_eq : (box27758_9_gram89_left.bind (run row27758Orientation.signs 1 0x6194)) = box27758_9_gram90_run0 := by decide +kernel

private theorem box27758_9_gram90_run : box27758_9_gram89_left.bind (run row27758Orientation.signs 1 0x6194) = box27758_9_gram90_run0 :=
  box27758_9_gram90_run0_eq

private def box27758_9_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram90_run0 0 0 1 9 (188112483101395) false).map Grid.toRows)
private def box27758_9_gram90_left : Option (Grid 12) := box27758_9_gram90_leftRows.map Grid.ofRows
private theorem box27758_9_gram90_left_eq : splitChild? row27758Orientation.signs box27758_9_gram90_run0 0 0 1 9 (188112483101395) false = box27758_9_gram90_left := by decide +kernel

private def box27758_9_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram90_run0 0 0 1 9 (188112483101395) true).map Grid.toRows)
private def box27758_9_gram90_right : Option (Grid 12) := box27758_9_gram90_rightRows.map Grid.ofRows
private theorem box27758_9_gram90_right_eq : splitChild? row27758Orientation.signs box27758_9_gram90_run0 0 0 1 9 (188112483101395) true = box27758_9_gram90_right := by decide +kernel

private def box27758_9_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram90_left.bind (run row27758Orientation.signs 32 0x85bab593a821a26182612180b3988261b9808230a16565433261534121608640b98461848490b48086406094b083b07243817081408187418541803184908193439195419031))).map Grid.toRows)
private def box27758_9_gram91_run0 : Option (Grid 12) := box27758_9_gram91_run0Rows.map Grid.ofRows
private theorem box27758_9_gram91_run0_eq : (box27758_9_gram90_left.bind (run row27758Orientation.signs 32 0x85bab593a821a26182612180b3988261b9808230a16565433261534121608640b98461848490b48086406094b083b07243817081408187418541803184908193439195419031)) = box27758_9_gram91_run0 := by decide +kernel

private def box27758_9_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram91_run0.bind (run row27758Orientation.signs 3 0x85bab593a821))).map Grid.toRows)
private def box27758_9_gram91_run32 : Option (Grid 12) := box27758_9_gram91_run32Rows.map Grid.ofRows
private theorem box27758_9_gram91_run32_eq : (box27758_9_gram91_run0.bind (run row27758Orientation.signs 3 0x85bab593a821)) = box27758_9_gram91_run32 := by decide +kernel

private theorem box27758_9_gram91_run : box27758_9_gram90_left.bind (run row27758Orientation.signs 35 0x85bab593a821a26182612180b3988261b9808230a16565433261534121608640b98461848490b48086406094b083b07243817081408187418541803184908193439195419031) = box27758_9_gram91_run32 :=
  run_from_eq row27758Orientation.signs 32 3 0x85bab593a821a26182612180b3988261b9808230a16565433261534121608640b98461848490b48086406094b083b07243817081408187418541803184908193439195419031 box27758_9_gram91_run0_eq (box27758_9_gram91_run32_eq)

def box27758_9_gram91 : Tree 12 := .close 35 0x85bab593a821a26182612180b3988261b9808230a16565433261534121608640b98461848490b48086406094b083b07243817081408187418541803184908193439195419031
private theorem box27758_9_gram91_checked : box27758_9_gram91.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram90_left = true :=
  Tree.checkToFrom_close_eq box27758_9_gram91_run (by decide +kernel)

private def box27758_9_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram90_right.bind (run row27758Orientation.signs 32 0x319663a561a5a384a184a451a821a3212180a1656593a182a261826132615341823121803210a1656184659343818261a3515341849021808640a165639460946184438140818261864180318490216065946194609461846084819380938643439195419031))).map Grid.toRows)
private def box27758_9_gram92_run0 : Option (Grid 12) := box27758_9_gram92_run0Rows.map Grid.ofRows
private theorem box27758_9_gram92_run0_eq : (box27758_9_gram90_right.bind (run row27758Orientation.signs 32 0x319663a561a5a384a184a451a821a3212180a1656593a182a261826132615341823121803210a1656184659343818261a3515341849021808640a165639460946184438140818261864180318490216065946194609461846084819380938643439195419031)) = box27758_9_gram92_run0 := by decide +kernel

private def box27758_9_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram92_run0.bind (run row27758Orientation.signs 19 0x319663a561a5a384a184a451a821a3212180a1656593a182a261826132615341823121803210))).map Grid.toRows)
private def box27758_9_gram92_run32 : Option (Grid 12) := box27758_9_gram92_run32Rows.map Grid.ofRows
private theorem box27758_9_gram92_run32_eq : (box27758_9_gram92_run0.bind (run row27758Orientation.signs 19 0x319663a561a5a384a184a451a821a3212180a1656593a182a261826132615341823121803210)) = box27758_9_gram92_run32 := by decide +kernel

private theorem box27758_9_gram92_run : box27758_9_gram90_right.bind (run row27758Orientation.signs 51 0x319663a561a5a384a184a451a821a3212180a1656593a182a261826132615341823121803210a1656184659343818261a3515341849021808640a165639460946184438140818261864180318490216065946194609461846084819380938643439195419031) = box27758_9_gram92_run32 :=
  run_from_eq row27758Orientation.signs 32 19 0x319663a561a5a384a184a451a821a3212180a1656593a182a261826132615341823121803210a1656184659343818261a3515341849021808640a165639460946184438140818261864180318490216065946194609461846084819380938643439195419031 box27758_9_gram92_run0_eq (box27758_9_gram92_run32_eq)

def box27758_9_gram92 : Tree 12 := .close 51 0x319663a561a5a384a184a451a821a3212180a1656593a182a261826132615341823121803210a1656184659343818261a3515341849021808640a165639460946184438140818261864180318490216065946194609461846084819380938643439195419031
private theorem box27758_9_gram92_checked : box27758_9_gram92.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram90_right = true :=
  Tree.checkToFrom_close_eq box27758_9_gram92_run (by decide +kernel)

def box27758_9_gram90 : Tree 12 := .split 1 0x6194 1 9 (188112483101395) box27758_9_gram91 box27758_9_gram92
private theorem box27758_9_gram90_checked : box27758_9_gram90.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram89_left = true :=
  Tree.checkToFrom_split_eq box27758_9_gram90_run box27758_9_gram90_left_eq box27758_9_gram90_right_eq box27758_9_gram91_checked box27758_9_gram92_checked

private def box27758_9_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram89_right.bind (run row27758Orientation.signs 15 0x654153412160439682966394618492644361426086404396619460946084))).map Grid.toRows)
private def box27758_9_gram93_run0 : Option (Grid 12) := box27758_9_gram93_run0Rows.map Grid.ofRows
private theorem box27758_9_gram93_run0_eq : (box27758_9_gram89_right.bind (run row27758Orientation.signs 15 0x654153412160439682966394618492644361426086404396619460946084)) = box27758_9_gram93_run0 := by decide +kernel

private theorem box27758_9_gram93_run : box27758_9_gram89_right.bind (run row27758Orientation.signs 15 0x654153412160439682966394618492644361426086404396619460946084) = box27758_9_gram93_run0 :=
  box27758_9_gram93_run0_eq

private def box27758_9_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram93_run0 0 0 1 9 (188112483101395) false).map Grid.toRows)
private def box27758_9_gram93_left : Option (Grid 12) := box27758_9_gram93_leftRows.map Grid.ofRows
private theorem box27758_9_gram93_left_eq : splitChild? row27758Orientation.signs box27758_9_gram93_run0 0 0 1 9 (188112483101395) false = box27758_9_gram93_left := by decide +kernel

private def box27758_9_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram93_run0 0 0 1 9 (188112483101395) true).map Grid.toRows)
private def box27758_9_gram93_right : Option (Grid 12) := box27758_9_gram93_rightRows.map Grid.ofRows
private theorem box27758_9_gram93_right_eq : splitChild? row27758Orientation.signs box27758_9_gram93_run0 0 0 1 9 (188112483101395) true = box27758_9_gram93_right := by decide +kernel

private def box27758_9_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram93_left.bind (run row27758Orientation.signs 14 0x61a5a18282a1a281a261826186412180a16561846593819382619541))).map Grid.toRows)
private def box27758_9_gram94_run0 : Option (Grid 12) := box27758_9_gram94_run0Rows.map Grid.ofRows
private theorem box27758_9_gram94_run0_eq : (box27758_9_gram93_left.bind (run row27758Orientation.signs 14 0x61a5a18282a1a281a261826186412180a16561846593819382619541)) = box27758_9_gram94_run0 := by decide +kernel

private theorem box27758_9_gram94_run : box27758_9_gram93_left.bind (run row27758Orientation.signs 14 0x61a5a18282a1a281a261826186412180a16561846593819382619541) = box27758_9_gram94_run0 :=
  box27758_9_gram94_run0_eq

def box27758_9_gram94 : Tree 12 := .close 14 0x61a5a18282a1a281a261826186412180a16561846593819382619541
private theorem box27758_9_gram94_checked : box27758_9_gram94.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram93_left = true :=
  Tree.checkToFrom_close_eq box27758_9_gram94_run (by decide +kernel)

private def box27758_9_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram93_right.bind (run row27758Orientation.signs 7 0x3196619461848193914386914391))).map Grid.toRows)
private def box27758_9_gram95_run0 : Option (Grid 12) := box27758_9_gram95_run0Rows.map Grid.ofRows
private theorem box27758_9_gram95_run0_eq : (box27758_9_gram93_right.bind (run row27758Orientation.signs 7 0x3196619461848193914386914391)) = box27758_9_gram95_run0 := by decide +kernel

private theorem box27758_9_gram95_run : box27758_9_gram93_right.bind (run row27758Orientation.signs 7 0x3196619461848193914386914391) = box27758_9_gram95_run0 :=
  box27758_9_gram95_run0_eq

def box27758_9_gram95 : Tree 12 := .close 7 0x3196619461848193914386914391
private theorem box27758_9_gram95_checked : box27758_9_gram95.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram93_right = true :=
  Tree.checkToFrom_close_eq box27758_9_gram95_run (by decide +kernel)

def box27758_9_gram93 : Tree 12 := .split 15 0x654153412160439682966394618492644361426086404396619460946084 1 9 (188112483101395) box27758_9_gram94 box27758_9_gram95
private theorem box27758_9_gram93_checked : box27758_9_gram93.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram89_right = true :=
  Tree.checkToFrom_split_eq box27758_9_gram93_run box27758_9_gram93_left_eq box27758_9_gram93_right_eq box27758_9_gram94_checked box27758_9_gram95_checked

def box27758_9_gram89 : Tree 12 := .split 8 0x40818490823040818031819380919031 4 6 (-95040150798001) box27758_9_gram90 box27758_9_gram93
private theorem box27758_9_gram89_checked : box27758_9_gram89.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram69_right = true :=
  Tree.checkToFrom_split_eq box27758_9_gram89_run box27758_9_gram89_left_eq box27758_9_gram89_right_eq box27758_9_gram90_checked box27758_9_gram93_checked

def box27758_9_gram69 : Tree 12 := .split 0 0x0 1 9 (168742723994950) box27758_9_gram70 box27758_9_gram89
private theorem box27758_9_gram69_checked : box27758_9_gram69.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram68_left = true :=
  Tree.checkToFrom_split_eq box27758_9_gram69_run box27758_9_gram69_left_eq box27758_9_gram69_right_eq box27758_9_gram70_checked box27758_9_gram89_checked

private def box27758_9_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram68_right.bind (run row27758Orientation.signs 1 0x4396))).map Grid.toRows)
private def box27758_9_gram96_run0 : Option (Grid 12) := box27758_9_gram96_run0Rows.map Grid.ofRows
private theorem box27758_9_gram96_run0_eq : (box27758_9_gram68_right.bind (run row27758Orientation.signs 1 0x4396)) = box27758_9_gram96_run0 := by decide +kernel

private theorem box27758_9_gram96_run : box27758_9_gram68_right.bind (run row27758Orientation.signs 1 0x4396) = box27758_9_gram96_run0 :=
  box27758_9_gram96_run0_eq

private def box27758_9_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram96_run0 0 0 1 9 (168742723994950) false).map Grid.toRows)
private def box27758_9_gram96_left : Option (Grid 12) := box27758_9_gram96_leftRows.map Grid.ofRows
private theorem box27758_9_gram96_left_eq : splitChild? row27758Orientation.signs box27758_9_gram96_run0 0 0 1 9 (168742723994950) false = box27758_9_gram96_left := by decide +kernel

private def box27758_9_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram96_run0 0 0 1 9 (168742723994950) true).map Grid.toRows)
private def box27758_9_gram96_right : Option (Grid 12) := box27758_9_gram96_rightRows.map Grid.ofRows
private theorem box27758_9_gram96_right_eq : splitChild? row27758Orientation.signs box27758_9_gram96_run0 0 0 1 9 (168742723994950) true = box27758_9_gram96_right := by decide +kernel

private def box27758_9_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram96_left.bind (run row27758Orientation.signs 1 0x4391))).map Grid.toRows)
private def box27758_9_gram97_run0 : Option (Grid 12) := box27758_9_gram97_run0Rows.map Grid.ofRows
private theorem box27758_9_gram97_run0_eq : (box27758_9_gram96_left.bind (run row27758Orientation.signs 1 0x4391)) = box27758_9_gram97_run0 := by decide +kernel

private theorem box27758_9_gram97_run : box27758_9_gram96_left.bind (run row27758Orientation.signs 1 0x4391) = box27758_9_gram97_run0 :=
  box27758_9_gram97_run0_eq

private def box27758_9_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram97_run0 0 0 4 6 (-50063314234065) false).map Grid.toRows)
private def box27758_9_gram97_left : Option (Grid 12) := box27758_9_gram97_leftRows.map Grid.ofRows
private theorem box27758_9_gram97_left_eq : splitChild? row27758Orientation.signs box27758_9_gram97_run0 0 0 4 6 (-50063314234065) false = box27758_9_gram97_left := by decide +kernel

private def box27758_9_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram97_run0 0 0 4 6 (-50063314234065) true).map Grid.toRows)
private def box27758_9_gram97_right : Option (Grid 12) := box27758_9_gram97_rightRows.map Grid.ofRows
private theorem box27758_9_gram97_right_eq : splitChild? row27758Orientation.signs box27758_9_gram97_run0 0 0 4 6 (-50063314234065) true = box27758_9_gram97_right := by decide +kernel

private def box27758_9_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram97_left.bind (run row27758Orientation.signs 2 0x53416194))).map Grid.toRows)
private def box27758_9_gram98_run0 : Option (Grid 12) := box27758_9_gram98_run0Rows.map Grid.ofRows
private theorem box27758_9_gram98_run0_eq : (box27758_9_gram97_left.bind (run row27758Orientation.signs 2 0x53416194)) = box27758_9_gram98_run0 := by decide +kernel

private theorem box27758_9_gram98_run : box27758_9_gram97_left.bind (run row27758Orientation.signs 2 0x53416194) = box27758_9_gram98_run0 :=
  box27758_9_gram98_run0_eq

private def box27758_9_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram98_run0 0 0 1 9 (149372964888504) false).map Grid.toRows)
private def box27758_9_gram98_left : Option (Grid 12) := box27758_9_gram98_leftRows.map Grid.ofRows
private theorem box27758_9_gram98_left_eq : splitChild? row27758Orientation.signs box27758_9_gram98_run0 0 0 1 9 (149372964888504) false = box27758_9_gram98_left := by decide +kernel

private def box27758_9_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram98_run0 0 0 1 9 (149372964888504) true).map Grid.toRows)
private def box27758_9_gram98_right : Option (Grid 12) := box27758_9_gram98_rightRows.map Grid.ofRows
private theorem box27758_9_gram98_right_eq : splitChild? row27758Orientation.signs box27758_9_gram98_run0 0 0 1 9 (149372964888504) true = box27758_9_gram98_right := by decide +kernel

private def box27758_9_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram98_left.bind (run row27758Orientation.signs 13 0x61846593849353414396a4958694639484938193439150919541))).map Grid.toRows)
private def box27758_9_gram99_run0 : Option (Grid 12) := box27758_9_gram99_run0Rows.map Grid.ofRows
private theorem box27758_9_gram99_run0_eq : (box27758_9_gram98_left.bind (run row27758Orientation.signs 13 0x61846593849353414396a4958694639484938193439150919541)) = box27758_9_gram99_run0 := by decide +kernel

private theorem box27758_9_gram99_run : box27758_9_gram98_left.bind (run row27758Orientation.signs 13 0x61846593849353414396a4958694639484938193439150919541) = box27758_9_gram99_run0 :=
  box27758_9_gram99_run0_eq

private def box27758_9_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram99_run0 0 0 4 6 (-61307523375049) false).map Grid.toRows)
private def box27758_9_gram99_left : Option (Grid 12) := box27758_9_gram99_leftRows.map Grid.ofRows
private theorem box27758_9_gram99_left_eq : splitChild? row27758Orientation.signs box27758_9_gram99_run0 0 0 4 6 (-61307523375049) false = box27758_9_gram99_left := by decide +kernel

private def box27758_9_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram99_run0 0 0 4 6 (-61307523375049) true).map Grid.toRows)
private def box27758_9_gram99_right : Option (Grid 12) := box27758_9_gram99_rightRows.map Grid.ofRows
private theorem box27758_9_gram99_right_eq : splitChild? row27758Orientation.signs box27758_9_gram99_run0 0 0 4 6 (-61307523375049) true = box27758_9_gram99_right := by decide +kernel

private def box27758_9_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram99_left.bind (run row27758Orientation.signs 13 0x85a686a58593a861a841a1656593849386416541439663946194))).map Grid.toRows)
private def box27758_9_gram100_run0 : Option (Grid 12) := box27758_9_gram100_run0Rows.map Grid.ofRows
private theorem box27758_9_gram100_run0_eq : (box27758_9_gram99_left.bind (run row27758Orientation.signs 13 0x85a686a58593a861a841a1656593849386416541439663946194)) = box27758_9_gram100_run0 := by decide +kernel

private theorem box27758_9_gram100_run : box27758_9_gram99_left.bind (run row27758Orientation.signs 13 0x85a686a58593a861a841a1656593849386416541439663946194) = box27758_9_gram100_run0 :=
  box27758_9_gram100_run0_eq

def box27758_9_gram100 : Tree 12 := .close 13 0x85a686a58593a861a841a1656593849386416541439663946194
private theorem box27758_9_gram100_checked : box27758_9_gram100.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram99_left = true :=
  Tree.checkToFrom_close_eq box27758_9_gram100_run (by decide +kernel)

private def box27758_9_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram99_right.bind (run row27758Orientation.signs 21 0xa084a064a05484938043a481a861a461a061a84186415041603140314396a16563946194618486416541))).map Grid.toRows)
private def box27758_9_gram101_run0 : Option (Grid 12) := box27758_9_gram101_run0Rows.map Grid.ofRows
private theorem box27758_9_gram101_run0_eq : (box27758_9_gram99_right.bind (run row27758Orientation.signs 21 0xa084a064a05484938043a481a861a461a061a84186415041603140314396a16563946194618486416541)) = box27758_9_gram101_run0 := by decide +kernel

private theorem box27758_9_gram101_run : box27758_9_gram99_right.bind (run row27758Orientation.signs 21 0xa084a064a05484938043a481a861a461a061a84186415041603140314396a16563946194618486416541) = box27758_9_gram101_run0 :=
  box27758_9_gram101_run0_eq

def box27758_9_gram101 : Tree 12 := .close 21 0xa084a064a05484938043a481a861a461a061a84186415041603140314396a16563946194618486416541
private theorem box27758_9_gram101_checked : box27758_9_gram101.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram99_right = true :=
  Tree.checkToFrom_close_eq box27758_9_gram101_run (by decide +kernel)

def box27758_9_gram99 : Tree 12 := .split 13 0x61846593849353414396a4958694639484938193439150919541 4 6 (-61307523375049) box27758_9_gram100 box27758_9_gram101
private theorem box27758_9_gram99_checked : box27758_9_gram99.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram98_left = true :=
  Tree.checkToFrom_split_eq box27758_9_gram99_run box27758_9_gram99_left_eq box27758_9_gram99_right_eq box27758_9_gram100_checked box27758_9_gram101_checked

private def box27758_9_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram98_right.bind (run row27758Orientation.signs 16 0x86a5a861a841864185416541a495a16561946184659384938193654343919541))).map Grid.toRows)
private def box27758_9_gram102_run0 : Option (Grid 12) := box27758_9_gram102_run0Rows.map Grid.ofRows
private theorem box27758_9_gram102_run0_eq : (box27758_9_gram98_right.bind (run row27758Orientation.signs 16 0x86a5a861a841864185416541a495a16561946184659384938193654343919541)) = box27758_9_gram102_run0 := by decide +kernel

private theorem box27758_9_gram102_run : box27758_9_gram98_right.bind (run row27758Orientation.signs 16 0x86a5a861a841864185416541a495a16561946184659384938193654343919541) = box27758_9_gram102_run0 :=
  box27758_9_gram102_run0_eq

def box27758_9_gram102 : Tree 12 := .close 16 0x86a5a861a841864185416541a495a16561946184659384938193654343919541
private theorem box27758_9_gram102_checked : box27758_9_gram102.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram98_right = true :=
  Tree.checkToFrom_close_eq box27758_9_gram102_run (by decide +kernel)

def box27758_9_gram98 : Tree 12 := .split 2 0x53416194 1 9 (149372964888504) box27758_9_gram99 box27758_9_gram102
private theorem box27758_9_gram98_checked : box27758_9_gram98.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram97_left = true :=
  Tree.checkToFrom_split_eq box27758_9_gram98_run box27758_9_gram98_left_eq box27758_9_gram98_right_eq box27758_9_gram99_checked box27758_9_gram102_checked

private def box27758_9_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram97_right.bind (run row27758Orientation.signs 2 0x94314396))).map Grid.toRows)
private def box27758_9_gram103_run0 : Option (Grid 12) := box27758_9_gram103_run0Rows.map Grid.ofRows
private theorem box27758_9_gram103_run0_eq : (box27758_9_gram97_right.bind (run row27758Orientation.signs 2 0x94314396)) = box27758_9_gram103_run0 := by decide +kernel

private theorem box27758_9_gram103_run : box27758_9_gram97_right.bind (run row27758Orientation.signs 2 0x94314396) = box27758_9_gram103_run0 :=
  box27758_9_gram103_run0_eq

def box27758_9_gram103 : Tree 12 := .close 2 0x94314396
private theorem box27758_9_gram103_checked : box27758_9_gram103.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram97_right = true :=
  Tree.checkToFrom_close_eq box27758_9_gram103_run (by decide +kernel)

def box27758_9_gram97 : Tree 12 := .split 1 0x4391 4 6 (-50063314234065) box27758_9_gram98 box27758_9_gram103
private theorem box27758_9_gram97_checked : box27758_9_gram97.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram96_left = true :=
  Tree.checkToFrom_split_eq box27758_9_gram97_run box27758_9_gram97_left_eq box27758_9_gram97_right_eq box27758_9_gram98_checked box27758_9_gram103_checked

private def box27758_9_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram96_right.bind (run row27758Orientation.signs 3 0x419391434391))).map Grid.toRows)
private def box27758_9_gram104_run0 : Option (Grid 12) := box27758_9_gram104_run0Rows.map Grid.ofRows
private theorem box27758_9_gram104_run0_eq : (box27758_9_gram96_right.bind (run row27758Orientation.signs 3 0x419391434391)) = box27758_9_gram104_run0 := by decide +kernel

private theorem box27758_9_gram104_run : box27758_9_gram96_right.bind (run row27758Orientation.signs 3 0x419391434391) = box27758_9_gram104_run0 :=
  box27758_9_gram104_run0_eq

def box27758_9_gram104 : Tree 12 := .close 3 0x419391434391
private theorem box27758_9_gram104_checked : box27758_9_gram104.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram96_right = true :=
  Tree.checkToFrom_close_eq box27758_9_gram104_run (by decide +kernel)

def box27758_9_gram96 : Tree 12 := .split 1 0x4396 1 9 (168742723994950) box27758_9_gram97 box27758_9_gram104
private theorem box27758_9_gram96_checked : box27758_9_gram96.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram68_right = true :=
  Tree.checkToFrom_split_eq box27758_9_gram96_run box27758_9_gram96_left_eq box27758_9_gram96_right_eq box27758_9_gram97_checked box27758_9_gram104_checked

def box27758_9_gram68 : Tree 12 := .split 0 0x0 4 6 (-72551732516033) box27758_9_gram69 box27758_9_gram96
theorem box27758_9_gram68_checked : box27758_9_gram68.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram28_right = true :=
  Tree.checkToFrom_split_eq box27758_9_gram68_run box27758_9_gram68_left_eq box27758_9_gram68_right_eq box27758_9_gram69_checked box27758_9_gram96_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
