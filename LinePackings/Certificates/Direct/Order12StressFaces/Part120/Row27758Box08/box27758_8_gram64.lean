module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box08.Bounds

/-! # Gram checks for row 27758 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_8_gram64_run : box27758_8_gram28_right.bind (run row27758Orientation.signs 0 0x0) = box27758_8_gram28_right :=
  run_from_zero row27758Orientation.signs 0 box27758_8_gram28_right

private def box27758_8_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram28_right 0 0 4 6 (-71693881273669) false).map Grid.toRows)
private def box27758_8_gram64_left : Option (Grid 12) := box27758_8_gram64_leftRows.map Grid.ofRows
private theorem box27758_8_gram64_left_eq : splitChild? row27758Orientation.signs box27758_8_gram28_right 0 0 4 6 (-71693881273669) false = box27758_8_gram64_left := by decide +kernel

private def box27758_8_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram28_right 0 0 4 6 (-71693881273669) true).map Grid.toRows)
private def box27758_8_gram64_right : Option (Grid 12) := box27758_8_gram64_rightRows.map Grid.ofRows
private theorem box27758_8_gram64_right_eq : splitChild? row27758Orientation.signs box27758_8_gram28_right 0 0 4 6 (-71693881273669) true = box27758_8_gram64_right := by decide +kernel

private theorem box27758_8_gram65_run : box27758_8_gram64_left.bind (run row27758Orientation.signs 0 0x0) = box27758_8_gram64_left :=
  run_from_zero row27758Orientation.signs 0 box27758_8_gram64_left

private def box27758_8_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram64_left 0 0 1 9 (168239413224878) false).map Grid.toRows)
private def box27758_8_gram65_left : Option (Grid 12) := box27758_8_gram65_leftRows.map Grid.ofRows
private theorem box27758_8_gram65_left_eq : splitChild? row27758Orientation.signs box27758_8_gram64_left 0 0 1 9 (168239413224878) false = box27758_8_gram65_left := by decide +kernel

private def box27758_8_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram64_left 0 0 1 9 (168239413224878) true).map Grid.toRows)
private def box27758_8_gram65_right : Option (Grid 12) := box27758_8_gram65_rightRows.map Grid.ofRows
private theorem box27758_8_gram65_right_eq : splitChild? row27758Orientation.signs box27758_8_gram64_left 0 0 1 9 (168239413224878) true = box27758_8_gram65_right := by decide +kernel

private def box27758_8_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram65_left.bind (run row27758Orientation.signs 2 0x43818193))).map Grid.toRows)
private def box27758_8_gram66_run0 : Option (Grid 12) := box27758_8_gram66_run0Rows.map Grid.ofRows
private theorem box27758_8_gram66_run0_eq : (box27758_8_gram65_left.bind (run row27758Orientation.signs 2 0x43818193)) = box27758_8_gram66_run0 := by decide +kernel

private theorem box27758_8_gram66_run : box27758_8_gram65_left.bind (run row27758Orientation.signs 2 0x43818193) = box27758_8_gram66_run0 :=
  box27758_8_gram66_run0_eq

private def box27758_8_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram66_run0 0 0 4 6 (-94263702111542) false).map Grid.toRows)
private def box27758_8_gram66_left : Option (Grid 12) := box27758_8_gram66_leftRows.map Grid.ofRows
private theorem box27758_8_gram66_left_eq : splitChild? row27758Orientation.signs box27758_8_gram66_run0 0 0 4 6 (-94263702111542) false = box27758_8_gram66_left := by decide +kernel

private def box27758_8_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram66_run0 0 0 4 6 (-94263702111542) true).map Grid.toRows)
private def box27758_8_gram66_right : Option (Grid 12) := box27758_8_gram66_rightRows.map Grid.ofRows
private theorem box27758_8_gram66_right_eq : splitChild? row27758Orientation.signs box27758_8_gram66_run0 0 0 4 6 (-94263702111542) true = box27758_8_gram66_right := by decide +kernel

private theorem box27758_8_gram67_run : box27758_8_gram66_left.bind (run row27758Orientation.signs 0 0x0) = box27758_8_gram66_left :=
  run_from_zero row27758Orientation.signs 0 box27758_8_gram66_left

private def box27758_8_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram66_left 0 0 1 9 (148802716686863) false).map Grid.toRows)
private def box27758_8_gram67_left : Option (Grid 12) := box27758_8_gram67_leftRows.map Grid.ofRows
private theorem box27758_8_gram67_left_eq : splitChild? row27758Orientation.signs box27758_8_gram66_left 0 0 1 9 (148802716686863) false = box27758_8_gram67_left := by decide +kernel

private def box27758_8_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram66_left 0 0 1 9 (148802716686863) true).map Grid.toRows)
private def box27758_8_gram67_right : Option (Grid 12) := box27758_8_gram67_rightRows.map Grid.ofRows
private theorem box27758_8_gram67_right_eq : splitChild? row27758Orientation.signs box27758_8_gram66_left 0 0 1 9 (148802716686863) true = box27758_8_gram67_right := by decide +kernel

private def box27758_8_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram67_left.bind (run row27758Orientation.signs 16 0x708140316094b584859380434381874153418031403181934391509195419031))).map Grid.toRows)
private def box27758_8_gram68_run0 : Option (Grid 12) := box27758_8_gram68_run0Rows.map Grid.ofRows
private theorem box27758_8_gram68_run0_eq : (box27758_8_gram67_left.bind (run row27758Orientation.signs 16 0x708140316094b584859380434381874153418031403181934391509195419031)) = box27758_8_gram68_run0 := by decide +kernel

private theorem box27758_8_gram68_run : box27758_8_gram67_left.bind (run row27758Orientation.signs 16 0x708140316094b584859380434381874153418031403181934391509195419031) = box27758_8_gram68_run0 :=
  box27758_8_gram68_run0_eq

private def box27758_8_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram68_run0 0 0 4 6 (-105548612530479) false).map Grid.toRows)
private def box27758_8_gram68_left : Option (Grid 12) := box27758_8_gram68_leftRows.map Grid.ofRows
private theorem box27758_8_gram68_left_eq : splitChild? row27758Orientation.signs box27758_8_gram68_run0 0 0 4 6 (-105548612530479) false = box27758_8_gram68_left := by decide +kernel

private def box27758_8_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram68_run0 0 0 4 6 (-105548612530479) true).map Grid.toRows)
private def box27758_8_gram68_right : Option (Grid 12) := box27758_8_gram68_rightRows.map Grid.ofRows
private theorem box27758_8_gram68_right_eq : splitChild? row27758Orientation.signs box27758_8_gram68_run0 0 0 4 6 (-105548612530479) true = box27758_8_gram68_right := by decide +kernel

private def box27758_8_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram68_left.bind (run row27758Orientation.signs 32 0x85bab5a7a78585baa7b8a861a82175408710a165657470628271a2618261874182702160874075407620a165719465749764a164607270628691764176212160759465946194609497647620))).map Grid.toRows)
private def box27758_8_gram69_run0 : Option (Grid 12) := box27758_8_gram69_run0Rows.map Grid.ofRows
private theorem box27758_8_gram69_run0_eq : (box27758_8_gram68_left.bind (run row27758Orientation.signs 32 0x85bab5a7a78585baa7b8a861a82175408710a165657470628271a2618261874182702160874075407620a165719465749764a164607270628691764176212160759465946194609497647620)) = box27758_8_gram69_run0 := by decide +kernel

private def box27758_8_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram69_run0.bind (run row27758Orientation.signs 6 0x85bab5a7a78585baa7b8a861))).map Grid.toRows)
private def box27758_8_gram69_run32 : Option (Grid 12) := box27758_8_gram69_run32Rows.map Grid.ofRows
private theorem box27758_8_gram69_run32_eq : (box27758_8_gram69_run0.bind (run row27758Orientation.signs 6 0x85bab5a7a78585baa7b8a861)) = box27758_8_gram69_run32 := by decide +kernel

private theorem box27758_8_gram69_run : box27758_8_gram68_left.bind (run row27758Orientation.signs 38 0x85bab5a7a78585baa7b8a861a82175408710a165657470628271a2618261874182702160874075407620a165719465749764a164607270628691764176212160759465946194609497647620) = box27758_8_gram69_run32 :=
  run_from_eq row27758Orientation.signs 32 6 0x85bab5a7a78585baa7b8a861a82175408710a165657470628271a2618261874182702160874075407620a165719465749764a164607270628691764176212160759465946194609497647620 box27758_8_gram69_run0_eq (box27758_8_gram69_run32_eq)

def box27758_8_gram69 : Tree 12 := .close 38 0x85bab5a7a78585baa7b8a861a82175408710a165657470628271a2618261874182702160874075407620a165719465749764a164607270628691764176212160759465946194609497647620
private theorem box27758_8_gram69_checked : box27758_8_gram69.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram68_left = true :=
  Tree.checkToFrom_close_eq box27758_8_gram69_run (by decide +kernel)

private def box27758_8_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram68_right.bind (run row27758Orientation.signs 7 0x7194976476212160762061946094))).map Grid.toRows)
private def box27758_8_gram70_run0 : Option (Grid 12) := box27758_8_gram70_run0Rows.map Grid.ofRows
private theorem box27758_8_gram70_run0_eq : (box27758_8_gram68_right.bind (run row27758Orientation.signs 7 0x7194976476212160762061946094)) = box27758_8_gram70_run0 := by decide +kernel

private theorem box27758_8_gram70_run : box27758_8_gram68_right.bind (run row27758Orientation.signs 7 0x7194976476212160762061946094) = box27758_8_gram70_run0 :=
  box27758_8_gram70_run0_eq

private def box27758_8_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram70_run0 0 0 1 9 (139084368417855) false).map Grid.toRows)
private def box27758_8_gram70_left : Option (Grid 12) := box27758_8_gram70_leftRows.map Grid.ofRows
private theorem box27758_8_gram70_left_eq : splitChild? row27758Orientation.signs box27758_8_gram70_run0 0 0 1 9 (139084368417855) false = box27758_8_gram70_left := by decide +kernel

private def box27758_8_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram70_run0 0 0 1 9 (139084368417855) true).map Grid.toRows)
private def box27758_8_gram70_right : Option (Grid 12) := box27758_8_gram70_rightRows.map Grid.ofRows
private theorem box27758_8_gram70_right_eq : splitChild? row27758Orientation.signs box27758_8_gram70_run0 0 0 1 9 (139084368417855) true = box27758_8_gram70_right := by decide +kernel

private def box27758_8_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram70_left.bind (run row27758Orientation.signs 32 0xa06565746072a062a28182718261a0618270216086407620a1657594609465749764a16470546072706287417641403176212160659461946094705475914391509195419031))).map Grid.toRows)
private def box27758_8_gram71_run0 : Option (Grid 12) := box27758_8_gram71_run0Rows.map Grid.ofRows
private theorem box27758_8_gram71_run0_eq : (box27758_8_gram70_left.bind (run row27758Orientation.signs 32 0xa06565746072a062a28182718261a0618270216086407620a1657594609465749764a16470546072706287417641403176212160659461946094705475914391509195419031)) = box27758_8_gram71_run0 := by decide +kernel

private def box27758_8_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram71_run0.bind (run row27758Orientation.signs 3 0xa06565746072))).map Grid.toRows)
private def box27758_8_gram71_run32 : Option (Grid 12) := box27758_8_gram71_run32Rows.map Grid.ofRows
private theorem box27758_8_gram71_run32_eq : (box27758_8_gram71_run0.bind (run row27758Orientation.signs 3 0xa06565746072)) = box27758_8_gram71_run32 := by decide +kernel

private theorem box27758_8_gram71_run : box27758_8_gram70_left.bind (run row27758Orientation.signs 35 0xa06565746072a062a28182718261a0618270216086407620a1657594609465749764a16470546072706287417641403176212160659461946094705475914391509195419031) = box27758_8_gram71_run32 :=
  run_from_eq row27758Orientation.signs 32 3 0xa06565746072a062a28182718261a0618270216086407620a1657594609465749764a16470546072706287417641403176212160659461946094705475914391509195419031 box27758_8_gram71_run0_eq (box27758_8_gram71_run32_eq)

def box27758_8_gram71 : Tree 12 := .close 35 0xa06565746072a062a28182718261a0618270216086407620a1657594609465749764a16470546072706287417641403176212160659461946094705475914391509195419031
private theorem box27758_8_gram71_checked : box27758_8_gram71.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram70_left = true :=
  Tree.checkToFrom_close_eq box27758_8_gram71_run (by decide +kernel)

private def box27758_8_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram70_right.bind (run row27758Orientation.signs 32 0xb182b17282a1b2818271a26182612180b287b1a5a165b584a184657487648593b183a18284918271a461a2618261874186415341803176212160b39882b7a1657594659461946094b984819365438491439195419031))).map Grid.toRows)
private def box27758_8_gram72_run0 : Option (Grid 12) := box27758_8_gram72_run0Rows.map Grid.ofRows
private theorem box27758_8_gram72_run0_eq : (box27758_8_gram70_right.bind (run row27758Orientation.signs 32 0xb182b17282a1b2818271a26182612180b287b1a5a165b584a184657487648593b183a18284918271a461a2618261874186415341803176212160b39882b7a1657594659461946094b984819365438491439195419031)) = box27758_8_gram72_run0 := by decide +kernel

private def box27758_8_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram72_run0.bind (run row27758Orientation.signs 11 0xb182b17282a1b2818271a26182612180b287b1a5a165))).map Grid.toRows)
private def box27758_8_gram72_run32 : Option (Grid 12) := box27758_8_gram72_run32Rows.map Grid.ofRows
private theorem box27758_8_gram72_run32_eq : (box27758_8_gram72_run0.bind (run row27758Orientation.signs 11 0xb182b17282a1b2818271a26182612180b287b1a5a165)) = box27758_8_gram72_run32 := by decide +kernel

private theorem box27758_8_gram72_run : box27758_8_gram70_right.bind (run row27758Orientation.signs 43 0xb182b17282a1b2818271a26182612180b287b1a5a165b584a184657487648593b183a18284918271a461a2618261874186415341803176212160b39882b7a1657594659461946094b984819365438491439195419031) = box27758_8_gram72_run32 :=
  run_from_eq row27758Orientation.signs 32 11 0xb182b17282a1b2818271a26182612180b287b1a5a165b584a184657487648593b183a18284918271a461a2618261874186415341803176212160b39882b7a1657594659461946094b984819365438491439195419031 box27758_8_gram72_run0_eq (box27758_8_gram72_run32_eq)

def box27758_8_gram72 : Tree 12 := .close 43 0xb182b17282a1b2818271a26182612180b287b1a5a165b584a184657487648593b183a18284918271a461a2618261874186415341803176212160b39882b7a1657594659461946094b984819365438491439195419031
private theorem box27758_8_gram72_checked : box27758_8_gram72.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram70_right = true :=
  Tree.checkToFrom_close_eq box27758_8_gram72_run (by decide +kernel)

def box27758_8_gram70 : Tree 12 := .split 7 0x7194976476212160762061946094 1 9 (139084368417855) box27758_8_gram71 box27758_8_gram72
private theorem box27758_8_gram70_checked : box27758_8_gram70.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram68_right = true :=
  Tree.checkToFrom_split_eq box27758_8_gram70_run box27758_8_gram70_left_eq box27758_8_gram70_right_eq box27758_8_gram71_checked box27758_8_gram72_checked

def box27758_8_gram68 : Tree 12 := .split 16 0x708140316094b584859380434381874153418031403181934391509195419031 4 6 (-105548612530479) box27758_8_gram69 box27758_8_gram70
private theorem box27758_8_gram68_checked : box27758_8_gram68.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram67_left = true :=
  Tree.checkToFrom_split_eq box27758_8_gram68_run box27758_8_gram68_left_eq box27758_8_gram68_right_eq box27758_8_gram69_checked box27758_8_gram70_checked

private def box27758_8_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram67_right.bind (run row27758Orientation.signs 32 0x71b8b1958764b154b5937621b980b4802180b095b054b593b193b0838261b980b48021608640b398829660949264b08392534281408152618490b9804260216086403210b3986094b984b18450845274b083428140818490b48042602160b3986094b98475844081854153418490b083b072438170814081874180316594619481934391809195419031))).map Grid.toRows)
private def box27758_8_gram73_run0 : Option (Grid 12) := box27758_8_gram73_run0Rows.map Grid.ofRows
private theorem box27758_8_gram73_run0_eq : (box27758_8_gram67_right.bind (run row27758Orientation.signs 32 0x71b8b1958764b154b5937621b980b4802180b095b054b593b193b0838261b980b48021608640b398829660949264b08392534281408152618490b9804260216086403210b3986094b984b18450845274b083428140818490b48042602160b3986094b98475844081854153418490b083b072438170814081874180316594619481934391809195419031)) = box27758_8_gram73_run0 := by decide +kernel

private def box27758_8_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram73_run0.bind (run row27758Orientation.signs 32 0x71b8b1958764b154b5937621b980b4802180b095b054b593b193b0838261b980b48021608640b398829660949264b08392534281408152618490b9804260216086403210b3986094b984))).map Grid.toRows)
private def box27758_8_gram73_run32 : Option (Grid 12) := box27758_8_gram73_run32Rows.map Grid.ofRows
private theorem box27758_8_gram73_run32_eq : (box27758_8_gram73_run0.bind (run row27758Orientation.signs 32 0x71b8b1958764b154b5937621b980b4802180b095b054b593b193b0838261b980b48021608640b398829660949264b08392534281408152618490b9804260216086403210b3986094b984)) = box27758_8_gram73_run32 := by decide +kernel

private def box27758_8_gram73_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram73_run32.bind (run row27758Orientation.signs 5 0x71b8b1958764b154b593))).map Grid.toRows)
private def box27758_8_gram73_run64 : Option (Grid 12) := box27758_8_gram73_run64Rows.map Grid.ofRows
private theorem box27758_8_gram73_run64_eq : (box27758_8_gram73_run32.bind (run row27758Orientation.signs 5 0x71b8b1958764b154b593)) = box27758_8_gram73_run64 := by decide +kernel

private theorem box27758_8_gram73_run : box27758_8_gram67_right.bind (run row27758Orientation.signs 69 0x71b8b1958764b154b5937621b980b4802180b095b054b593b193b0838261b980b48021608640b398829660949264b08392534281408152618490b9804260216086403210b3986094b984b18450845274b083428140818490b48042602160b3986094b98475844081854153418490b083b072438170814081874180316594619481934391809195419031) = box27758_8_gram73_run64 :=
  run_from_eq row27758Orientation.signs 32 37 0x71b8b1958764b154b5937621b980b4802180b095b054b593b193b0838261b980b48021608640b398829660949264b08392534281408152618490b9804260216086403210b3986094b984b18450845274b083428140818490b48042602160b3986094b98475844081854153418490b083b072438170814081874180316594619481934391809195419031 box27758_8_gram73_run0_eq (run_from_eq row27758Orientation.signs 32 5 0x71b8b1958764b154b5937621b980b4802180b095b054b593b193b0838261b980b48021608640b398829660949264b08392534281408152618490b9804260216086403210b3986094b984 box27758_8_gram73_run32_eq (box27758_8_gram73_run64_eq))

def box27758_8_gram73 : Tree 12 := .close 69 0x71b8b1958764b154b5937621b980b4802180b095b054b593b193b0838261b980b48021608640b398829660949264b08392534281408152618490b9804260216086403210b3986094b984b18450845274b083428140818490b48042602160b3986094b98475844081854153418490b083b072438170814081874180316594619481934391809195419031
private theorem box27758_8_gram73_checked : box27758_8_gram73.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram67_right = true :=
  Tree.checkToFrom_close_eq box27758_8_gram73_run (by decide +kernel)

def box27758_8_gram67 : Tree 12 := .split 0 0x0 1 9 (148802716686863) box27758_8_gram68 box27758_8_gram73
private theorem box27758_8_gram67_checked : box27758_8_gram67.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram66_left = true :=
  Tree.checkToFrom_split_eq box27758_8_gram67_run box27758_8_gram67_left_eq box27758_8_gram67_right_eq box27758_8_gram68_checked box27758_8_gram73_checked

private theorem box27758_8_gram74_run : box27758_8_gram66_right.bind (run row27758Orientation.signs 0 0x0) = box27758_8_gram66_right :=
  run_from_zero row27758Orientation.signs 0 box27758_8_gram66_right

private def box27758_8_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram66_right 0 0 1 9 (148802716686863) false).map Grid.toRows)
private def box27758_8_gram74_left : Option (Grid 12) := box27758_8_gram74_leftRows.map Grid.ofRows
private theorem box27758_8_gram74_left_eq : splitChild? row27758Orientation.signs box27758_8_gram66_right 0 0 1 9 (148802716686863) false = box27758_8_gram74_left := by decide +kernel

private def box27758_8_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram66_right 0 0 1 9 (148802716686863) true).map Grid.toRows)
private def box27758_8_gram74_right : Option (Grid 12) := box27758_8_gram74_rightRows.map Grid.ofRows
private theorem box27758_8_gram74_right_eq : splitChild? row27758Orientation.signs box27758_8_gram66_right 0 0 1 9 (148802716686863) true = box27758_8_gram74_right := by decide +kernel

private def box27758_8_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram74_left.bind (run row27758Orientation.signs 11 0x60945341403181935263864365438491439195419031))).map Grid.toRows)
private def box27758_8_gram75_run0 : Option (Grid 12) := box27758_8_gram75_run0Rows.map Grid.ofRows
private theorem box27758_8_gram75_run0_eq : (box27758_8_gram74_left.bind (run row27758Orientation.signs 11 0x60945341403181935263864365438491439195419031)) = box27758_8_gram75_run0 := by decide +kernel

private theorem box27758_8_gram75_run : box27758_8_gram74_left.bind (run row27758Orientation.signs 11 0x60945341403181935263864365438491439195419031) = box27758_8_gram75_run0 :=
  box27758_8_gram75_run0_eq

private def box27758_8_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram75_run0 0 0 4 6 (-82978791692606) false).map Grid.toRows)
private def box27758_8_gram75_left : Option (Grid 12) := box27758_8_gram75_leftRows.map Grid.ofRows
private theorem box27758_8_gram75_left_eq : splitChild? row27758Orientation.signs box27758_8_gram75_run0 0 0 4 6 (-82978791692606) false = box27758_8_gram75_left := by decide +kernel

private def box27758_8_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram75_run0 0 0 4 6 (-82978791692606) true).map Grid.toRows)
private def box27758_8_gram75_right : Option (Grid 12) := box27758_8_gram75_rightRows.map Grid.ofRows
private theorem box27758_8_gram75_right_eq : splitChild? row27758Orientation.signs box27758_8_gram75_run0 0 0 4 6 (-82978791692606) true = box27758_8_gram75_right := by decide +kernel

private theorem box27758_8_gram76_run : box27758_8_gram75_left.bind (run row27758Orientation.signs 0 0x0) = box27758_8_gram75_left :=
  run_from_zero row27758Orientation.signs 0 box27758_8_gram75_left

private def box27758_8_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram75_left 0 0 1 9 (139084368417855) false).map Grid.toRows)
private def box27758_8_gram76_left : Option (Grid 12) := box27758_8_gram76_leftRows.map Grid.ofRows
private theorem box27758_8_gram76_left_eq : splitChild? row27758Orientation.signs box27758_8_gram75_left 0 0 1 9 (139084368417855) false = box27758_8_gram76_left := by decide +kernel

private def box27758_8_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram75_left 0 0 1 9 (139084368417855) true).map Grid.toRows)
private def box27758_8_gram76_right : Option (Grid 12) := box27758_8_gram76_rightRows.map Grid.ofRows
private theorem box27758_8_gram76_right_eq : splitChild? row27758Orientation.signs box27758_8_gram75_left 0 0 1 9 (139084368417855) true = box27758_8_gram76_right := by decide +kernel

private def box27758_8_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram76_left.bind (run row27758Orientation.signs 21 0x85baa861a841a450b5848593a062a461a06153414031a165659461946094654384914391509195419031))).map Grid.toRows)
private def box27758_8_gram77_run0 : Option (Grid 12) := box27758_8_gram77_run0Rows.map Grid.ofRows
private theorem box27758_8_gram77_run0_eq : (box27758_8_gram76_left.bind (run row27758Orientation.signs 21 0x85baa861a841a450b5848593a062a461a06153414031a165659461946094654384914391509195419031)) = box27758_8_gram77_run0 := by decide +kernel

private theorem box27758_8_gram77_run : box27758_8_gram76_left.bind (run row27758Orientation.signs 21 0x85baa861a841a450b5848593a062a461a06153414031a165659461946094654384914391509195419031) = box27758_8_gram77_run0 :=
  box27758_8_gram77_run0_eq

def box27758_8_gram77 : Tree 12 := .close 21 0x85baa861a841a450b5848593a062a461a06153414031a165659461946094654384914391509195419031
private theorem box27758_8_gram77_checked : box27758_8_gram77.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram76_left = true :=
  Tree.checkToFrom_close_eq box27758_8_gram77_run (by decide +kernel)

private def box27758_8_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram76_right.bind (run row27758Orientation.signs 32 0xa8418490a460a160a45050a660a5a085a1656094a0848593a0624081a461a061a841654153418031a495a1656594619484938193654380434391509195419031))).map Grid.toRows)
private def box27758_8_gram78_run0 : Option (Grid 12) := box27758_8_gram78_run0Rows.map Grid.ofRows
private theorem box27758_8_gram78_run0_eq : (box27758_8_gram76_right.bind (run row27758Orientation.signs 32 0xa8418490a460a160a45050a660a5a085a1656094a0848593a0624081a461a061a841654153418031a495a1656594619484938193654380434391509195419031)) = box27758_8_gram78_run0 := by decide +kernel

private theorem box27758_8_gram78_run : box27758_8_gram76_right.bind (run row27758Orientation.signs 32 0xa8418490a460a160a45050a660a5a085a1656094a0848593a0624081a461a061a841654153418031a495a1656594619484938193654380434391509195419031) = box27758_8_gram78_run0 :=
  box27758_8_gram78_run0_eq

def box27758_8_gram78 : Tree 12 := .close 32 0xa8418490a460a160a45050a660a5a085a1656094a0848593a0624081a461a061a841654153418031a495a1656594619484938193654380434391509195419031
private theorem box27758_8_gram78_checked : box27758_8_gram78.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram76_right = true :=
  Tree.checkToFrom_close_eq box27758_8_gram78_run (by decide +kernel)

def box27758_8_gram76 : Tree 12 := .split 0 0x0 1 9 (139084368417855) box27758_8_gram77 box27758_8_gram78
private theorem box27758_8_gram76_checked : box27758_8_gram76.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram75_left = true :=
  Tree.checkToFrom_split_eq box27758_8_gram76_run box27758_8_gram76_left_eq box27758_8_gram76_right_eq box27758_8_gram77_checked box27758_8_gram78_checked

private def box27758_8_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram75_right.bind (run row27758Orientation.signs 10 0x8261864121608296639461946094926492534260))).map Grid.toRows)
private def box27758_8_gram79_run0 : Option (Grid 12) := box27758_8_gram79_run0Rows.map Grid.ofRows
private theorem box27758_8_gram79_run0_eq : (box27758_8_gram75_right.bind (run row27758Orientation.signs 10 0x8261864121608296639461946094926492534260)) = box27758_8_gram79_run0 := by decide +kernel

private theorem box27758_8_gram79_run : box27758_8_gram75_right.bind (run row27758Orientation.signs 10 0x8261864121608296639461946094926492534260) = box27758_8_gram79_run0 :=
  box27758_8_gram79_run0_eq

private def box27758_8_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram79_run0 0 0 1 9 (139084368417855) false).map Grid.toRows)
private def box27758_8_gram79_left : Option (Grid 12) := box27758_8_gram79_leftRows.map Grid.ofRows
private theorem box27758_8_gram79_left_eq : splitChild? row27758Orientation.signs box27758_8_gram79_run0 0 0 1 9 (139084368417855) false = box27758_8_gram79_left := by decide +kernel

private def box27758_8_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram79_run0 0 0 1 9 (139084368417855) true).map Grid.toRows)
private def box27758_8_gram79_right : Option (Grid 12) := box27758_8_gram79_rightRows.map Grid.ofRows
private theorem box27758_8_gram79_right_eq : splitChild? row27758Orientation.signs box27758_8_gram79_run0 0 0 1 9 (139084368417855) true = box27758_8_gram79_right := by decide +kernel

private def box27758_8_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram79_left.bind (run row27758Orientation.signs 22 0x41a5a185a184a841a450a165a062a06185416541a495a1656594619460948193654384914391509195419031))).map Grid.toRows)
private def box27758_8_gram80_run0 : Option (Grid 12) := box27758_8_gram80_run0Rows.map Grid.ofRows
private theorem box27758_8_gram80_run0_eq : (box27758_8_gram79_left.bind (run row27758Orientation.signs 22 0x41a5a185a184a841a450a165a062a06185416541a495a1656594619460948193654384914391509195419031)) = box27758_8_gram80_run0 := by decide +kernel

private theorem box27758_8_gram80_run : box27758_8_gram79_left.bind (run row27758Orientation.signs 22 0x41a5a185a184a841a450a165a062a06185416541a495a1656594619460948193654384914391509195419031) = box27758_8_gram80_run0 :=
  box27758_8_gram80_run0_eq

def box27758_8_gram80 : Tree 12 := .close 22 0x41a5a185a184a841a450a165a062a06185416541a495a1656594619460948193654384914391509195419031
private theorem box27758_8_gram80_checked : box27758_8_gram80.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram79_left = true :=
  Tree.checkToFrom_close_eq box27758_8_gram80_run (by decide +kernel)

private def box27758_8_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram79_right.bind (run row27758Orientation.signs 22 0x41a5a185a18282a1a281a861a2618261a841864185412180a495a16565946194849381936543804343919541))).map Grid.toRows)
private def box27758_8_gram81_run0 : Option (Grid 12) := box27758_8_gram81_run0Rows.map Grid.ofRows
private theorem box27758_8_gram81_run0_eq : (box27758_8_gram79_right.bind (run row27758Orientation.signs 22 0x41a5a185a18282a1a281a861a2618261a841864185412180a495a16565946194849381936543804343919541)) = box27758_8_gram81_run0 := by decide +kernel

private theorem box27758_8_gram81_run : box27758_8_gram79_right.bind (run row27758Orientation.signs 22 0x41a5a185a18282a1a281a861a2618261a841864185412180a495a16565946194849381936543804343919541) = box27758_8_gram81_run0 :=
  box27758_8_gram81_run0_eq

def box27758_8_gram81 : Tree 12 := .close 22 0x41a5a185a18282a1a281a861a2618261a841864185412180a495a16565946194849381936543804343919541
private theorem box27758_8_gram81_checked : box27758_8_gram81.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram79_right = true :=
  Tree.checkToFrom_close_eq box27758_8_gram81_run (by decide +kernel)

def box27758_8_gram79 : Tree 12 := .split 10 0x8261864121608296639461946094926492534260 1 9 (139084368417855) box27758_8_gram80 box27758_8_gram81
private theorem box27758_8_gram79_checked : box27758_8_gram79.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram75_right = true :=
  Tree.checkToFrom_split_eq box27758_8_gram79_run box27758_8_gram79_left_eq box27758_8_gram79_right_eq box27758_8_gram80_checked box27758_8_gram81_checked

def box27758_8_gram75 : Tree 12 := .split 11 0x60945341403181935263864365438491439195419031 4 6 (-82978791692606) box27758_8_gram76 box27758_8_gram79
private theorem box27758_8_gram75_checked : box27758_8_gram75.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram74_left = true :=
  Tree.checkToFrom_split_eq box27758_8_gram75_run box27758_8_gram75_left_eq box27758_8_gram75_right_eq box27758_8_gram76_checked box27758_8_gram79_checked

private def box27758_8_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram74_right.bind (run row27758Orientation.signs 32 0x71b8b1a5a16565748764b593b193a1828271a2617621b9802180b398b9847584b184b08387618261854176218490b4802180b398a165b984408182618490b480216082306094618460846593b0836543b0727081408187418641534180316194849381934391809195419031))).map Grid.toRows)
private def box27758_8_gram82_run0 : Option (Grid 12) := box27758_8_gram82_run0Rows.map Grid.ofRows
private theorem box27758_8_gram82_run0_eq : (box27758_8_gram74_right.bind (run row27758Orientation.signs 32 0x71b8b1a5a16565748764b593b193a1828271a2617621b9802180b398b9847584b184b08387618261854176218490b4802180b398a165b984408182618490b480216082306094618460846593b0836543b0727081408187418641534180316194849381934391809195419031)) = box27758_8_gram82_run0 := by decide +kernel

private def box27758_8_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram82_run0.bind (run row27758Orientation.signs 22 0x71b8b1a5a16565748764b593b193a1828271a2617621b9802180b398b9847584b184b0838761826185417621))).map Grid.toRows)
private def box27758_8_gram82_run32 : Option (Grid 12) := box27758_8_gram82_run32Rows.map Grid.ofRows
private theorem box27758_8_gram82_run32_eq : (box27758_8_gram82_run0.bind (run row27758Orientation.signs 22 0x71b8b1a5a16565748764b593b193a1828271a2617621b9802180b398b9847584b184b0838761826185417621)) = box27758_8_gram82_run32 := by decide +kernel

private theorem box27758_8_gram82_run : box27758_8_gram74_right.bind (run row27758Orientation.signs 54 0x71b8b1a5a16565748764b593b193a1828271a2617621b9802180b398b9847584b184b08387618261854176218490b4802180b398a165b984408182618490b480216082306094618460846593b0836543b0727081408187418641534180316194849381934391809195419031) = box27758_8_gram82_run32 :=
  run_from_eq row27758Orientation.signs 32 22 0x71b8b1a5a16565748764b593b193a1828271a2617621b9802180b398b9847584b184b08387618261854176218490b4802180b398a165b984408182618490b480216082306094618460846593b0836543b0727081408187418641534180316194849381934391809195419031 box27758_8_gram82_run0_eq (box27758_8_gram82_run32_eq)

def box27758_8_gram82 : Tree 12 := .close 54 0x71b8b1a5a16565748764b593b193a1828271a2617621b9802180b398b9847584b184b08387618261854176218490b4802180b398a165b984408182618490b480216082306094618460846593b0836543b0727081408187418641534180316194849381934391809195419031
private theorem box27758_8_gram82_checked : box27758_8_gram82.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram74_right = true :=
  Tree.checkToFrom_close_eq box27758_8_gram82_run (by decide +kernel)

def box27758_8_gram74 : Tree 12 := .split 0 0x0 1 9 (148802716686863) box27758_8_gram75 box27758_8_gram82
private theorem box27758_8_gram74_checked : box27758_8_gram74.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram66_right = true :=
  Tree.checkToFrom_split_eq box27758_8_gram74_run box27758_8_gram74_left_eq box27758_8_gram74_right_eq box27758_8_gram75_checked box27758_8_gram82_checked

def box27758_8_gram66 : Tree 12 := .split 2 0x43818193 4 6 (-94263702111542) box27758_8_gram67 box27758_8_gram74
private theorem box27758_8_gram66_checked : box27758_8_gram66.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram65_left = true :=
  Tree.checkToFrom_split_eq box27758_8_gram66_run box27758_8_gram66_left_eq box27758_8_gram66_right_eq box27758_8_gram67_checked box27758_8_gram74_checked

private def box27758_8_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram65_right.bind (run row27758Orientation.signs 17 0xb0838490b398b9844081849082304081803184906194819380938043439195419031))).map Grid.toRows)
private def box27758_8_gram83_run0 : Option (Grid 12) := box27758_8_gram83_run0Rows.map Grid.ofRows
private theorem box27758_8_gram83_run0_eq : (box27758_8_gram65_right.bind (run row27758Orientation.signs 17 0xb0838490b398b9844081849082304081803184906194819380938043439195419031)) = box27758_8_gram83_run0 := by decide +kernel

private theorem box27758_8_gram83_run : box27758_8_gram65_right.bind (run row27758Orientation.signs 17 0xb0838490b398b9844081849082304081803184906194819380938043439195419031) = box27758_8_gram83_run0 :=
  box27758_8_gram83_run0_eq

private def box27758_8_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram83_run0 0 0 4 6 (-94263702111542) false).map Grid.toRows)
private def box27758_8_gram83_left : Option (Grid 12) := box27758_8_gram83_leftRows.map Grid.ofRows
private theorem box27758_8_gram83_left_eq : splitChild? row27758Orientation.signs box27758_8_gram83_run0 0 0 4 6 (-94263702111542) false = box27758_8_gram83_left := by decide +kernel

private def box27758_8_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram83_run0 0 0 4 6 (-94263702111542) true).map Grid.toRows)
private def box27758_8_gram83_right : Option (Grid 12) := box27758_8_gram83_rightRows.map Grid.ofRows
private theorem box27758_8_gram83_right_eq : splitChild? row27758Orientation.signs box27758_8_gram83_run0 0 0 4 6 (-94263702111542) true = box27758_8_gram83_right := by decide +kernel

private def box27758_8_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram83_left.bind (run row27758Orientation.signs 1 0x6194))).map Grid.toRows)
private def box27758_8_gram84_run0 : Option (Grid 12) := box27758_8_gram84_run0Rows.map Grid.ofRows
private theorem box27758_8_gram84_run0_eq : (box27758_8_gram83_left.bind (run row27758Orientation.signs 1 0x6194)) = box27758_8_gram84_run0 := by decide +kernel

private theorem box27758_8_gram84_run : box27758_8_gram83_left.bind (run row27758Orientation.signs 1 0x6194) = box27758_8_gram84_run0 :=
  box27758_8_gram84_run0_eq

private def box27758_8_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram84_run0 0 0 1 9 (187676109762893) false).map Grid.toRows)
private def box27758_8_gram84_left : Option (Grid 12) := box27758_8_gram84_leftRows.map Grid.ofRows
private theorem box27758_8_gram84_left_eq : splitChild? row27758Orientation.signs box27758_8_gram84_run0 0 0 1 9 (187676109762893) false = box27758_8_gram84_left := by decide +kernel

private def box27758_8_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram84_run0 0 0 1 9 (187676109762893) true).map Grid.toRows)
private def box27758_8_gram84_right : Option (Grid 12) := box27758_8_gram84_rightRows.map Grid.ofRows
private theorem box27758_8_gram84_right_eq : splitChild? row27758Orientation.signs box27758_8_gram84_run0 0 0 1 9 (187676109762893) true = box27758_8_gram84_right := by decide +kernel

private def box27758_8_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram84_left.bind (run row27758Orientation.signs 32 0x85bab593a821b9802180b0838271a26182612180b398826153418230a165b984326185418490b4802160864060946184b083b072438170814081874180318193654343919031))).map Grid.toRows)
private def box27758_8_gram85_run0 : Option (Grid 12) := box27758_8_gram85_run0Rows.map Grid.ofRows
private theorem box27758_8_gram85_run0_eq : (box27758_8_gram84_left.bind (run row27758Orientation.signs 32 0x85bab593a821b9802180b0838271a26182612180b398826153418230a165b984326185418490b4802160864060946184b083b072438170814081874180318193654343919031)) = box27758_8_gram85_run0 := by decide +kernel

private def box27758_8_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram85_run0.bind (run row27758Orientation.signs 3 0x85bab593a821))).map Grid.toRows)
private def box27758_8_gram85_run32 : Option (Grid 12) := box27758_8_gram85_run32Rows.map Grid.ofRows
private theorem box27758_8_gram85_run32_eq : (box27758_8_gram85_run0.bind (run row27758Orientation.signs 3 0x85bab593a821)) = box27758_8_gram85_run32 := by decide +kernel

private theorem box27758_8_gram85_run : box27758_8_gram84_left.bind (run row27758Orientation.signs 35 0x85bab593a821b9802180b0838271a26182612180b398826153418230a165b984326185418490b4802160864060946184b083b072438170814081874180318193654343919031) = box27758_8_gram85_run32 :=
  run_from_eq row27758Orientation.signs 32 3 0x85bab593a821b9802180b0838271a26182612180b398826153418230a165b984326185418490b4802160864060946184b083b072438170814081874180318193654343919031 box27758_8_gram85_run0_eq (box27758_8_gram85_run32_eq)

def box27758_8_gram85 : Tree 12 := .close 35 0x85bab593a821b9802180b0838271a26182612180b398826153418230a165b984326185418490b4802160864060946184b083b072438170814081874180318193654343919031
private theorem box27758_8_gram85_checked : box27758_8_gram85.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram84_left = true :=
  Tree.checkToFrom_close_eq box27758_8_gram85_run (by decide +kernel)

private def box27758_8_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram84_right.bind (run row27758Orientation.signs 32 0x9431439663a5a384a861a361a4515341a821a3213210a396a986a186a1656394618465934381a261a3515341a821849021808640609443814081a26182618031849021608640a165659461946094618460848193809395419031))).map Grid.toRows)
private def box27758_8_gram86_run0 : Option (Grid 12) := box27758_8_gram86_run0Rows.map Grid.ofRows
private theorem box27758_8_gram86_run0_eq : (box27758_8_gram84_right.bind (run row27758Orientation.signs 32 0x9431439663a5a384a861a361a4515341a821a3213210a396a986a186a1656394618465934381a261a3515341a821849021808640609443814081a26182618031849021608640a165659461946094618460848193809395419031)) = box27758_8_gram86_run0 := by decide +kernel

private def box27758_8_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram86_run0.bind (run row27758Orientation.signs 13 0x9431439663a5a384a861a361a4515341a821a3213210a396a986))).map Grid.toRows)
private def box27758_8_gram86_run32 : Option (Grid 12) := box27758_8_gram86_run32Rows.map Grid.ofRows
private theorem box27758_8_gram86_run32_eq : (box27758_8_gram86_run0.bind (run row27758Orientation.signs 13 0x9431439663a5a384a861a361a4515341a821a3213210a396a986)) = box27758_8_gram86_run32 := by decide +kernel

private theorem box27758_8_gram86_run : box27758_8_gram84_right.bind (run row27758Orientation.signs 45 0x9431439663a5a384a861a361a4515341a821a3213210a396a986a186a1656394618465934381a261a3515341a821849021808640609443814081a26182618031849021608640a165659461946094618460848193809395419031) = box27758_8_gram86_run32 :=
  run_from_eq row27758Orientation.signs 32 13 0x9431439663a5a384a861a361a4515341a821a3213210a396a986a186a1656394618465934381a261a3515341a821849021808640609443814081a26182618031849021608640a165659461946094618460848193809395419031 box27758_8_gram86_run0_eq (box27758_8_gram86_run32_eq)

def box27758_8_gram86 : Tree 12 := .close 45 0x9431439663a5a384a861a361a4515341a821a3213210a396a986a186a1656394618465934381a261a3515341a821849021808640609443814081a26182618031849021608640a165659461946094618460848193809395419031
private theorem box27758_8_gram86_checked : box27758_8_gram86.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram84_right = true :=
  Tree.checkToFrom_close_eq box27758_8_gram86_run (by decide +kernel)

def box27758_8_gram84 : Tree 12 := .split 1 0x6194 1 9 (187676109762893) box27758_8_gram85 box27758_8_gram86
private theorem box27758_8_gram84_checked : box27758_8_gram84.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram83_left = true :=
  Tree.checkToFrom_split_eq box27758_8_gram84_run box27758_8_gram84_left_eq box27758_8_gram84_right_eq box27758_8_gram85_checked box27758_8_gram86_checked

private def box27758_8_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram83_right.bind (run row27758Orientation.signs 32 0xa385a865a3656594a38465939583a453a861a450a34085ba86a5a085a365a084508465939583b5635081a36185bab6a8b398b984b563a821b4802180b6a8b398b984b584b0835043a182a2618261a061a4515341a821b4802180b3984396a182b072a2618261a32121803210b9a8a986a186a1656394706485936593a861a261826165415341a821762121804396a165639465934361a2618261a35153412160864043968296a1656394618460849264436165414260864043966194609461846084))).map Grid.toRows)
private def box27758_8_gram87_run0 : Option (Grid 12) := box27758_8_gram87_run0Rows.map Grid.ofRows
private theorem box27758_8_gram87_run0_eq : (box27758_8_gram83_right.bind (run row27758Orientation.signs 32 0xa385a865a3656594a38465939583a453a861a450a34085ba86a5a085a365a084508465939583b5635081a36185bab6a8b398b984b563a821b4802180b6a8b398b984b584b0835043a182a2618261a061a4515341a821b4802180b3984396a182b072a2618261a32121803210b9a8a986a186a1656394706485936593a861a261826165415341a821762121804396a165639465934361a2618261a35153412160864043968296a1656394618460849264436165414260864043966194609461846084)) = box27758_8_gram87_run0 := by decide +kernel

private def box27758_8_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram87_run0.bind (run row27758Orientation.signs 32 0xa385a865a3656594a38465939583a453a861a450a34085ba86a5a085a365a084508465939583b5635081a36185bab6a8b398b984b563a821b4802180b6a8b398b984b584b0835043a182a2618261a061a4515341a821b4802180b3984396a182b072a2618261a32121803210b9a8a986a186a1656394706485936593a861a2618261))).map Grid.toRows)
private def box27758_8_gram87_run32 : Option (Grid 12) := box27758_8_gram87_run32Rows.map Grid.ofRows
private theorem box27758_8_gram87_run32_eq : (box27758_8_gram87_run0.bind (run row27758Orientation.signs 32 0xa385a865a3656594a38465939583a453a861a450a34085ba86a5a085a365a084508465939583b5635081a36185bab6a8b398b984b563a821b4802180b6a8b398b984b584b0835043a182a2618261a061a4515341a821b4802180b3984396a182b072a2618261a32121803210b9a8a986a186a1656394706485936593a861a2618261)) = box27758_8_gram87_run32 := by decide +kernel

private def box27758_8_gram87_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram87_run32.bind (run row27758Orientation.signs 32 0xa385a865a3656594a38465939583a453a861a450a34085ba86a5a085a365a084508465939583b5635081a36185bab6a8b398b984b563a821b4802180b6a8b398b984))).map Grid.toRows)
private def box27758_8_gram87_run64 : Option (Grid 12) := box27758_8_gram87_run64Rows.map Grid.ofRows
private theorem box27758_8_gram87_run64_eq : (box27758_8_gram87_run32.bind (run row27758Orientation.signs 32 0xa385a865a3656594a38465939583a453a861a450a34085ba86a5a085a365a084508465939583b5635081a36185bab6a8b398b984b563a821b4802180b6a8b398b984)) = box27758_8_gram87_run64 := by decide +kernel

private def box27758_8_gram87_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram87_run64.bind (run row27758Orientation.signs 1 0xa385))).map Grid.toRows)
private def box27758_8_gram87_run96 : Option (Grid 12) := box27758_8_gram87_run96Rows.map Grid.ofRows
private theorem box27758_8_gram87_run96_eq : (box27758_8_gram87_run64.bind (run row27758Orientation.signs 1 0xa385)) = box27758_8_gram87_run96 := by decide +kernel

private theorem box27758_8_gram87_run : box27758_8_gram83_right.bind (run row27758Orientation.signs 97 0xa385a865a3656594a38465939583a453a861a450a34085ba86a5a085a365a084508465939583b5635081a36185bab6a8b398b984b563a821b4802180b6a8b398b984b584b0835043a182a2618261a061a4515341a821b4802180b3984396a182b072a2618261a32121803210b9a8a986a186a1656394706485936593a861a261826165415341a821762121804396a165639465934361a2618261a35153412160864043968296a1656394618460849264436165414260864043966194609461846084) = box27758_8_gram87_run96 :=
  run_from_eq row27758Orientation.signs 32 65 0xa385a865a3656594a38465939583a453a861a450a34085ba86a5a085a365a084508465939583b5635081a36185bab6a8b398b984b563a821b4802180b6a8b398b984b584b0835043a182a2618261a061a4515341a821b4802180b3984396a182b072a2618261a32121803210b9a8a986a186a1656394706485936593a861a261826165415341a821762121804396a165639465934361a2618261a35153412160864043968296a1656394618460849264436165414260864043966194609461846084 box27758_8_gram87_run0_eq (run_from_eq row27758Orientation.signs 32 33 0xa385a865a3656594a38465939583a453a861a450a34085ba86a5a085a365a084508465939583b5635081a36185bab6a8b398b984b563a821b4802180b6a8b398b984b584b0835043a182a2618261a061a4515341a821b4802180b3984396a182b072a2618261a32121803210b9a8a986a186a1656394706485936593a861a2618261 box27758_8_gram87_run32_eq (run_from_eq row27758Orientation.signs 32 1 0xa385a865a3656594a38465939583a453a861a450a34085ba86a5a085a365a084508465939583b5635081a36185bab6a8b398b984b563a821b4802180b6a8b398b984 box27758_8_gram87_run64_eq (box27758_8_gram87_run96_eq)))

def box27758_8_gram87 : Tree 12 := .close 97 0xa385a865a3656594a38465939583a453a861a450a34085ba86a5a085a365a084508465939583b5635081a36185bab6a8b398b984b563a821b4802180b6a8b398b984b584b0835043a182a2618261a061a4515341a821b4802180b3984396a182b072a2618261a32121803210b9a8a986a186a1656394706485936593a861a261826165415341a821762121804396a165639465934361a2618261a35153412160864043968296a1656394618460849264436165414260864043966194609461846084
private theorem box27758_8_gram87_checked : box27758_8_gram87.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram83_right = true :=
  Tree.checkToFrom_close_eq box27758_8_gram87_run (by decide +kernel)

def box27758_8_gram83 : Tree 12 := .split 17 0xb0838490b398b9844081849082304081803184906194819380938043439195419031 4 6 (-94263702111542) box27758_8_gram84 box27758_8_gram87
private theorem box27758_8_gram83_checked : box27758_8_gram83.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram65_right = true :=
  Tree.checkToFrom_split_eq box27758_8_gram83_run box27758_8_gram83_left_eq box27758_8_gram83_right_eq box27758_8_gram84_checked box27758_8_gram87_checked

def box27758_8_gram65 : Tree 12 := .split 0 0x0 1 9 (168239413224878) box27758_8_gram66 box27758_8_gram83
private theorem box27758_8_gram65_checked : box27758_8_gram65.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram64_left = true :=
  Tree.checkToFrom_split_eq box27758_8_gram65_run box27758_8_gram65_left_eq box27758_8_gram65_right_eq box27758_8_gram66_checked box27758_8_gram83_checked

private def box27758_8_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram64_right.bind (run row27758Orientation.signs 1 0x4396))).map Grid.toRows)
private def box27758_8_gram88_run0 : Option (Grid 12) := box27758_8_gram88_run0Rows.map Grid.ofRows
private theorem box27758_8_gram88_run0_eq : (box27758_8_gram64_right.bind (run row27758Orientation.signs 1 0x4396)) = box27758_8_gram88_run0 := by decide +kernel

private theorem box27758_8_gram88_run : box27758_8_gram64_right.bind (run row27758Orientation.signs 1 0x4396) = box27758_8_gram88_run0 :=
  box27758_8_gram88_run0_eq

private def box27758_8_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram88_run0 0 0 1 9 (168239413224878) false).map Grid.toRows)
private def box27758_8_gram88_left : Option (Grid 12) := box27758_8_gram88_leftRows.map Grid.ofRows
private theorem box27758_8_gram88_left_eq : splitChild? row27758Orientation.signs box27758_8_gram88_run0 0 0 1 9 (168239413224878) false = box27758_8_gram88_left := by decide +kernel

private def box27758_8_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram88_run0 0 0 1 9 (168239413224878) true).map Grid.toRows)
private def box27758_8_gram88_right : Option (Grid 12) := box27758_8_gram88_rightRows.map Grid.ofRows
private theorem box27758_8_gram88_right_eq : splitChild? row27758Orientation.signs box27758_8_gram88_run0 0 0 1 9 (168239413224878) true = box27758_8_gram88_right := by decide +kernel

private def box27758_8_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram88_left.bind (run row27758Orientation.signs 1 0x4391))).map Grid.toRows)
private def box27758_8_gram89_run0 : Option (Grid 12) := box27758_8_gram89_run0Rows.map Grid.ofRows
private theorem box27758_8_gram89_run0_eq : (box27758_8_gram88_left.bind (run row27758Orientation.signs 1 0x4391)) = box27758_8_gram89_run0 := by decide +kernel

private theorem box27758_8_gram89_run : box27758_8_gram88_left.bind (run row27758Orientation.signs 1 0x4391) = box27758_8_gram89_run0 :=
  box27758_8_gram89_run0_eq

private def box27758_8_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram89_run0 0 0 4 6 (-49124060435796) false).map Grid.toRows)
private def box27758_8_gram89_left : Option (Grid 12) := box27758_8_gram89_leftRows.map Grid.ofRows
private theorem box27758_8_gram89_left_eq : splitChild? row27758Orientation.signs box27758_8_gram89_run0 0 0 4 6 (-49124060435796) false = box27758_8_gram89_left := by decide +kernel

private def box27758_8_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram89_run0 0 0 4 6 (-49124060435796) true).map Grid.toRows)
private def box27758_8_gram89_right : Option (Grid 12) := box27758_8_gram89_rightRows.map Grid.ofRows
private theorem box27758_8_gram89_right_eq : splitChild? row27758Orientation.signs box27758_8_gram89_run0 0 0 4 6 (-49124060435796) true = box27758_8_gram89_right := by decide +kernel

private def box27758_8_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram89_left.bind (run row27758Orientation.signs 3 0x534140316194))).map Grid.toRows)
private def box27758_8_gram90_run0 : Option (Grid 12) := box27758_8_gram90_run0Rows.map Grid.ofRows
private theorem box27758_8_gram90_run0_eq : (box27758_8_gram89_left.bind (run row27758Orientation.signs 3 0x534140316194)) = box27758_8_gram90_run0 := by decide +kernel

private theorem box27758_8_gram90_run : box27758_8_gram89_left.bind (run row27758Orientation.signs 3 0x534140316194) = box27758_8_gram90_run0 :=
  box27758_8_gram90_run0_eq

private def box27758_8_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram90_run0 0 0 1 9 (148802716686863) false).map Grid.toRows)
private def box27758_8_gram90_left : Option (Grid 12) := box27758_8_gram90_leftRows.map Grid.ofRows
private theorem box27758_8_gram90_left_eq : splitChild? row27758Orientation.signs box27758_8_gram90_run0 0 0 1 9 (148802716686863) false = box27758_8_gram90_left := by decide +kernel

private def box27758_8_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram90_run0 0 0 1 9 (148802716686863) true).map Grid.toRows)
private def box27758_8_gram90_right : Option (Grid 12) := box27758_8_gram90_rightRows.map Grid.ofRows
private theorem box27758_8_gram90_right_eq : splitChild? row27758Orientation.signs box27758_8_gram90_run0 0 0 1 9 (148802716686863) true = box27758_8_gram90_right := by decide +kernel

private def box27758_8_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram90_left.bind (run row27758Orientation.signs 25 0xa840a061a165a06265416094618485936593849353414031439686946394849380434396a495639481934391509195419031))).map Grid.toRows)
private def box27758_8_gram91_run0 : Option (Grid 12) := box27758_8_gram91_run0Rows.map Grid.ofRows
private theorem box27758_8_gram91_run0_eq : (box27758_8_gram90_left.bind (run row27758Orientation.signs 25 0xa840a061a165a06265416094618485936593849353414031439686946394849380434396a495639481934391509195419031)) = box27758_8_gram91_run0 := by decide +kernel

private theorem box27758_8_gram91_run : box27758_8_gram90_left.bind (run row27758Orientation.signs 25 0xa840a061a165a06265416094618485936593849353414031439686946394849380434396a495639481934391509195419031) = box27758_8_gram91_run0 :=
  box27758_8_gram91_run0_eq

private def box27758_8_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram91_run0 0 0 4 6 (-60408970854733) false).map Grid.toRows)
private def box27758_8_gram91_left : Option (Grid 12) := box27758_8_gram91_leftRows.map Grid.ofRows
private theorem box27758_8_gram91_left_eq : splitChild? row27758Orientation.signs box27758_8_gram91_run0 0 0 4 6 (-60408970854733) false = box27758_8_gram91_left := by decide +kernel

private def box27758_8_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram91_run0 0 0 4 6 (-60408970854733) true).map Grid.toRows)
private def box27758_8_gram91_right : Option (Grid 12) := box27758_8_gram91_rightRows.map Grid.ofRows
private theorem box27758_8_gram91_right_eq : splitChild? row27758Orientation.signs box27758_8_gram91_run0 0 0 4 6 (-60408970854733) true = box27758_8_gram91_right := by decide +kernel

private def box27758_8_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram91_left.bind (run row27758Orientation.signs 21 0x80a5a085a064a0548053a4815081a861a84085a6a165a461a06186416541534160314396a16561946184))).map Grid.toRows)
private def box27758_8_gram92_run0 : Option (Grid 12) := box27758_8_gram92_run0Rows.map Grid.ofRows
private theorem box27758_8_gram92_run0_eq : (box27758_8_gram91_left.bind (run row27758Orientation.signs 21 0x80a5a085a064a0548053a4815081a861a84085a6a165a461a06186416541534160314396a16561946184)) = box27758_8_gram92_run0 := by decide +kernel

private theorem box27758_8_gram92_run : box27758_8_gram91_left.bind (run row27758Orientation.signs 21 0x80a5a085a064a0548053a4815081a861a84085a6a165a461a06186416541534160314396a16561946184) = box27758_8_gram92_run0 :=
  box27758_8_gram92_run0_eq

def box27758_8_gram92 : Tree 12 := .close 21 0x80a5a085a064a0548053a4815081a861a84085a6a165a461a06186416541534160314396a16561946184
private theorem box27758_8_gram92_checked : box27758_8_gram92.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram91_left = true :=
  Tree.checkToFrom_close_eq box27758_8_gram92_run (by decide +kernel)

private def box27758_8_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram91_right.bind (run row27758Orientation.signs 9 0x549395835341539885a64396869463946541))).map Grid.toRows)
private def box27758_8_gram93_run0 : Option (Grid 12) := box27758_8_gram93_run0Rows.map Grid.ofRows
private theorem box27758_8_gram93_run0_eq : (box27758_8_gram91_right.bind (run row27758Orientation.signs 9 0x549395835341539885a64396869463946541)) = box27758_8_gram93_run0 := by decide +kernel

private theorem box27758_8_gram93_run : box27758_8_gram91_right.bind (run row27758Orientation.signs 9 0x549395835341539885a64396869463946541) = box27758_8_gram93_run0 :=
  box27758_8_gram93_run0_eq

def box27758_8_gram93 : Tree 12 := .close 9 0x549395835341539885a64396869463946541
private theorem box27758_8_gram93_checked : box27758_8_gram93.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram91_right = true :=
  Tree.checkToFrom_close_eq box27758_8_gram93_run (by decide +kernel)

def box27758_8_gram91 : Tree 12 := .split 25 0xa840a061a165a06265416094618485936593849353414031439686946394849380434396a495639481934391509195419031 4 6 (-60408970854733) box27758_8_gram92 box27758_8_gram93
private theorem box27758_8_gram91_checked : box27758_8_gram91.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram90_left = true :=
  Tree.checkToFrom_split_eq box27758_8_gram91_run box27758_8_gram91_left_eq box27758_8_gram91_right_eq box27758_8_gram92_checked box27758_8_gram93_checked

private def box27758_8_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram90_right.bind (run row27758Orientation.signs 32 0xa0656084504360a2a082a06282a1a2814081a2618261a061a8418641654153418031216043968296a495a16563946194609461846593849381938643654380436043439195419031))).map Grid.toRows)
private def box27758_8_gram94_run0 : Option (Grid 12) := box27758_8_gram94_run0Rows.map Grid.ofRows
private theorem box27758_8_gram94_run0_eq : (box27758_8_gram90_right.bind (run row27758Orientation.signs 32 0xa0656084504360a2a082a06282a1a2814081a2618261a061a8418641654153418031216043968296a495a16563946194609461846593849381938643654380436043439195419031)) = box27758_8_gram94_run0 := by decide +kernel

private def box27758_8_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram94_run0.bind (run row27758Orientation.signs 4 0xa0656084504360a2))).map Grid.toRows)
private def box27758_8_gram94_run32 : Option (Grid 12) := box27758_8_gram94_run32Rows.map Grid.ofRows
private theorem box27758_8_gram94_run32_eq : (box27758_8_gram94_run0.bind (run row27758Orientation.signs 4 0xa0656084504360a2)) = box27758_8_gram94_run32 := by decide +kernel

private theorem box27758_8_gram94_run : box27758_8_gram90_right.bind (run row27758Orientation.signs 36 0xa0656084504360a2a082a06282a1a2814081a2618261a061a8418641654153418031216043968296a495a16563946194609461846593849381938643654380436043439195419031) = box27758_8_gram94_run32 :=
  run_from_eq row27758Orientation.signs 32 4 0xa0656084504360a2a082a06282a1a2814081a2618261a061a8418641654153418031216043968296a495a16563946194609461846593849381938643654380436043439195419031 box27758_8_gram94_run0_eq (box27758_8_gram94_run32_eq)

def box27758_8_gram94 : Tree 12 := .close 36 0xa0656084504360a2a082a06282a1a2814081a2618261a061a8418641654153418031216043968296a495a16563946194609461846593849381938643654380436043439195419031
private theorem box27758_8_gram94_checked : box27758_8_gram94.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram90_right = true :=
  Tree.checkToFrom_close_eq box27758_8_gram94_run (by decide +kernel)

def box27758_8_gram90 : Tree 12 := .split 3 0x534140316194 1 9 (148802716686863) box27758_8_gram91 box27758_8_gram94
private theorem box27758_8_gram90_checked : box27758_8_gram90.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram89_left = true :=
  Tree.checkToFrom_split_eq box27758_8_gram90_run box27758_8_gram90_left_eq box27758_8_gram90_right_eq box27758_8_gram91_checked box27758_8_gram94_checked

private def box27758_8_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram89_right.bind (run row27758Orientation.signs 2 0x94314396))).map Grid.toRows)
private def box27758_8_gram95_run0 : Option (Grid 12) := box27758_8_gram95_run0Rows.map Grid.ofRows
private theorem box27758_8_gram95_run0_eq : (box27758_8_gram89_right.bind (run row27758Orientation.signs 2 0x94314396)) = box27758_8_gram95_run0 := by decide +kernel

private theorem box27758_8_gram95_run : box27758_8_gram89_right.bind (run row27758Orientation.signs 2 0x94314396) = box27758_8_gram95_run0 :=
  box27758_8_gram95_run0_eq

def box27758_8_gram95 : Tree 12 := .close 2 0x94314396
private theorem box27758_8_gram95_checked : box27758_8_gram95.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram89_right = true :=
  Tree.checkToFrom_close_eq box27758_8_gram95_run (by decide +kernel)

def box27758_8_gram89 : Tree 12 := .split 1 0x4391 4 6 (-49124060435796) box27758_8_gram90 box27758_8_gram95
private theorem box27758_8_gram89_checked : box27758_8_gram89.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram88_left = true :=
  Tree.checkToFrom_split_eq box27758_8_gram89_run box27758_8_gram89_left_eq box27758_8_gram89_right_eq box27758_8_gram90_checked box27758_8_gram95_checked

private def box27758_8_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram88_right.bind (run row27758Orientation.signs 3 0x419391434391))).map Grid.toRows)
private def box27758_8_gram96_run0 : Option (Grid 12) := box27758_8_gram96_run0Rows.map Grid.ofRows
private theorem box27758_8_gram96_run0_eq : (box27758_8_gram88_right.bind (run row27758Orientation.signs 3 0x419391434391)) = box27758_8_gram96_run0 := by decide +kernel

private theorem box27758_8_gram96_run : box27758_8_gram88_right.bind (run row27758Orientation.signs 3 0x419391434391) = box27758_8_gram96_run0 :=
  box27758_8_gram96_run0_eq

def box27758_8_gram96 : Tree 12 := .close 3 0x419391434391
private theorem box27758_8_gram96_checked : box27758_8_gram96.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram88_right = true :=
  Tree.checkToFrom_close_eq box27758_8_gram96_run (by decide +kernel)

def box27758_8_gram88 : Tree 12 := .split 1 0x4396 1 9 (168239413224878) box27758_8_gram89 box27758_8_gram96
private theorem box27758_8_gram88_checked : box27758_8_gram88.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram64_right = true :=
  Tree.checkToFrom_split_eq box27758_8_gram88_run box27758_8_gram88_left_eq box27758_8_gram88_right_eq box27758_8_gram89_checked box27758_8_gram96_checked

def box27758_8_gram64 : Tree 12 := .split 0 0x0 4 6 (-71693881273669) box27758_8_gram65 box27758_8_gram88
theorem box27758_8_gram64_checked : box27758_8_gram64.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram28_right = true :=
  Tree.checkToFrom_split_eq box27758_8_gram64_run box27758_8_gram64_left_eq box27758_8_gram64_right_eq box27758_8_gram65_checked box27758_8_gram88_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
