module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box13.Bounds

/-! # Gram checks for row 27929 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27929_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram0_right.bind (run row27929Orientation.signs 11 0x70323210213032102130321021303210213075633271))).map Grid.toRows)
private def box27929_13_gram58_run0 : Option (Grid 12) := box27929_13_gram58_run0Rows.map Grid.ofRows
private theorem box27929_13_gram58_run0_eq : (box27929_13_gram0_right.bind (run row27929Orientation.signs 11 0x70323210213032102130321021303210213075633271)) = box27929_13_gram58_run0 := by decide +kernel

private theorem box27929_13_gram58_run : box27929_13_gram0_right.bind (run row27929Orientation.signs 11 0x70323210213032102130321021303210213075633271) = box27929_13_gram58_run0 :=
  box27929_13_gram58_run0_eq

private def box27929_13_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram58_run0 0 0 0 7 (108047668871674) false).map Grid.toRows)
private def box27929_13_gram58_left : Option (Grid 12) := box27929_13_gram58_leftRows.map Grid.ofRows
private theorem box27929_13_gram58_left_eq : splitChild? row27929Orientation.signs box27929_13_gram58_run0 0 0 0 7 (108047668871674) false = box27929_13_gram58_left := by decide +kernel

private def box27929_13_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram58_run0 0 0 0 7 (108047668871674) true).map Grid.toRows)
private def box27929_13_gram58_right : Option (Grid 12) := box27929_13_gram58_rightRows.map Grid.ofRows
private theorem box27929_13_gram58_right_eq : splitChild? row27929Orientation.signs box27929_13_gram58_run0 0 0 0 7 (108047668871674) true = box27929_13_gram58_right := by decide +kernel

private def box27929_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram58_left.bind (run row27929Orientation.signs 32 0x10b550737392b15252315321b1502130321032975097b287b087957675b352b3829397838273907380737392b13280327032b051762153213270213032103297b387b287b17575b352b382939783827371637392b132613270323270213073203210b38797839283827370325321327021307320321070323270213050735263703232707320))).map Grid.toRows)
private def box27929_13_gram59_run0 : Option (Grid 12) := box27929_13_gram59_run0Rows.map Grid.ofRows
private theorem box27929_13_gram59_run0_eq : (box27929_13_gram58_left.bind (run row27929Orientation.signs 32 0x10b550737392b15252315321b1502130321032975097b287b087957675b352b3829397838273907380737392b13280327032b051762153213270213032103297b387b287b17575b352b382939783827371637392b132613270323270213073203210b38797839283827370325321327021307320321070323270213050735263703232707320)) = box27929_13_gram59_run0 := by decide +kernel

private def box27929_13_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram59_run0.bind (run row27929Orientation.signs 32 0x10b550737392b15252315321b1502130321032975097b287b087957675b352b3829397838273907380737392b13280327032b051762153213270213032103297b387b287b175))).map Grid.toRows)
private def box27929_13_gram59_run32 : Option (Grid 12) := box27929_13_gram59_run32Rows.map Grid.ofRows
private theorem box27929_13_gram59_run32_eq : (box27929_13_gram59_run0.bind (run row27929Orientation.signs 32 0x10b550737392b15252315321b1502130321032975097b287b087957675b352b3829397838273907380737392b13280327032b051762153213270213032103297b387b287b175)) = box27929_13_gram59_run32 := by decide +kernel

private def box27929_13_gram59_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram59_run32.bind (run row27929Orientation.signs 3 0x10b550737392))).map Grid.toRows)
private def box27929_13_gram59_run64 : Option (Grid 12) := box27929_13_gram59_run64Rows.map Grid.ofRows
private theorem box27929_13_gram59_run64_eq : (box27929_13_gram59_run32.bind (run row27929Orientation.signs 3 0x10b550737392)) = box27929_13_gram59_run64 := by decide +kernel

private theorem box27929_13_gram59_run : box27929_13_gram58_left.bind (run row27929Orientation.signs 67 0x10b550737392b15252315321b1502130321032975097b287b087957675b352b3829397838273907380737392b13280327032b051762153213270213032103297b387b287b17575b352b382939783827371637392b132613270323270213073203210b38797839283827370325321327021307320321070323270213050735263703232707320) = box27929_13_gram59_run64 :=
  run_from_eq row27929Orientation.signs 32 35 0x10b550737392b15252315321b1502130321032975097b287b087957675b352b3829397838273907380737392b13280327032b051762153213270213032103297b387b287b17575b352b382939783827371637392b132613270323270213073203210b38797839283827370325321327021307320321070323270213050735263703232707320 box27929_13_gram59_run0_eq (run_from_eq row27929Orientation.signs 32 3 0x10b550737392b15252315321b1502130321032975097b287b087957675b352b3829397838273907380737392b13280327032b051762153213270213032103297b387b287b175 box27929_13_gram59_run32_eq (box27929_13_gram59_run64_eq))

def box27929_13_gram59 : Tree 12 := .close 67 0x10b550737392b15252315321b1502130321032975097b287b087957675b352b3829397838273907380737392b13280327032b051762153213270213032103297b387b287b17575b352b382939783827371637392b132613270323270213073203210b38797839283827370325321327021307320321070323270213050735263703232707320
private theorem box27929_13_gram59_checked : box27929_13_gram59.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram58_left = true :=
  Tree.checkToFrom_close_eq box27929_13_gram59_run (by decide +kernel)

private theorem box27929_13_gram60_run : box27929_13_gram58_right.bind (run row27929Orientation.signs 0 0x0) = box27929_13_gram58_right :=
  run_from_zero row27929Orientation.signs 0 box27929_13_gram58_right

private def box27929_13_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram58_right 0 0 3 7 (159922306203650) false).map Grid.toRows)
private def box27929_13_gram60_left : Option (Grid 12) := box27929_13_gram60_leftRows.map Grid.ofRows
private theorem box27929_13_gram60_left_eq : splitChild? row27929Orientation.signs box27929_13_gram58_right 0 0 3 7 (159922306203650) false = box27929_13_gram60_left := by decide +kernel

private def box27929_13_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram58_right 0 0 3 7 (159922306203650) true).map Grid.toRows)
private def box27929_13_gram60_right : Option (Grid 12) := box27929_13_gram60_rightRows.map Grid.ofRows
private theorem box27929_13_gram60_right_eq : splitChild? row27929Orientation.signs box27929_13_gram58_right 0 0 3 7 (159922306203650) true = box27929_13_gram60_right := by decide +kernel

private def box27929_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram60_left.bind (run row27929Orientation.signs 3 0x75b3b3879783))).map Grid.toRows)
private def box27929_13_gram61_run0 : Option (Grid 12) := box27929_13_gram61_run0Rows.map Grid.ofRows
private theorem box27929_13_gram61_run0_eq : (box27929_13_gram60_left.bind (run row27929Orientation.signs 3 0x75b3b3879783)) = box27929_13_gram61_run0 := by decide +kernel

private theorem box27929_13_gram61_run : box27929_13_gram60_left.bind (run row27929Orientation.signs 3 0x75b3b3879783) = box27929_13_gram61_run0 :=
  box27929_13_gram61_run0_eq

private def box27929_13_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram61_run0 0 0 0 7 (129007373178401) false).map Grid.toRows)
private def box27929_13_gram61_left : Option (Grid 12) := box27929_13_gram61_leftRows.map Grid.ofRows
private theorem box27929_13_gram61_left_eq : splitChild? row27929Orientation.signs box27929_13_gram61_run0 0 0 0 7 (129007373178401) false = box27929_13_gram61_left := by decide +kernel

private def box27929_13_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram61_run0 0 0 0 7 (129007373178401) true).map Grid.toRows)
private def box27929_13_gram61_right : Option (Grid 12) := box27929_13_gram61_rightRows.map Grid.ofRows
private theorem box27929_13_gram61_right_eq : splitChild? row27929Orientation.signs box27929_13_gram61_run0 0 0 0 7 (129007373178401) true = box27929_13_gram61_right := by decide +kernel

private def box27929_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram61_left.bind (run row27929Orientation.signs 3 0x321021303270))).map Grid.toRows)
private def box27929_13_gram62_run0 : Option (Grid 12) := box27929_13_gram62_run0Rows.map Grid.ofRows
private theorem box27929_13_gram62_run0_eq : (box27929_13_gram61_left.bind (run row27929Orientation.signs 3 0x321021303270)) = box27929_13_gram62_run0 := by decide +kernel

private theorem box27929_13_gram62_run : box27929_13_gram61_left.bind (run row27929Orientation.signs 3 0x321021303270) = box27929_13_gram62_run0 :=
  box27929_13_gram62_run0_eq

private def box27929_13_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram62_run0 0 0 3 7 (140472888245120) false).map Grid.toRows)
private def box27929_13_gram62_left : Option (Grid 12) := box27929_13_gram62_leftRows.map Grid.ofRows
private theorem box27929_13_gram62_left_eq : splitChild? row27929Orientation.signs box27929_13_gram62_run0 0 0 3 7 (140472888245120) false = box27929_13_gram62_left := by decide +kernel

private def box27929_13_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram62_run0 0 0 3 7 (140472888245120) true).map Grid.toRows)
private def box27929_13_gram62_right : Option (Grid 12) := box27929_13_gram62_rightRows.map Grid.ofRows
private theorem box27929_13_gram62_right_eq : splitChild? row27929Orientation.signs box27929_13_gram62_run0 0 0 3 7 (140472888245120) true = box27929_13_gram62_right := by decide +kernel

private def box27929_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram62_left.bind (run row27929Orientation.signs 9 0x913090739072916291802130329797838073))).map Grid.toRows)
private def box27929_13_gram63_run0 : Option (Grid 12) := box27929_13_gram63_run0Rows.map Grid.ofRows
private theorem box27929_13_gram63_run0_eq : (box27929_13_gram62_left.bind (run row27929Orientation.signs 9 0x913090739072916291802130329797838073)) = box27929_13_gram63_run0 := by decide +kernel

private theorem box27929_13_gram63_run : box27929_13_gram62_left.bind (run row27929Orientation.signs 9 0x913090739072916291802130329797838073) = box27929_13_gram63_run0 :=
  box27929_13_gram63_run0_eq

def box27929_13_gram63 : Tree 12 := .close 9 0x913090739072916291802130329797838073
private theorem box27929_13_gram63_checked : box27929_13_gram63.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram62_left = true :=
  Tree.checkToFrom_close_eq box27929_13_gram63_run (by decide +kernel)

private def box27929_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram62_right.bind (run row27929Orientation.signs 6 0x53b7b38775b3537175317130))).map Grid.toRows)
private def box27929_13_gram64_run0 : Option (Grid 12) := box27929_13_gram64_run0Rows.map Grid.ofRows
private theorem box27929_13_gram64_run0_eq : (box27929_13_gram62_right.bind (run row27929Orientation.signs 6 0x53b7b38775b3537175317130)) = box27929_13_gram64_run0 := by decide +kernel

private theorem box27929_13_gram64_run : box27929_13_gram62_right.bind (run row27929Orientation.signs 6 0x53b7b38775b3537175317130) = box27929_13_gram64_run0 :=
  box27929_13_gram64_run0_eq

def box27929_13_gram64 : Tree 12 := .close 6 0x53b7b38775b3537175317130
private theorem box27929_13_gram64_checked : box27929_13_gram64.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram62_right = true :=
  Tree.checkToFrom_close_eq box27929_13_gram64_run (by decide +kernel)

def box27929_13_gram62 : Tree 12 := .split 3 0x321021303270 3 7 (140472888245120) box27929_13_gram63 box27929_13_gram64
private theorem box27929_13_gram62_checked : box27929_13_gram62.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram61_left = true :=
  Tree.checkToFrom_split_eq box27929_13_gram62_run box27929_13_gram62_left_eq box27929_13_gram62_right_eq box27929_13_gram63_checked box27929_13_gram64_checked

private def box27929_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram61_right.bind (run row27929Orientation.signs 2 0x70939072))).map Grid.toRows)
private def box27929_13_gram65_run0 : Option (Grid 12) := box27929_13_gram65_run0Rows.map Grid.ofRows
private theorem box27929_13_gram65_run0_eq : (box27929_13_gram61_right.bind (run row27929Orientation.signs 2 0x70939072)) = box27929_13_gram65_run0 := by decide +kernel

private theorem box27929_13_gram65_run : box27929_13_gram61_right.bind (run row27929Orientation.signs 2 0x70939072) = box27929_13_gram65_run0 :=
  box27929_13_gram65_run0_eq

def box27929_13_gram65 : Tree 12 := .close 2 0x70939072
private theorem box27929_13_gram65_checked : box27929_13_gram65.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram61_right = true :=
  Tree.checkToFrom_close_eq box27929_13_gram65_run (by decide +kernel)

def box27929_13_gram61 : Tree 12 := .split 3 0x75b3b3879783 0 7 (129007373178401) box27929_13_gram62 box27929_13_gram65
private theorem box27929_13_gram61_checked : box27929_13_gram61.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram60_left = true :=
  Tree.checkToFrom_split_eq box27929_13_gram61_run box27929_13_gram61_left_eq box27929_13_gram61_right_eq box27929_13_gram62_checked box27929_13_gram65_checked

private def box27929_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram60_right.bind (run row27929Orientation.signs 1 0x7631))).map Grid.toRows)
private def box27929_13_gram66_run0 : Option (Grid 12) := box27929_13_gram66_run0Rows.map Grid.ofRows
private theorem box27929_13_gram66_run0_eq : (box27929_13_gram60_right.bind (run row27929Orientation.signs 1 0x7631)) = box27929_13_gram66_run0 := by decide +kernel

private theorem box27929_13_gram66_run : box27929_13_gram60_right.bind (run row27929Orientation.signs 1 0x7631) = box27929_13_gram66_run0 :=
  box27929_13_gram66_run0_eq

def box27929_13_gram66 : Tree 12 := .close 1 0x7631
private theorem box27929_13_gram66_checked : box27929_13_gram66.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram60_right = true :=
  Tree.checkToFrom_close_eq box27929_13_gram66_run (by decide +kernel)

def box27929_13_gram60 : Tree 12 := .split 0 0x0 3 7 (159922306203650) box27929_13_gram61 box27929_13_gram66
private theorem box27929_13_gram60_checked : box27929_13_gram60.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram58_right = true :=
  Tree.checkToFrom_split_eq box27929_13_gram60_run box27929_13_gram60_left_eq box27929_13_gram60_right_eq box27929_13_gram61_checked box27929_13_gram66_checked

def box27929_13_gram58 : Tree 12 := .split 11 0x70323210213032102130321021303210213075633271 0 7 (108047668871674) box27929_13_gram59 box27929_13_gram60
theorem box27929_13_gram58_checked : box27929_13_gram58.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27929_13_gram58_run box27929_13_gram58_left_eq box27929_13_gram58_right_eq box27929_13_gram59_checked box27929_13_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
