module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box05.Bounds

/-! # Gram checks for row 21110 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21110_5_gram5_run : box21110_5_gram4_left.bind (run row21110Orientation.signs 0 0x0) = box21110_5_gram4_left :=
  run_from_zero row21110Orientation.signs 0 box21110_5_gram4_left

private def box21110_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_5_gram4_left 0 0 1 2 (80429427483155) false).map Grid.toRows)
private def box21110_5_gram5_left : Option (Grid 12) := box21110_5_gram5_leftRows.map Grid.ofRows
private theorem box21110_5_gram5_left_eq : splitChild? row21110Orientation.signs box21110_5_gram4_left 0 0 1 2 (80429427483155) false = box21110_5_gram5_left := by decide +kernel

private def box21110_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_5_gram4_left 0 0 1 2 (80429427483155) true).map Grid.toRows)
private def box21110_5_gram5_right : Option (Grid 12) := box21110_5_gram5_rightRows.map Grid.ofRows
private theorem box21110_5_gram5_right_eq : splitChild? row21110Orientation.signs box21110_5_gram4_left 0 0 1 2 (80429427483155) true = box21110_5_gram5_right := by decide +kernel

private def box21110_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram5_left.bind (run row21110Orientation.signs 16 0x6543634060525321541021535321502132102153654354103210215353215021))).map Grid.toRows)
private def box21110_5_gram6_run0 : Option (Grid 12) := box21110_5_gram6_run0Rows.map Grid.ofRows
private theorem box21110_5_gram6_run0_eq : (box21110_5_gram5_left.bind (run row21110Orientation.signs 16 0x6543634060525321541021535321502132102153654354103210215353215021)) = box21110_5_gram6_run0 := by decide +kernel

private theorem box21110_5_gram6_run : box21110_5_gram5_left.bind (run row21110Orientation.signs 16 0x6543634060525321541021535321502132102153654354103210215353215021) = box21110_5_gram6_run0 :=
  box21110_5_gram6_run0_eq

private def box21110_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_5_gram6_run0 0 0 0 7 (146165273538172) false).map Grid.toRows)
private def box21110_5_gram6_left : Option (Grid 12) := box21110_5_gram6_leftRows.map Grid.ofRows
private theorem box21110_5_gram6_left_eq : splitChild? row21110Orientation.signs box21110_5_gram6_run0 0 0 0 7 (146165273538172) false = box21110_5_gram6_left := by decide +kernel

private def box21110_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_5_gram6_run0 0 0 0 7 (146165273538172) true).map Grid.toRows)
private def box21110_5_gram6_right : Option (Grid 12) := box21110_5_gram6_rightRows.map Grid.ofRows
private theorem box21110_5_gram6_right_eq : splitChild? row21110Orientation.signs box21110_5_gram6_run0 0 0 0 7 (146165273538172) true = box21110_5_gram6_right := by decide +kernel

private def box21110_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram6_left.bind (run row21110Orientation.signs 32 0x9043907292619370927096409140614090767364927360727341769074909640907660529640907692536543904176219640634061407194915490549573745360527351745075207120))).map Grid.toRows)
private def box21110_5_gram7_run0 : Option (Grid 12) := box21110_5_gram7_run0Rows.map Grid.ofRows
private theorem box21110_5_gram7_run0_eq : (box21110_5_gram6_left.bind (run row21110Orientation.signs 32 0x9043907292619370927096409140614090767364927360727341769074909640907660529640907692536543904176219640634061407194915490549573745360527351745075207120)) = box21110_5_gram7_run0 := by decide +kernel

private def box21110_5_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram7_run0.bind (run row21110Orientation.signs 5 0x90439072926193709270))).map Grid.toRows)
private def box21110_5_gram7_run32 : Option (Grid 12) := box21110_5_gram7_run32Rows.map Grid.ofRows
private theorem box21110_5_gram7_run32_eq : (box21110_5_gram7_run0.bind (run row21110Orientation.signs 5 0x90439072926193709270)) = box21110_5_gram7_run32 := by decide +kernel

private theorem box21110_5_gram7_run : box21110_5_gram6_left.bind (run row21110Orientation.signs 37 0x9043907292619370927096409140614090767364927360727341769074909640907660529640907692536543904176219640634061407194915490549573745360527351745075207120) = box21110_5_gram7_run32 :=
  run_from_eq row21110Orientation.signs 32 5 0x9043907292619370927096409140614090767364927360727341769074909640907660529640907692536543904176219640634061407194915490549573745360527351745075207120 box21110_5_gram7_run0_eq (box21110_5_gram7_run32_eq)

def box21110_5_gram7 : Tree 12 := .close 37 0x9043907292619370927096409140614090767364927360727341769074909640907660529640907692536543904176219640634061407194915490549573745360527351745075207120
private theorem box21110_5_gram7_checked : box21110_5_gram7.checkToFrom row21110Orientation.signs (fun _ => false) box21110_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box21110_5_gram7_run (by decide +kernel)

private theorem box21110_5_gram8_run : box21110_5_gram6_right.bind (run row21110Orientation.signs 0 0x0) = box21110_5_gram6_right :=
  run_from_zero row21110Orientation.signs 0 box21110_5_gram6_right

private def box21110_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_5_gram6_right 0 0 1 2 (64924828166664) false).map Grid.toRows)
private def box21110_5_gram8_left : Option (Grid 12) := box21110_5_gram8_leftRows.map Grid.ofRows
private theorem box21110_5_gram8_left_eq : splitChild? row21110Orientation.signs box21110_5_gram6_right 0 0 1 2 (64924828166664) false = box21110_5_gram8_left := by decide +kernel

private def box21110_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_5_gram6_right 0 0 1 2 (64924828166664) true).map Grid.toRows)
private def box21110_5_gram8_right : Option (Grid 12) := box21110_5_gram8_rightRows.map Grid.ofRows
private theorem box21110_5_gram8_right_eq : splitChild? row21110Orientation.signs box21110_5_gram6_right 0 0 1 2 (64924828166664) true = box21110_5_gram8_right := by decide +kernel

private def box21110_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram8_left.bind (run row21110Orientation.signs 5 0x50212150502121303251))).map Grid.toRows)
private def box21110_5_gram9_run0 : Option (Grid 12) := box21110_5_gram9_run0Rows.map Grid.ofRows
private theorem box21110_5_gram9_run0_eq : (box21110_5_gram8_left.bind (run row21110Orientation.signs 5 0x50212150502121303251)) = box21110_5_gram9_run0 := by decide +kernel

private theorem box21110_5_gram9_run : box21110_5_gram8_left.bind (run row21110Orientation.signs 5 0x50212150502121303251) = box21110_5_gram9_run0 :=
  box21110_5_gram9_run0_eq

def box21110_5_gram9 : Tree 12 := .close 5 0x50212150502121303251
private theorem box21110_5_gram9_checked : box21110_5_gram9.checkToFrom row21110Orientation.signs (fun _ => false) box21110_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box21110_5_gram9_run (by decide +kernel)

private def box21110_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram8_right.bind (run row21110Orientation.signs 32 0x85a4a054845380436052a490907685a484536543762185a4a0548453a490964063406140907685a4a05484536052a4909640907685a4a05465437621a49063406140a0546052a490a0546543a490a35096406340a2409076a854a0546052a49096409076a0546543a05176219640634061409076a4956052964295329041964095405410a1549154905495739273845392536543853275328271423176217321532150219240712042103210))).map Grid.toRows)
private def box21110_5_gram10_run0 : Option (Grid 12) := box21110_5_gram10_run0Rows.map Grid.ofRows
private theorem box21110_5_gram10_run0_eq : (box21110_5_gram8_right.bind (run row21110Orientation.signs 32 0x85a4a054845380436052a490907685a484536543762185a4a0548453a490964063406140907685a4a05484536052a4909640907685a4a05465437621a49063406140a0546052a490a0546543a490a35096406340a2409076a854a0546052a49096409076a0546543a05176219640634061409076a4956052964295329041964095405410a1549154905495739273845392536543853275328271423176217321532150219240712042103210)) = box21110_5_gram10_run0 := by decide +kernel

private def box21110_5_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram10_run0.bind (run row21110Orientation.signs 32 0x85a4a054845380436052a490907685a484536543762185a4a0548453a490964063406140907685a4a05484536052a4909640907685a4a05465437621a49063406140a0546052a490a0546543a490a35096406340a2409076a854a0546052a49096409076a0546543a0517621))).map Grid.toRows)
private def box21110_5_gram10_run32 : Option (Grid 12) := box21110_5_gram10_run32Rows.map Grid.ofRows
private theorem box21110_5_gram10_run32_eq : (box21110_5_gram10_run0.bind (run row21110Orientation.signs 32 0x85a4a054845380436052a490907685a484536543762185a4a0548453a490964063406140907685a4a05484536052a4909640907685a4a05465437621a49063406140a0546052a490a0546543a490a35096406340a2409076a854a0546052a49096409076a0546543a0517621)) = box21110_5_gram10_run32 := by decide +kernel

private def box21110_5_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram10_run32.bind (run row21110Orientation.signs 22 0x85a4a054845380436052a490907685a484536543762185a4a0548453a490964063406140907685a4a0548453))).map Grid.toRows)
private def box21110_5_gram10_run64 : Option (Grid 12) := box21110_5_gram10_run64Rows.map Grid.ofRows
private theorem box21110_5_gram10_run64_eq : (box21110_5_gram10_run32.bind (run row21110Orientation.signs 22 0x85a4a054845380436052a490907685a484536543762185a4a0548453a490964063406140907685a4a0548453)) = box21110_5_gram10_run64 := by decide +kernel

private theorem box21110_5_gram10_run : box21110_5_gram8_right.bind (run row21110Orientation.signs 86 0x85a4a054845380436052a490907685a484536543762185a4a0548453a490964063406140907685a4a05484536052a4909640907685a4a05465437621a49063406140a0546052a490a0546543a490a35096406340a2409076a854a0546052a49096409076a0546543a05176219640634061409076a4956052964295329041964095405410a1549154905495739273845392536543853275328271423176217321532150219240712042103210) = box21110_5_gram10_run64 :=
  run_from_eq row21110Orientation.signs 32 54 0x85a4a054845380436052a490907685a484536543762185a4a0548453a490964063406140907685a4a05484536052a4909640907685a4a05465437621a49063406140a0546052a490a0546543a490a35096406340a2409076a854a0546052a49096409076a0546543a05176219640634061409076a4956052964295329041964095405410a1549154905495739273845392536543853275328271423176217321532150219240712042103210 box21110_5_gram10_run0_eq (run_from_eq row21110Orientation.signs 32 22 0x85a4a054845380436052a490907685a484536543762185a4a0548453a490964063406140907685a4a05484536052a4909640907685a4a05465437621a49063406140a0546052a490a0546543a490a35096406340a2409076a854a0546052a49096409076a0546543a0517621 box21110_5_gram10_run32_eq (box21110_5_gram10_run64_eq))

private def box21110_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_5_gram10_run64 0 0 0 7 (156138477711828) false).map Grid.toRows)
private def box21110_5_gram10_left : Option (Grid 12) := box21110_5_gram10_leftRows.map Grid.ofRows
private theorem box21110_5_gram10_left_eq : splitChild? row21110Orientation.signs box21110_5_gram10_run64 0 0 0 7 (156138477711828) false = box21110_5_gram10_left := by decide +kernel

private def box21110_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_5_gram10_run64 0 0 0 7 (156138477711828) true).map Grid.toRows)
private def box21110_5_gram10_right : Option (Grid 12) := box21110_5_gram10_rightRows.map Grid.ofRows
private theorem box21110_5_gram10_right_eq : splitChild? row21110Orientation.signs box21110_5_gram10_run64 0 0 0 7 (156138477711828) true = box21110_5_gram10_right := by decide +kernel

private def box21110_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram10_left.bind (run row21110Orientation.signs 9 0xa8b6a690a840964086409076607286717690))).map Grid.toRows)
private def box21110_5_gram11_run0 : Option (Grid 12) := box21110_5_gram11_run0Rows.map Grid.ofRows
private theorem box21110_5_gram11_run0_eq : (box21110_5_gram10_left.bind (run row21110Orientation.signs 9 0xa8b6a690a840964086409076607286717690)) = box21110_5_gram11_run0 := by decide +kernel

private theorem box21110_5_gram11_run : box21110_5_gram10_left.bind (run row21110Orientation.signs 9 0xa8b6a690a840964086409076607286717690) = box21110_5_gram11_run0 :=
  box21110_5_gram11_run0_eq

def box21110_5_gram11 : Tree 12 := .close 9 0xa8b6a690a840964086409076607286717690
private theorem box21110_5_gram11_checked : box21110_5_gram11.checkToFrom row21110Orientation.signs (fun _ => false) box21110_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box21110_5_gram11_run (by decide +kernel)

private def box21110_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram10_right.bind (run row21110Orientation.signs 32 0x63baa6b8a3b8b3a8a8b6a854a3548453b3a2a690a4909640864086baa6b8a8b6b2a6907685a4a854a354a254a0548453a25380436052a690a4909640864086ba907685a4a354a054845365438043853282717621a690a490a840a640634061407120))).map Grid.toRows)
private def box21110_5_gram12_run0 : Option (Grid 12) := box21110_5_gram12_run0Rows.map Grid.ofRows
private theorem box21110_5_gram12_run0_eq : (box21110_5_gram10_right.bind (run row21110Orientation.signs 32 0x63baa6b8a3b8b3a8a8b6a854a3548453b3a2a690a4909640864086baa6b8a8b6b2a6907685a4a854a354a254a0548453a25380436052a690a4909640864086ba907685a4a354a054845365438043853282717621a690a490a840a640634061407120)) = box21110_5_gram12_run0 := by decide +kernel

private def box21110_5_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram12_run0.bind (run row21110Orientation.signs 17 0x63baa6b8a3b8b3a8a8b6a854a3548453b3a2a690a4909640864086baa6b8a8b6b2a6))).map Grid.toRows)
private def box21110_5_gram12_run32 : Option (Grid 12) := box21110_5_gram12_run32Rows.map Grid.ofRows
private theorem box21110_5_gram12_run32_eq : (box21110_5_gram12_run0.bind (run row21110Orientation.signs 17 0x63baa6b8a3b8b3a8a8b6a854a3548453b3a2a690a4909640864086baa6b8a8b6b2a6)) = box21110_5_gram12_run32 := by decide +kernel

private theorem box21110_5_gram12_run : box21110_5_gram10_right.bind (run row21110Orientation.signs 49 0x63baa6b8a3b8b3a8a8b6a854a3548453b3a2a690a4909640864086baa6b8a8b6b2a6907685a4a854a354a254a0548453a25380436052a690a4909640864086ba907685a4a354a054845365438043853282717621a690a490a840a640634061407120) = box21110_5_gram12_run32 :=
  run_from_eq row21110Orientation.signs 32 17 0x63baa6b8a3b8b3a8a8b6a854a3548453b3a2a690a4909640864086baa6b8a8b6b2a6907685a4a854a354a254a0548453a25380436052a690a4909640864086ba907685a4a354a054845365438043853282717621a690a490a840a640634061407120 box21110_5_gram12_run0_eq (box21110_5_gram12_run32_eq)

def box21110_5_gram12 : Tree 12 := .close 49 0x63baa6b8a3b8b3a8a8b6a854a3548453b3a2a690a4909640864086baa6b8a8b6b2a6907685a4a854a354a254a0548453a25380436052a690a4909640864086ba907685a4a354a054845365438043853282717621a690a490a840a640634061407120
private theorem box21110_5_gram12_checked : box21110_5_gram12.checkToFrom row21110Orientation.signs (fun _ => false) box21110_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box21110_5_gram12_run (by decide +kernel)

def box21110_5_gram10 : Tree 12 := .split 86 0x85a4a054845380436052a490907685a484536543762185a4a0548453a490964063406140907685a4a05484536052a4909640907685a4a05465437621a49063406140a0546052a490a0546543a490a35096406340a2409076a854a0546052a49096409076a0546543a05176219640634061409076a4956052964295329041964095405410a1549154905495739273845392536543853275328271423176217321532150219240712042103210 0 7 (156138477711828) box21110_5_gram11 box21110_5_gram12
private theorem box21110_5_gram10_checked : box21110_5_gram10.checkToFrom row21110Orientation.signs (fun _ => false) box21110_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box21110_5_gram10_run box21110_5_gram10_left_eq box21110_5_gram10_right_eq box21110_5_gram11_checked box21110_5_gram12_checked

def box21110_5_gram8 : Tree 12 := .split 0 0x0 1 2 (64924828166664) box21110_5_gram9 box21110_5_gram10
private theorem box21110_5_gram8_checked : box21110_5_gram8.checkToFrom row21110Orientation.signs (fun _ => false) box21110_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box21110_5_gram8_run box21110_5_gram8_left_eq box21110_5_gram8_right_eq box21110_5_gram9_checked box21110_5_gram10_checked

def box21110_5_gram6 : Tree 12 := .split 16 0x6543634060525321541021535321502132102153654354103210215353215021 0 7 (146165273538172) box21110_5_gram7 box21110_5_gram8
private theorem box21110_5_gram6_checked : box21110_5_gram6.checkToFrom row21110Orientation.signs (fun _ => false) box21110_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box21110_5_gram6_run box21110_5_gram6_left_eq box21110_5_gram6_right_eq box21110_5_gram7_checked box21110_5_gram8_checked

private def box21110_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram5_right.bind (run row21110Orientation.signs 14 0x21305410321092737132732150212130712032102130321021303210))).map Grid.toRows)
private def box21110_5_gram13_run0 : Option (Grid 12) := box21110_5_gram13_run0Rows.map Grid.ofRows
private theorem box21110_5_gram13_run0_eq : (box21110_5_gram5_right.bind (run row21110Orientation.signs 14 0x21305410321092737132732150212130712032102130321021303210)) = box21110_5_gram13_run0 := by decide +kernel

private theorem box21110_5_gram13_run : box21110_5_gram5_right.bind (run row21110Orientation.signs 14 0x21305410321092737132732150212130712032102130321021303210) = box21110_5_gram13_run0 :=
  box21110_5_gram13_run0_eq

private def box21110_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_5_gram13_run0 0 0 0 7 (146165273538172) false).map Grid.toRows)
private def box21110_5_gram13_left : Option (Grid 12) := box21110_5_gram13_leftRows.map Grid.ofRows
private theorem box21110_5_gram13_left_eq : splitChild? row21110Orientation.signs box21110_5_gram13_run0 0 0 0 7 (146165273538172) false = box21110_5_gram13_left := by decide +kernel

private def box21110_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_5_gram13_run0 0 0 0 7 (146165273538172) true).map Grid.toRows)
private def box21110_5_gram13_right : Option (Grid 12) := box21110_5_gram13_rightRows.map Grid.ofRows
private theorem box21110_5_gram13_right_eq : splitChild? row21110Orientation.signs box21110_5_gram13_run0 0 0 0 7 (146165273538172) true = box21110_5_gram13_right := by decide +kernel

private def box21110_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram13_left.bind (run row21110Orientation.signs 13 0x9073904373909370934070949073745390727532537173217120))).map Grid.toRows)
private def box21110_5_gram14_run0 : Option (Grid 12) := box21110_5_gram14_run0Rows.map Grid.ofRows
private theorem box21110_5_gram14_run0_eq : (box21110_5_gram13_left.bind (run row21110Orientation.signs 13 0x9073904373909370934070949073745390727532537173217120)) = box21110_5_gram14_run0 := by decide +kernel

private theorem box21110_5_gram14_run : box21110_5_gram13_left.bind (run row21110Orientation.signs 13 0x9073904373909370934070949073745390727532537173217120) = box21110_5_gram14_run0 :=
  box21110_5_gram14_run0_eq

def box21110_5_gram14 : Tree 12 := .close 13 0x9073904373909370934070949073745390727532537173217120
private theorem box21110_5_gram14_checked : box21110_5_gram14.checkToFrom row21110Orientation.signs (fun _ => false) box21110_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box21110_5_gram14_run (by decide +kernel)

private def box21110_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram13_right.bind (run row21110Orientation.signs 1 0x6543))).map Grid.toRows)
private def box21110_5_gram15_run0 : Option (Grid 12) := box21110_5_gram15_run0Rows.map Grid.ofRows
private theorem box21110_5_gram15_run0_eq : (box21110_5_gram13_right.bind (run row21110Orientation.signs 1 0x6543)) = box21110_5_gram15_run0 := by decide +kernel

private theorem box21110_5_gram15_run : box21110_5_gram13_right.bind (run row21110Orientation.signs 1 0x6543) = box21110_5_gram15_run0 :=
  box21110_5_gram15_run0_eq

private def box21110_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_5_gram15_run0 0 0 1 2 (90662951699968) false).map Grid.toRows)
private def box21110_5_gram15_left : Option (Grid 12) := box21110_5_gram15_leftRows.map Grid.ofRows
private theorem box21110_5_gram15_left_eq : splitChild? row21110Orientation.signs box21110_5_gram15_run0 0 0 1 2 (90662951699968) false = box21110_5_gram15_left := by decide +kernel

private def box21110_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_5_gram15_run0 0 0 1 2 (90662951699968) true).map Grid.toRows)
private def box21110_5_gram15_right : Option (Grid 12) := box21110_5_gram15_rightRows.map Grid.ofRows
private theorem box21110_5_gram15_right_eq : splitChild? row21110Orientation.signs box21110_5_gram15_run0 0 0 1 2 (90662951699968) true = box21110_5_gram15_right := by decide +kernel

private def box21110_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram15_left.bind (run row21110Orientation.signs 32 0x86baa6b8a8b6a8548621a690a4909640864085406140a6b8a854a054845360529042853286718271a49086408540a0549273845365436052934290428532813280328271a0517621634061405410a495a1549573927365436352605265429342953275328132827154318231423165217321532150219240712042103210))).map Grid.toRows)
private def box21110_5_gram16_run0 : Option (Grid 12) := box21110_5_gram16_run0Rows.map Grid.ofRows
private theorem box21110_5_gram16_run0_eq : (box21110_5_gram15_left.bind (run row21110Orientation.signs 32 0x86baa6b8a8b6a8548621a690a4909640864085406140a6b8a854a054845360529042853286718271a49086408540a0549273845365436052934290428532813280328271a0517621634061405410a495a1549573927365436352605265429342953275328132827154318231423165217321532150219240712042103210)) = box21110_5_gram16_run0 := by decide +kernel

private def box21110_5_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram16_run0.bind (run row21110Orientation.signs 31 0x86baa6b8a8b6a8548621a690a4909640864085406140a6b8a854a054845360529042853286718271a49086408540a0549273845365436052934290428532))).map Grid.toRows)
private def box21110_5_gram16_run32 : Option (Grid 12) := box21110_5_gram16_run32Rows.map Grid.ofRows
private theorem box21110_5_gram16_run32_eq : (box21110_5_gram16_run0.bind (run row21110Orientation.signs 31 0x86baa6b8a8b6a8548621a690a4909640864085406140a6b8a854a054845360529042853286718271a49086408540a0549273845365436052934290428532)) = box21110_5_gram16_run32 := by decide +kernel

private theorem box21110_5_gram16_run : box21110_5_gram15_left.bind (run row21110Orientation.signs 63 0x86baa6b8a8b6a8548621a690a4909640864085406140a6b8a854a054845360529042853286718271a49086408540a0549273845365436052934290428532813280328271a0517621634061405410a495a1549573927365436352605265429342953275328132827154318231423165217321532150219240712042103210) = box21110_5_gram16_run32 :=
  run_from_eq row21110Orientation.signs 32 31 0x86baa6b8a8b6a8548621a690a4909640864085406140a6b8a854a054845360529042853286718271a49086408540a0549273845365436052934290428532813280328271a0517621634061405410a495a1549573927365436352605265429342953275328132827154318231423165217321532150219240712042103210 box21110_5_gram16_run0_eq (box21110_5_gram16_run32_eq)

def box21110_5_gram16 : Tree 12 := .close 63 0x86baa6b8a8b6a8548621a690a4909640864085406140a6b8a854a054845360529042853286718271a49086408540a0549273845365436052934290428532813280328271a0517621634061405410a495a1549573927365436352605265429342953275328132827154318231423165217321532150219240712042103210
private theorem box21110_5_gram16_checked : box21110_5_gram16.checkToFrom row21110Orientation.signs (fun _ => false) box21110_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box21110_5_gram16_run (by decide +kernel)

private def box21110_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram15_right.bind (run row21110Orientation.signs 32 0xb096b9a5b5a4b584b084a4909640954085405410b486a0548453605290429532b03286718571a05176216521532150218640614021307120541042103210a495957392738073845360526542934295328532753281327132827142316521732153215021213071203210))).map Grid.toRows)
private def box21110_5_gram17_run0 : Option (Grid 12) := box21110_5_gram17_run0Rows.map Grid.ofRows
private theorem box21110_5_gram17_run0_eq : (box21110_5_gram15_right.bind (run row21110Orientation.signs 32 0xb096b9a5b5a4b584b084a4909640954085405410b486a0548453605290429532b03286718571a05176216521532150218640614021307120541042103210a495957392738073845360526542934295328532753281327132827142316521732153215021213071203210)) = box21110_5_gram17_run0 := by decide +kernel

private def box21110_5_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram17_run0.bind (run row21110Orientation.signs 21 0xb096b9a5b5a4b584b084a4909640954085405410b486a0548453605290429532b03286718571a0517621))).map Grid.toRows)
private def box21110_5_gram17_run32 : Option (Grid 12) := box21110_5_gram17_run32Rows.map Grid.ofRows
private theorem box21110_5_gram17_run32_eq : (box21110_5_gram17_run0.bind (run row21110Orientation.signs 21 0xb096b9a5b5a4b584b084a4909640954085405410b486a0548453605290429532b03286718571a0517621)) = box21110_5_gram17_run32 := by decide +kernel

private theorem box21110_5_gram17_run : box21110_5_gram15_right.bind (run row21110Orientation.signs 53 0xb096b9a5b5a4b584b084a4909640954085405410b486a0548453605290429532b03286718571a05176216521532150218640614021307120541042103210a495957392738073845360526542934295328532753281327132827142316521732153215021213071203210) = box21110_5_gram17_run32 :=
  run_from_eq row21110Orientation.signs 32 21 0xb096b9a5b5a4b584b084a4909640954085405410b486a0548453605290429532b03286718571a05176216521532150218640614021307120541042103210a495957392738073845360526542934295328532753281327132827142316521732153215021213071203210 box21110_5_gram17_run0_eq (box21110_5_gram17_run32_eq)

def box21110_5_gram17 : Tree 12 := .close 53 0xb096b9a5b5a4b584b084a4909640954085405410b486a0548453605290429532b03286718571a05176216521532150218640614021307120541042103210a495957392738073845360526542934295328532753281327132827142316521732153215021213071203210
private theorem box21110_5_gram17_checked : box21110_5_gram17.checkToFrom row21110Orientation.signs (fun _ => false) box21110_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box21110_5_gram17_run (by decide +kernel)

def box21110_5_gram15 : Tree 12 := .split 1 0x6543 1 2 (90662951699968) box21110_5_gram16 box21110_5_gram17
private theorem box21110_5_gram15_checked : box21110_5_gram15.checkToFrom row21110Orientation.signs (fun _ => false) box21110_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box21110_5_gram15_run box21110_5_gram15_left_eq box21110_5_gram15_right_eq box21110_5_gram16_checked box21110_5_gram17_checked

def box21110_5_gram13 : Tree 12 := .split 14 0x21305410321092737132732150212130712032102130321021303210 0 7 (146165273538172) box21110_5_gram14 box21110_5_gram15
private theorem box21110_5_gram13_checked : box21110_5_gram13.checkToFrom row21110Orientation.signs (fun _ => false) box21110_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box21110_5_gram13_run box21110_5_gram13_left_eq box21110_5_gram13_right_eq box21110_5_gram14_checked box21110_5_gram15_checked

def box21110_5_gram5 : Tree 12 := .split 0 0x0 1 2 (80429427483155) box21110_5_gram6 box21110_5_gram13
theorem box21110_5_gram5_checked : box21110_5_gram5.checkToFrom row21110Orientation.signs (fun _ => false) box21110_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box21110_5_gram5_run box21110_5_gram5_left_eq box21110_5_gram5_right_eq box21110_5_gram6_checked box21110_5_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
