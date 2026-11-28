module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box15.Bounds

/-! # Gram checks for row 27919 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_15_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram136_right.bind (run row27919Orientation.signs 25 0x7032321021303210502121303210423143502130321053979783987350219870213032109783217380739753437132717031))).map Grid.toRows)
private def box27919_15_gram174_run0 : Option (Grid 12) := box27919_15_gram174_run0Rows.map Grid.ofRows
private theorem box27919_15_gram174_run0_eq : (box27919_15_gram136_right.bind (run row27919Orientation.signs 25 0x7032321021303210502121303210423143502130321053979783987350219870213032109783217380739753437132717031)) = box27919_15_gram174_run0 := by decide +kernel

private theorem box27919_15_gram174_run : box27919_15_gram136_right.bind (run row27919Orientation.signs 25 0x7032321021303210502121303210423143502130321053979783987350219870213032109783217380739753437132717031) = box27919_15_gram174_run0 :=
  box27919_15_gram174_run0_eq

private def box27919_15_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram174_run0 0 0 1 7 (-86948321627522) false).map Grid.toRows)
private def box27919_15_gram174_left : Option (Grid 12) := box27919_15_gram174_leftRows.map Grid.ofRows
private theorem box27919_15_gram174_left_eq : splitChild? row27919Orientation.signs box27919_15_gram174_run0 0 0 1 7 (-86948321627522) false = box27919_15_gram174_left := by decide +kernel

private def box27919_15_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram174_run0 0 0 1 7 (-86948321627522) true).map Grid.toRows)
private def box27919_15_gram174_right : Option (Grid 12) := box27919_15_gram174_rightRows.map Grid.ofRows
private theorem box27919_15_gram174_right_eq : splitChild? row27919Orientation.signs box27919_15_gram174_run0 0 0 1 7 (-86948321627522) true = box27919_15_gram174_right := by decide +kernel

private def box27919_15_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram174_left.bind (run row27919Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27919_15_gram175_run0 : Option (Grid 12) := box27919_15_gram175_run0Rows.map Grid.ofRows
private theorem box27919_15_gram175_run0_eq : (box27919_15_gram174_left.bind (run row27919Orientation.signs 1 0x3271)) = box27919_15_gram175_run0 := by decide +kernel

private theorem box27919_15_gram175_run : box27919_15_gram174_left.bind (run row27919Orientation.signs 1 0x3271) = box27919_15_gram175_run0 :=
  box27919_15_gram175_run0_eq

def box27919_15_gram175 : Tree 12 := .close 1 0x3271
private theorem box27919_15_gram175_checked : box27919_15_gram175.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram174_left = true :=
  Tree.checkToFrom_close_eq box27919_15_gram175_run (by decide +kernel)

private def box27919_15_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram174_right.bind (run row27919Orientation.signs 10 0x4350605250434031435050436152547143715271))).map Grid.toRows)
private def box27919_15_gram176_run0 : Option (Grid 12) := box27919_15_gram176_run0Rows.map Grid.ofRows
private theorem box27919_15_gram176_run0_eq : (box27919_15_gram174_right.bind (run row27919Orientation.signs 10 0x4350605250434031435050436152547143715271)) = box27919_15_gram176_run0 := by decide +kernel

private theorem box27919_15_gram176_run : box27919_15_gram174_right.bind (run row27919Orientation.signs 10 0x4350605250434031435050436152547143715271) = box27919_15_gram176_run0 :=
  box27919_15_gram176_run0_eq

private def box27919_15_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram176_run0 0 0 3 7 (106872880688779) false).map Grid.toRows)
private def box27919_15_gram176_left : Option (Grid 12) := box27919_15_gram176_leftRows.map Grid.ofRows
private theorem box27919_15_gram176_left_eq : splitChild? row27919Orientation.signs box27919_15_gram176_run0 0 0 3 7 (106872880688779) false = box27919_15_gram176_left := by decide +kernel

private def box27919_15_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram176_run0 0 0 3 7 (106872880688779) true).map Grid.toRows)
private def box27919_15_gram176_right : Option (Grid 12) := box27919_15_gram176_rightRows.map Grid.ofRows
private theorem box27919_15_gram176_right_eq : splitChild? row27919Orientation.signs box27919_15_gram176_run0 0 0 3 7 (106872880688779) true = box27919_15_gram176_right := by decide +kernel

private def box27919_15_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram176_left.bind (run row27919Orientation.signs 32 0xa295a095a574a753a543a062a352a79092a5a395a295a09494a0a590a543a06260216182a352a59061a8a395a295a574a543a062a852a890a790a395a295a095a543a062a352a395a295a543a352a395a543a395a574a543a891a791a291a8415397a394a194a5748193a7919475a1949873957385739273917390739753925353979475917597839573827380737031))).map Grid.toRows)
private def box27919_15_gram177_run0 : Option (Grid 12) := box27919_15_gram177_run0Rows.map Grid.ofRows
private theorem box27919_15_gram177_run0_eq : (box27919_15_gram176_left.bind (run row27919Orientation.signs 32 0xa295a095a574a753a543a062a352a79092a5a395a295a09494a0a590a543a06260216182a352a59061a8a395a295a574a543a062a852a890a790a395a295a095a543a062a352a395a295a543a352a395a543a395a574a543a891a791a291a8415397a394a194a5748193a7919475a1949873957385739273917390739753925353979475917597839573827380737031)) = box27919_15_gram177_run0 := by decide +kernel

private def box27919_15_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram177_run0.bind (run row27919Orientation.signs 32 0xa295a095a574a753a543a062a352a79092a5a395a295a09494a0a590a543a06260216182a352a59061a8a395a295a574a543a062a852a890a790a395a295a095a543a062a352a395a295a543a352a395))).map Grid.toRows)
private def box27919_15_gram177_run32 : Option (Grid 12) := box27919_15_gram177_run32Rows.map Grid.ofRows
private theorem box27919_15_gram177_run32_eq : (box27919_15_gram177_run0.bind (run row27919Orientation.signs 32 0xa295a095a574a753a543a062a352a79092a5a395a295a09494a0a590a543a06260216182a352a59061a8a395a295a574a543a062a852a890a790a395a295a095a543a062a352a395a295a543a352a395)) = box27919_15_gram177_run32 := by decide +kernel

private def box27919_15_gram177_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram177_run32.bind (run row27919Orientation.signs 8 0xa295a095a574a753a543a062a352a790))).map Grid.toRows)
private def box27919_15_gram177_run64 : Option (Grid 12) := box27919_15_gram177_run64Rows.map Grid.ofRows
private theorem box27919_15_gram177_run64_eq : (box27919_15_gram177_run32.bind (run row27919Orientation.signs 8 0xa295a095a574a753a543a062a352a790)) = box27919_15_gram177_run64 := by decide +kernel

private theorem box27919_15_gram177_run : box27919_15_gram176_left.bind (run row27919Orientation.signs 72 0xa295a095a574a753a543a062a352a79092a5a395a295a09494a0a590a543a06260216182a352a59061a8a395a295a574a543a062a852a890a790a395a295a095a543a062a352a395a295a543a352a395a543a395a574a543a891a791a291a8415397a394a194a5748193a7919475a1949873957385739273917390739753925353979475917597839573827380737031) = box27919_15_gram177_run64 :=
  run_from_eq row27919Orientation.signs 32 40 0xa295a095a574a753a543a062a352a79092a5a395a295a09494a0a590a543a06260216182a352a59061a8a395a295a574a543a062a852a890a790a395a295a095a543a062a352a395a295a543a352a395a543a395a574a543a891a791a291a8415397a394a194a5748193a7919475a1949873957385739273917390739753925353979475917597839573827380737031 box27919_15_gram177_run0_eq (run_from_eq row27919Orientation.signs 32 8 0xa295a095a574a753a543a062a352a79092a5a395a295a09494a0a590a543a06260216182a352a59061a8a395a295a574a543a062a852a890a790a395a295a095a543a062a352a395a295a543a352a395 box27919_15_gram177_run32_eq (box27919_15_gram177_run64_eq))

private def box27919_15_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram177_run64 0 0 1 7 (-79541014910951) false).map Grid.toRows)
private def box27919_15_gram177_left : Option (Grid 12) := box27919_15_gram177_leftRows.map Grid.ofRows
private theorem box27919_15_gram177_left_eq : splitChild? row27919Orientation.signs box27919_15_gram177_run64 0 0 1 7 (-79541014910951) false = box27919_15_gram177_left := by decide +kernel

private def box27919_15_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram177_run64 0 0 1 7 (-79541014910951) true).map Grid.toRows)
private def box27919_15_gram177_right : Option (Grid 12) := box27919_15_gram177_rightRows.map Grid.ofRows
private theorem box27919_15_gram177_right_eq : splitChild? row27919Orientation.signs box27919_15_gram177_run64 0 0 1 7 (-79541014910951) true = box27919_15_gram177_right := by decide +kernel

private def box27919_15_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram177_left.bind (run row27919Orientation.signs 32 0x21a992a5a295a574a174a793928382739753a592a192a372a2815271a7215321a890a790a1902130321092a5a395a0959175a574a1748193928382739173217390738073a062a74280327032547182715271427132717031a790a590))).map Grid.toRows)
private def box27919_15_gram178_run0 : Option (Grid 12) := box27919_15_gram178_run0Rows.map Grid.ofRows
private theorem box27919_15_gram178_run0_eq : (box27919_15_gram177_left.bind (run row27919Orientation.signs 32 0x21a992a5a295a574a174a793928382739753a592a192a372a2815271a7215321a890a790a1902130321092a5a395a0959175a574a1748193928382739173217390738073a062a74280327032547182715271427132717031a790a590)) = box27919_15_gram178_run0 := by decide +kernel

private def box27919_15_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram178_run0.bind (run row27919Orientation.signs 14 0x21a992a5a295a574a174a793928382739753a592a192a372a2815271))).map Grid.toRows)
private def box27919_15_gram178_run32 : Option (Grid 12) := box27919_15_gram178_run32Rows.map Grid.ofRows
private theorem box27919_15_gram178_run32_eq : (box27919_15_gram178_run0.bind (run row27919Orientation.signs 14 0x21a992a5a295a574a174a793928382739753a592a192a372a2815271)) = box27919_15_gram178_run32 := by decide +kernel

private theorem box27919_15_gram178_run : box27919_15_gram177_left.bind (run row27919Orientation.signs 46 0x21a992a5a295a574a174a793928382739753a592a192a372a2815271a7215321a890a790a1902130321092a5a395a0959175a574a1748193928382739173217390738073a062a74280327032547182715271427132717031a790a590) = box27919_15_gram178_run32 :=
  run_from_eq row27919Orientation.signs 32 14 0x21a992a5a295a574a174a793928382739753a592a192a372a2815271a7215321a890a790a1902130321092a5a395a0959175a574a1748193928382739173217390738073a062a74280327032547182715271427132717031a790a590 box27919_15_gram178_run0_eq (box27919_15_gram178_run32_eq)

def box27919_15_gram178 : Tree 12 := .close 46 0x21a992a5a295a574a174a793928382739753a592a192a372a2815271a7215321a890a790a1902130321092a5a395a0959175a574a1748193928382739173217390738073a062a74280327032547182715271427132717031a790a590
private theorem box27919_15_gram178_checked : box27919_15_gram178.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram177_left = true :=
  Tree.checkToFrom_close_eq box27919_15_gram178_run (by decide +kernel)

private def box27919_15_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram177_right.bind (run row27919Orientation.signs 26 0x5421213042a9329792a5a295a574a592a72194a0a790529792a5a295a0959475a574a1749073a062a742547142717031a790a590))).map Grid.toRows)
private def box27919_15_gram179_run0 : Option (Grid 12) := box27919_15_gram179_run0Rows.map Grid.ofRows
private theorem box27919_15_gram179_run0_eq : (box27919_15_gram177_right.bind (run row27919Orientation.signs 26 0x5421213042a9329792a5a295a574a592a72194a0a790529792a5a295a0959475a574a1749073a062a742547142717031a790a590)) = box27919_15_gram179_run0 := by decide +kernel

private theorem box27919_15_gram179_run : box27919_15_gram177_right.bind (run row27919Orientation.signs 26 0x5421213042a9329792a5a295a574a592a72194a0a790529792a5a295a0959475a574a1749073a062a742547142717031a790a590) = box27919_15_gram179_run0 :=
  box27919_15_gram179_run0_eq

def box27919_15_gram179 : Tree 12 := .close 26 0x5421213042a9329792a5a295a574a592a72194a0a790529792a5a295a0959475a574a1749073a062a742547142717031a790a590
private theorem box27919_15_gram179_checked : box27919_15_gram179.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram177_right = true :=
  Tree.checkToFrom_close_eq box27919_15_gram179_run (by decide +kernel)

def box27919_15_gram177 : Tree 12 := .split 72 0xa295a095a574a753a543a062a352a79092a5a395a295a09494a0a590a543a06260216182a352a59061a8a395a295a574a543a062a852a890a790a395a295a095a543a062a352a395a295a543a352a395a543a395a574a543a891a791a291a8415397a394a194a5748193a7919475a1949873957385739273917390739753925353979475917597839573827380737031 1 7 (-79541014910951) box27919_15_gram178 box27919_15_gram179
private theorem box27919_15_gram177_checked : box27919_15_gram177.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram176_left = true :=
  Tree.checkToFrom_split_eq box27919_15_gram177_run box27919_15_gram177_left_eq box27919_15_gram177_right_eq box27919_15_gram178_checked box27919_15_gram179_checked

private def box27919_15_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram176_right.bind (run row27919Orientation.signs 15 0xb89585939873957397537321213032107398539797839873217397533271))).map Grid.toRows)
private def box27919_15_gram180_run0 : Option (Grid 12) := box27919_15_gram180_run0Rows.map Grid.ofRows
private theorem box27919_15_gram180_run0_eq : (box27919_15_gram176_right.bind (run row27919Orientation.signs 15 0xb89585939873957397537321213032107398539797839873217397533271)) = box27919_15_gram180_run0 := by decide +kernel

private theorem box27919_15_gram180_run : box27919_15_gram176_right.bind (run row27919Orientation.signs 15 0xb89585939873957397537321213032107398539797839873217397533271) = box27919_15_gram180_run0 :=
  box27919_15_gram180_run0_eq

def box27919_15_gram180 : Tree 12 := .close 15 0xb89585939873957397537321213032107398539797839873217397533271
private theorem box27919_15_gram180_checked : box27919_15_gram180.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram176_right = true :=
  Tree.checkToFrom_close_eq box27919_15_gram180_run (by decide +kernel)

def box27919_15_gram176 : Tree 12 := .split 10 0x4350605250434031435050436152547143715271 3 7 (106872880688779) box27919_15_gram177 box27919_15_gram180
private theorem box27919_15_gram176_checked : box27919_15_gram176.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram174_right = true :=
  Tree.checkToFrom_split_eq box27919_15_gram176_run box27919_15_gram176_left_eq box27919_15_gram176_right_eq box27919_15_gram177_checked box27919_15_gram180_checked

def box27919_15_gram174 : Tree 12 := .split 25 0x7032321021303210502121303210423143502130321053979783987350219870213032109783217380739753437132717031 1 7 (-86948321627522) box27919_15_gram175 box27919_15_gram176
theorem box27919_15_gram174_checked : box27919_15_gram174.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram136_right = true :=
  Tree.checkToFrom_split_eq box27919_15_gram174_run box27919_15_gram174_left_eq box27919_15_gram174_right_eq box27919_15_gram175_checked box27919_15_gram176_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
