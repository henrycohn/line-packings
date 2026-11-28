module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_8_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram543_left.bind (run row27686Orientation.signs 2 0x98308073))).map Grid.toRows)
private def box27686_8_gram544_run0 : Option (Grid 12) := box27686_8_gram544_run0Rows.map Grid.ofRows
private theorem box27686_8_gram544_run0_eq : (box27686_8_gram543_left.bind (run row27686Orientation.signs 2 0x98308073)) = box27686_8_gram544_run0 := by decide +kernel

private theorem box27686_8_gram544_run : box27686_8_gram543_left.bind (run row27686Orientation.signs 2 0x98308073) = box27686_8_gram544_run0 :=
  box27686_8_gram544_run0_eq

private def box27686_8_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram544_run0 0 0 1 7 (-41348115526886) false).map Grid.toRows)
private def box27686_8_gram544_left : Option (Grid 12) := box27686_8_gram544_leftRows.map Grid.ofRows
private theorem box27686_8_gram544_left_eq : splitChild? row27686Orientation.signs box27686_8_gram544_run0 0 0 1 7 (-41348115526886) false = box27686_8_gram544_left := by decide +kernel

private def box27686_8_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram544_run0 0 0 1 7 (-41348115526886) true).map Grid.toRows)
private def box27686_8_gram544_right : Option (Grid 12) := box27686_8_gram544_rightRows.map Grid.ofRows
private theorem box27686_8_gram544_right_eq : splitChild? row27686Orientation.signs box27686_8_gram544_run0 0 0 1 7 (-41348115526886) true = box27686_8_gram544_right := by decide +kernel

private def box27686_8_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram544_left.bind (run row27686Orientation.signs 14 0x8174817387a1817487418490984084a78493807387a1a47143717031))).map Grid.toRows)
private def box27686_8_gram545_run0 : Option (Grid 12) := box27686_8_gram545_run0Rows.map Grid.ofRows
private theorem box27686_8_gram545_run0_eq : (box27686_8_gram544_left.bind (run row27686Orientation.signs 14 0x8174817387a1817487418490984084a78493807387a1a47143717031)) = box27686_8_gram545_run0 := by decide +kernel

private theorem box27686_8_gram545_run : box27686_8_gram544_left.bind (run row27686Orientation.signs 14 0x8174817387a1817487418490984084a78493807387a1a47143717031) = box27686_8_gram545_run0 :=
  box27686_8_gram545_run0_eq

def box27686_8_gram545 : Tree 12 := .close 14 0x8174817387a1817487418490984084a78493807387a1a47143717031
private theorem box27686_8_gram545_checked : box27686_8_gram545.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram544_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram545_run (by decide +kernel)

private def box27686_8_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram544_right.bind (run row27686Orientation.signs 8 0x32102173213032102173327021307031))).map Grid.toRows)
private def box27686_8_gram546_run0 : Option (Grid 12) := box27686_8_gram546_run0Rows.map Grid.ofRows
private theorem box27686_8_gram546_run0_eq : (box27686_8_gram544_right.bind (run row27686Orientation.signs 8 0x32102173213032102173327021307031)) = box27686_8_gram546_run0 := by decide +kernel

private theorem box27686_8_gram546_run : box27686_8_gram544_right.bind (run row27686Orientation.signs 8 0x32102173213032102173327021307031) = box27686_8_gram546_run0 :=
  box27686_8_gram546_run0_eq

private def box27686_8_gram546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram546_run0 0 0 1 10 (41348115526885) false).map Grid.toRows)
private def box27686_8_gram546_left : Option (Grid 12) := box27686_8_gram546_leftRows.map Grid.ofRows
private theorem box27686_8_gram546_left_eq : splitChild? row27686Orientation.signs box27686_8_gram546_run0 0 0 1 10 (41348115526885) false = box27686_8_gram546_left := by decide +kernel

private def box27686_8_gram546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram546_run0 0 0 1 10 (41348115526885) true).map Grid.toRows)
private def box27686_8_gram546_right : Option (Grid 12) := box27686_8_gram546_rightRows.map Grid.ofRows
private theorem box27686_8_gram546_right_eq : splitChild? row27686Orientation.signs box27686_8_gram546_run0 0 0 1 10 (41348115526885) true = box27686_8_gram546_right := by decide +kernel

private def box27686_8_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram546_left.bind (run row27686Orientation.signs 6 0x7653637284a787a175a1a471))).map Grid.toRows)
private def box27686_8_gram547_run0 : Option (Grid 12) := box27686_8_gram547_run0Rows.map Grid.ofRows
private theorem box27686_8_gram547_run0_eq : (box27686_8_gram546_left.bind (run row27686Orientation.signs 6 0x7653637284a787a175a1a471)) = box27686_8_gram547_run0 := by decide +kernel

private theorem box27686_8_gram547_run : box27686_8_gram546_left.bind (run row27686Orientation.signs 6 0x7653637284a787a175a1a471) = box27686_8_gram547_run0 :=
  box27686_8_gram547_run0_eq

private def box27686_8_gram547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram547_run0 0 0 3 7 (72908962913483) false).map Grid.toRows)
private def box27686_8_gram547_left : Option (Grid 12) := box27686_8_gram547_leftRows.map Grid.ofRows
private theorem box27686_8_gram547_left_eq : splitChild? row27686Orientation.signs box27686_8_gram547_run0 0 0 3 7 (72908962913483) false = box27686_8_gram547_left := by decide +kernel

private def box27686_8_gram547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram547_run0 0 0 3 7 (72908962913483) true).map Grid.toRows)
private def box27686_8_gram547_right : Option (Grid 12) := box27686_8_gram547_rightRows.map Grid.ofRows
private theorem box27686_8_gram547_right_eq : splitChild? row27686Orientation.signs box27686_8_gram547_run0 0 0 3 7 (72908962913483) true = box27686_8_gram547_right := by decide +kernel

private def box27686_8_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram547_left.bind (run row27686Orientation.signs 32 0x3287218782b6b27686736372763263877632b781637186406187608764a5a6536372763263716451618763727632321063b996b86372763286402130321063b996b854a1a481408164518490984086406182637284a154a1a4814081645184909840864021303210618764a5b184827381738073a6537653637287a184a154a1a48140818490984021303210408121303210817380737653637287a184a1a481849098402130321084a7b783b183817380737653637287a140818490983021303210b3a88173217380736072a3717031))).map Grid.toRows)
private def box27686_8_gram548_run0 : Option (Grid 12) := box27686_8_gram548_run0Rows.map Grid.ofRows
private theorem box27686_8_gram548_run0_eq : (box27686_8_gram547_left.bind (run row27686Orientation.signs 32 0x3287218782b6b27686736372763263877632b781637186406187608764a5a6536372763263716451618763727632321063b996b86372763286402130321063b996b854a1a481408164518490984086406182637284a154a1a4814081645184909840864021303210618764a5b184827381738073a6537653637287a184a154a1a48140818490984021303210408121303210817380737653637287a184a1a481849098402130321084a7b783b183817380737653637287a140818490983021303210b3a88173217380736072a3717031)) = box27686_8_gram548_run0 := by decide +kernel

private def box27686_8_gram548_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram548_run0.bind (run row27686Orientation.signs 32 0x3287218782b6b27686736372763263877632b781637186406187608764a5a6536372763263716451618763727632321063b996b86372763286402130321063b996b854a1a481408164518490984086406182637284a154a1a4814081645184909840864021303210618764a5b184827381738073a6537653637287a184a154a1a4814081849098402130321040812130))).map Grid.toRows)
private def box27686_8_gram548_run32 : Option (Grid 12) := box27686_8_gram548_run32Rows.map Grid.ofRows
private theorem box27686_8_gram548_run32_eq : (box27686_8_gram548_run0.bind (run row27686Orientation.signs 32 0x3287218782b6b27686736372763263877632b781637186406187608764a5a6536372763263716451618763727632321063b996b86372763286402130321063b996b854a1a481408164518490984086406182637284a154a1a4814081645184909840864021303210618764a5b184827381738073a6537653637287a184a154a1a4814081849098402130321040812130)) = box27686_8_gram548_run32 := by decide +kernel

private def box27686_8_gram548_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram548_run32.bind (run row27686Orientation.signs 32 0x3287218782b6b27686736372763263877632b781637186406187608764a5a6536372763263716451618763727632321063b996b86372763286402130321063b996b854a1a48140816451849098408640))).map Grid.toRows)
private def box27686_8_gram548_run64 : Option (Grid 12) := box27686_8_gram548_run64Rows.map Grid.ofRows
private theorem box27686_8_gram548_run64_eq : (box27686_8_gram548_run32.bind (run row27686Orientation.signs 32 0x3287218782b6b27686736372763263877632b781637186406187608764a5a6536372763263716451618763727632321063b996b86372763286402130321063b996b854a1a48140816451849098408640)) = box27686_8_gram548_run64 := by decide +kernel

private def box27686_8_gram548_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram548_run64.bind (run row27686Orientation.signs 8 0x3287218782b6b2768673637276326387))).map Grid.toRows)
private def box27686_8_gram548_run96 : Option (Grid 12) := box27686_8_gram548_run96Rows.map Grid.ofRows
private theorem box27686_8_gram548_run96_eq : (box27686_8_gram548_run64.bind (run row27686Orientation.signs 8 0x3287218782b6b2768673637276326387)) = box27686_8_gram548_run96 := by decide +kernel

private theorem box27686_8_gram548_run : box27686_8_gram547_left.bind (run row27686Orientation.signs 104 0x3287218782b6b27686736372763263877632b781637186406187608764a5a6536372763263716451618763727632321063b996b86372763286402130321063b996b854a1a481408164518490984086406182637284a154a1a4814081645184909840864021303210618764a5b184827381738073a6537653637287a184a154a1a48140818490984021303210408121303210817380737653637287a184a1a481849098402130321084a7b783b183817380737653637287a140818490983021303210b3a88173217380736072a3717031) = box27686_8_gram548_run96 :=
  run_from_eq row27686Orientation.signs 32 72 0x3287218782b6b27686736372763263877632b781637186406187608764a5a6536372763263716451618763727632321063b996b86372763286402130321063b996b854a1a481408164518490984086406182637284a154a1a4814081645184909840864021303210618764a5b184827381738073a6537653637287a184a154a1a48140818490984021303210408121303210817380737653637287a184a1a481849098402130321084a7b783b183817380737653637287a140818490983021303210b3a88173217380736072a3717031 box27686_8_gram548_run0_eq (run_from_eq row27686Orientation.signs 32 40 0x3287218782b6b27686736372763263877632b781637186406187608764a5a6536372763263716451618763727632321063b996b86372763286402130321063b996b854a1a481408164518490984086406182637284a154a1a4814081645184909840864021303210618764a5b184827381738073a6537653637287a184a154a1a4814081849098402130321040812130 box27686_8_gram548_run32_eq (run_from_eq row27686Orientation.signs 32 8 0x3287218782b6b27686736372763263877632b781637186406187608764a5a6536372763263716451618763727632321063b996b86372763286402130321063b996b854a1a48140816451849098408640 box27686_8_gram548_run64_eq (box27686_8_gram548_run96_eq)))

private def box27686_8_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram548_run96 0 0 1 7 (-29626527727398) false).map Grid.toRows)
private def box27686_8_gram548_left : Option (Grid 12) := box27686_8_gram548_leftRows.map Grid.ofRows
private theorem box27686_8_gram548_left_eq : splitChild? row27686Orientation.signs box27686_8_gram548_run96 0 0 1 7 (-29626527727398) false = box27686_8_gram548_left := by decide +kernel

private def box27686_8_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram548_run96 0 0 1 7 (-29626527727398) true).map Grid.toRows)
private def box27686_8_gram548_right : Option (Grid 12) := box27686_8_gram548_rightRows.map Grid.ofRows
private theorem box27686_8_gram548_right_eq : splitChild? row27686Orientation.signs box27686_8_gram548_run96 0 0 1 7 (-29626527727398) true = box27686_8_gram548_right := by decide +kernel

private def box27686_8_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram548_left.bind (run row27686Orientation.signs 1 0x3210))).map Grid.toRows)
private def box27686_8_gram549_run0 : Option (Grid 12) := box27686_8_gram549_run0Rows.map Grid.ofRows
private theorem box27686_8_gram549_run0_eq : (box27686_8_gram548_left.bind (run row27686Orientation.signs 1 0x3210)) = box27686_8_gram549_run0 := by decide +kernel

private theorem box27686_8_gram549_run : box27686_8_gram548_left.bind (run row27686Orientation.signs 1 0x3210) = box27686_8_gram549_run0 :=
  box27686_8_gram549_run0_eq

def box27686_8_gram549 : Tree 12 := .close 1 0x3210
private theorem box27686_8_gram549_checked : box27686_8_gram549.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram548_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram549_run (by decide +kernel)

private def box27686_8_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram548_right.bind (run row27686Orientation.signs 1 0x3210))).map Grid.toRows)
private def box27686_8_gram550_run0 : Option (Grid 12) := box27686_8_gram550_run0Rows.map Grid.ofRows
private theorem box27686_8_gram550_run0_eq : (box27686_8_gram548_right.bind (run row27686Orientation.signs 1 0x3210)) = box27686_8_gram550_run0 := by decide +kernel

private theorem box27686_8_gram550_run : box27686_8_gram548_right.bind (run row27686Orientation.signs 1 0x3210) = box27686_8_gram550_run0 :=
  box27686_8_gram550_run0_eq

def box27686_8_gram550 : Tree 12 := .close 1 0x3210
private theorem box27686_8_gram550_checked : box27686_8_gram550.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram548_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram550_run (by decide +kernel)

def box27686_8_gram548 : Tree 12 := .split 104 0x3287218782b6b27686736372763263877632b781637186406187608764a5a6536372763263716451618763727632321063b996b86372763286402130321063b996b854a1a481408164518490984086406182637284a154a1a4814081645184909840864021303210618764a5b184827381738073a6537653637287a184a154a1a48140818490984021303210408121303210817380737653637287a184a1a481849098402130321084a7b783b183817380737653637287a140818490983021303210b3a88173217380736072a3717031 1 7 (-29626527727398) box27686_8_gram549 box27686_8_gram550
private theorem box27686_8_gram548_checked : box27686_8_gram548.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram547_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram548_run box27686_8_gram548_left_eq box27686_8_gram548_right_eq box27686_8_gram549_checked box27686_8_gram550_checked

private def box27686_8_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram547_right.bind (run row27686Orientation.signs 5 0x40818490983081738073))).map Grid.toRows)
private def box27686_8_gram551_run0 : Option (Grid 12) := box27686_8_gram551_run0Rows.map Grid.ofRows
private theorem box27686_8_gram551_run0_eq : (box27686_8_gram547_right.bind (run row27686Orientation.signs 5 0x40818490983081738073)) = box27686_8_gram551_run0 := by decide +kernel

private theorem box27686_8_gram551_run : box27686_8_gram547_right.bind (run row27686Orientation.signs 5 0x40818490983081738073) = box27686_8_gram551_run0 :=
  box27686_8_gram551_run0_eq

private def box27686_8_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram551_run0 0 0 1 7 (-29626527727398) false).map Grid.toRows)
private def box27686_8_gram551_left : Option (Grid 12) := box27686_8_gram551_leftRows.map Grid.ofRows
private theorem box27686_8_gram551_left_eq : splitChild? row27686Orientation.signs box27686_8_gram551_run0 0 0 1 7 (-29626527727398) false = box27686_8_gram551_left := by decide +kernel

private def box27686_8_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram551_run0 0 0 1 7 (-29626527727398) true).map Grid.toRows)
private def box27686_8_gram551_right : Option (Grid 12) := box27686_8_gram551_rightRows.map Grid.ofRows
private theorem box27686_8_gram551_right_eq : splitChild? row27686Orientation.signs box27686_8_gram551_run0 0 0 1 7 (-29626527727398) true = box27686_8_gram551_right := by decide +kernel

private def box27686_8_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram551_left.bind (run row27686Orientation.signs 12 0xa871874184909840718481748173807387a184a1a4717031))).map Grid.toRows)
private def box27686_8_gram552_run0 : Option (Grid 12) := box27686_8_gram552_run0Rows.map Grid.ofRows
private theorem box27686_8_gram552_run0_eq : (box27686_8_gram551_left.bind (run row27686Orientation.signs 12 0xa871874184909840718481748173807387a184a1a4717031)) = box27686_8_gram552_run0 := by decide +kernel

private theorem box27686_8_gram552_run : box27686_8_gram551_left.bind (run row27686Orientation.signs 12 0xa871874184909840718481748173807387a184a1a4717031) = box27686_8_gram552_run0 :=
  box27686_8_gram552_run0_eq

def box27686_8_gram552 : Tree 12 := .close 12 0xa871874184909840718481748173807387a184a1a4717031
private theorem box27686_8_gram552_checked : box27686_8_gram552.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram551_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram552_run (by decide +kernel)

private def box27686_8_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram551_right.bind (run row27686Orientation.signs 32 0x82b68273b253b35286403210b3a8b586528664a58273a6536372607286402130321064a5857352738073a65376536372607287a184a14081547153718541849021303210817321738073765387a175a184a1a4715471a3715371407175417031))).map Grid.toRows)
private def box27686_8_gram553_run0 : Option (Grid 12) := box27686_8_gram553_run0Rows.map Grid.ofRows
private theorem box27686_8_gram553_run0_eq : (box27686_8_gram551_right.bind (run row27686Orientation.signs 32 0x82b68273b253b35286403210b3a8b586528664a58273a6536372607286402130321064a5857352738073a65376536372607287a184a14081547153718541849021303210817321738073765387a175a184a1a4715471a3715371407175417031)) = box27686_8_gram553_run0 := by decide +kernel

private def box27686_8_gram553_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram553_run0.bind (run row27686Orientation.signs 16 0x82b68273b253b35286403210b3a8b586528664a58273a6536372607286402130))).map Grid.toRows)
private def box27686_8_gram553_run32 : Option (Grid 12) := box27686_8_gram553_run32Rows.map Grid.ofRows
private theorem box27686_8_gram553_run32_eq : (box27686_8_gram553_run0.bind (run row27686Orientation.signs 16 0x82b68273b253b35286403210b3a8b586528664a58273a6536372607286402130)) = box27686_8_gram553_run32 := by decide +kernel

private theorem box27686_8_gram553_run : box27686_8_gram551_right.bind (run row27686Orientation.signs 48 0x82b68273b253b35286403210b3a8b586528664a58273a6536372607286402130321064a5857352738073a65376536372607287a184a14081547153718541849021303210817321738073765387a175a184a1a4715471a3715371407175417031) = box27686_8_gram553_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x82b68273b253b35286403210b3a8b586528664a58273a6536372607286402130321064a5857352738073a65376536372607287a184a14081547153718541849021303210817321738073765387a175a184a1a4715471a3715371407175417031 box27686_8_gram553_run0_eq (box27686_8_gram553_run32_eq)

def box27686_8_gram553 : Tree 12 := .close 48 0x82b68273b253b35286403210b3a8b586528664a58273a6536372607286402130321064a5857352738073a65376536372607287a184a14081547153718541849021303210817321738073765387a175a184a1a4715471a3715371407175417031
private theorem box27686_8_gram553_checked : box27686_8_gram553.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram551_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram553_run (by decide +kernel)

def box27686_8_gram551 : Tree 12 := .split 5 0x40818490983081738073 1 7 (-29626527727398) box27686_8_gram552 box27686_8_gram553
private theorem box27686_8_gram551_checked : box27686_8_gram551.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram547_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram551_run box27686_8_gram551_left_eq box27686_8_gram551_right_eq box27686_8_gram552_checked box27686_8_gram553_checked

def box27686_8_gram547 : Tree 12 := .split 6 0x7653637284a787a175a1a471 3 7 (72908962913483) box27686_8_gram548 box27686_8_gram551
private theorem box27686_8_gram547_checked : box27686_8_gram547.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram546_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram547_run box27686_8_gram547_left_eq box27686_8_gram547_right_eq box27686_8_gram548_checked box27686_8_gram551_checked

private def box27686_8_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram546_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_8_gram554_run0 : Option (Grid 12) := box27686_8_gram554_run0Rows.map Grid.ofRows
private theorem box27686_8_gram554_run0_eq : (box27686_8_gram546_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_8_gram554_run0 := by decide +kernel

private theorem box27686_8_gram554_run : box27686_8_gram546_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_8_gram554_run0 :=
  box27686_8_gram554_run0_eq

private def box27686_8_gram554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram554_run0 0 0 3 7 (72908962913483) false).map Grid.toRows)
private def box27686_8_gram554_left : Option (Grid 12) := box27686_8_gram554_leftRows.map Grid.ofRows
private theorem box27686_8_gram554_left_eq : splitChild? row27686Orientation.signs box27686_8_gram554_run0 0 0 3 7 (72908962913483) false = box27686_8_gram554_left := by decide +kernel

private def box27686_8_gram554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram554_run0 0 0 3 7 (72908962913483) true).map Grid.toRows)
private def box27686_8_gram554_right : Option (Grid 12) := box27686_8_gram554_rightRows.map Grid.ofRows
private theorem box27686_8_gram554_right_eq : splitChild? row27686Orientation.signs box27686_8_gram554_run0 0 0 3 7 (72908962913483) true = box27686_8_gram554_right := by decide +kernel

private def box27686_8_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram554_left.bind (run row27686Orientation.signs 15 0x978387a19830321021303210827321303210817321738073765363727031))).map Grid.toRows)
private def box27686_8_gram555_run0 : Option (Grid 12) := box27686_8_gram555_run0Rows.map Grid.ofRows
private theorem box27686_8_gram555_run0_eq : (box27686_8_gram554_left.bind (run row27686Orientation.signs 15 0x978387a19830321021303210827321303210817321738073765363727031)) = box27686_8_gram555_run0 := by decide +kernel

private theorem box27686_8_gram555_run : box27686_8_gram554_left.bind (run row27686Orientation.signs 15 0x978387a19830321021303210827321303210817321738073765363727031) = box27686_8_gram555_run0 :=
  box27686_8_gram555_run0_eq

private def box27686_8_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram555_run0 0 0 1 7 (-29626527727398) false).map Grid.toRows)
private def box27686_8_gram555_left : Option (Grid 12) := box27686_8_gram555_leftRows.map Grid.ofRows
private theorem box27686_8_gram555_left_eq : splitChild? row27686Orientation.signs box27686_8_gram555_run0 0 0 1 7 (-29626527727398) false = box27686_8_gram555_left := by decide +kernel

private def box27686_8_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram555_run0 0 0 1 7 (-29626527727398) true).map Grid.toRows)
private def box27686_8_gram555_right : Option (Grid 12) := box27686_8_gram555_rightRows.map Grid.ofRows
private theorem box27686_8_gram555_right_eq : splitChild? row27686Orientation.signs box27686_8_gram555_run0 0 0 1 7 (-29626527727398) true = box27686_8_gram555_right := by decide +kernel

private def box27686_8_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram555_left.bind (run row27686Orientation.signs 17 0x87a18791974171949174819397839183987197319180981091748173807387a17031))).map Grid.toRows)
private def box27686_8_gram556_run0 : Option (Grid 12) := box27686_8_gram556_run0Rows.map Grid.ofRows
private theorem box27686_8_gram556_run0_eq : (box27686_8_gram555_left.bind (run row27686Orientation.signs 17 0x87a18791974171949174819397839183987197319180981091748173807387a17031)) = box27686_8_gram556_run0 := by decide +kernel

private theorem box27686_8_gram556_run : box27686_8_gram555_left.bind (run row27686Orientation.signs 17 0x87a18791974171949174819397839183987197319180981091748173807387a17031) = box27686_8_gram556_run0 :=
  box27686_8_gram556_run0_eq

def box27686_8_gram556 : Tree 12 := .close 17 0x87a18791974171949174819397839183987197319180981091748173807387a17031
private theorem box27686_8_gram556_checked : box27686_8_gram556.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram555_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram556_run (by decide +kernel)

private def box27686_8_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram555_right.bind (run row27686Orientation.signs 32 0x736263527651638761876175867361527632321063a886a5a68585735273a6538672635287a1857153712130632032105273817321737653607275a1a3715371))).map Grid.toRows)
private def box27686_8_gram557_run0 : Option (Grid 12) := box27686_8_gram557_run0Rows.map Grid.ofRows
private theorem box27686_8_gram557_run0_eq : (box27686_8_gram555_right.bind (run row27686Orientation.signs 32 0x736263527651638761876175867361527632321063a886a5a68585735273a6538672635287a1857153712130632032105273817321737653607275a1a3715371)) = box27686_8_gram557_run0 := by decide +kernel

private theorem box27686_8_gram557_run : box27686_8_gram555_right.bind (run row27686Orientation.signs 32 0x736263527651638761876175867361527632321063a886a5a68585735273a6538672635287a1857153712130632032105273817321737653607275a1a3715371) = box27686_8_gram557_run0 :=
  box27686_8_gram557_run0_eq

def box27686_8_gram557 : Tree 12 := .close 32 0x736263527651638761876175867361527632321063a886a5a68585735273a6538672635287a1857153712130632032105273817321737653607275a1a3715371
private theorem box27686_8_gram557_checked : box27686_8_gram557.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram555_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram557_run (by decide +kernel)

def box27686_8_gram555 : Tree 12 := .split 15 0x978387a19830321021303210827321303210817321738073765363727031 1 7 (-29626527727398) box27686_8_gram556 box27686_8_gram557
private theorem box27686_8_gram555_checked : box27686_8_gram555.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram554_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram555_run box27686_8_gram555_left_eq box27686_8_gram555_right_eq box27686_8_gram556_checked box27686_8_gram557_checked

private def box27686_8_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram554_right.bind (run row27686Orientation.signs 3 0x978398308073))).map Grid.toRows)
private def box27686_8_gram558_run0 : Option (Grid 12) := box27686_8_gram558_run0Rows.map Grid.ofRows
private theorem box27686_8_gram558_run0_eq : (box27686_8_gram554_right.bind (run row27686Orientation.signs 3 0x978398308073)) = box27686_8_gram558_run0 := by decide +kernel

private theorem box27686_8_gram558_run : box27686_8_gram554_right.bind (run row27686Orientation.signs 3 0x978398308073) = box27686_8_gram558_run0 :=
  box27686_8_gram558_run0_eq

private def box27686_8_gram558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram558_run0 0 0 1 7 (-29626527727398) false).map Grid.toRows)
private def box27686_8_gram558_left : Option (Grid 12) := box27686_8_gram558_leftRows.map Grid.ofRows
private theorem box27686_8_gram558_left_eq : splitChild? row27686Orientation.signs box27686_8_gram558_run0 0 0 1 7 (-29626527727398) false = box27686_8_gram558_left := by decide +kernel

private def box27686_8_gram558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram558_run0 0 0 1 7 (-29626527727398) true).map Grid.toRows)
private def box27686_8_gram558_right : Option (Grid 12) := box27686_8_gram558_rightRows.map Grid.ofRows
private theorem box27686_8_gram558_right_eq : splitChild? row27686Orientation.signs box27686_8_gram558_run0 0 0 1 7 (-29626527727398) true = box27686_8_gram558_right := by decide +kernel

private def box27686_8_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram558_left.bind (run row27686Orientation.signs 18 0x87a18791974171949174819397839183817387a198719731918091748173807387a17031))).map Grid.toRows)
private def box27686_8_gram559_run0 : Option (Grid 12) := box27686_8_gram559_run0Rows.map Grid.ofRows
private theorem box27686_8_gram559_run0_eq : (box27686_8_gram558_left.bind (run row27686Orientation.signs 18 0x87a18791974171949174819397839183817387a198719731918091748173807387a17031)) = box27686_8_gram559_run0 := by decide +kernel

private theorem box27686_8_gram559_run : box27686_8_gram558_left.bind (run row27686Orientation.signs 18 0x87a18791974171949174819397839183817387a198719731918091748173807387a17031) = box27686_8_gram559_run0 :=
  box27686_8_gram559_run0_eq

def box27686_8_gram559 : Tree 12 := .close 18 0x87a18791974171949174819397839183817387a198719731918091748173807387a17031
private theorem box27686_8_gram559_checked : box27686_8_gram559.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram558_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram559_run (by decide +kernel)

private def box27686_8_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram558_right.bind (run row27686Orientation.signs 13 0x8173765387a185716320321082735371213032102173607275a1))).map Grid.toRows)
private def box27686_8_gram560_run0 : Option (Grid 12) := box27686_8_gram560_run0Rows.map Grid.ofRows
private theorem box27686_8_gram560_run0_eq : (box27686_8_gram558_right.bind (run row27686Orientation.signs 13 0x8173765387a185716320321082735371213032102173607275a1)) = box27686_8_gram560_run0 := by decide +kernel

private theorem box27686_8_gram560_run : box27686_8_gram558_right.bind (run row27686Orientation.signs 13 0x8173765387a185716320321082735371213032102173607275a1) = box27686_8_gram560_run0 :=
  box27686_8_gram560_run0_eq

private def box27686_8_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram560_run0 0 0 1 10 (53069703326372) false).map Grid.toRows)
private def box27686_8_gram560_left : Option (Grid 12) := box27686_8_gram560_leftRows.map Grid.ofRows
private theorem box27686_8_gram560_left_eq : splitChild? row27686Orientation.signs box27686_8_gram560_run0 0 0 1 10 (53069703326372) false = box27686_8_gram560_left := by decide +kernel

private def box27686_8_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram560_run0 0 0 1 10 (53069703326372) true).map Grid.toRows)
private def box27686_8_gram560_right : Option (Grid 12) := box27686_8_gram560_rightRows.map Grid.ofRows
private theorem box27686_8_gram560_right_eq : splitChild? row27686Orientation.signs box27686_8_gram560_run0 0 0 1 10 (53069703326372) true = box27686_8_gram560_right := by decide +kernel

private def box27686_8_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram560_left.bind (run row27686Orientation.signs 32 0x8265867385738273756352636352763287a185a163a852868265867352738173a6536352763263715371632061a5a685857352737653607287a185a175a1a371))).map Grid.toRows)
private def box27686_8_gram561_run0 : Option (Grid 12) := box27686_8_gram561_run0Rows.map Grid.ofRows
private theorem box27686_8_gram561_run0_eq : (box27686_8_gram560_left.bind (run row27686Orientation.signs 32 0x8265867385738273756352636352763287a185a163a852868265867352738173a6536352763263715371632061a5a685857352737653607287a185a175a1a371)) = box27686_8_gram561_run0 := by decide +kernel

private theorem box27686_8_gram561_run : box27686_8_gram560_left.bind (run row27686Orientation.signs 32 0x8265867385738273756352636352763287a185a163a852868265867352738173a6536352763263715371632061a5a685857352737653607287a185a175a1a371) = box27686_8_gram561_run0 :=
  box27686_8_gram561_run0_eq

def box27686_8_gram561 : Tree 12 := .close 32 0x8265867385738273756352636352763287a185a163a852868265867352738173a6536352763263715371632061a5a685857352737653607287a185a175a1a371
private theorem box27686_8_gram561_checked : box27686_8_gram561.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram560_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram561_run (by decide +kernel)

private def box27686_8_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram560_right.bind (run row27686Orientation.signs 19 0x85628652528686a58265857382735273a653635287a185a1537152738173867287a175a1a371))).map Grid.toRows)
private def box27686_8_gram562_run0 : Option (Grid 12) := box27686_8_gram562_run0Rows.map Grid.ofRows
private theorem box27686_8_gram562_run0_eq : (box27686_8_gram560_right.bind (run row27686Orientation.signs 19 0x85628652528686a58265857382735273a653635287a185a1537152738173867287a175a1a371)) = box27686_8_gram562_run0 := by decide +kernel

private theorem box27686_8_gram562_run : box27686_8_gram560_right.bind (run row27686Orientation.signs 19 0x85628652528686a58265857382735273a653635287a185a1537152738173867287a175a1a371) = box27686_8_gram562_run0 :=
  box27686_8_gram562_run0_eq

def box27686_8_gram562 : Tree 12 := .close 19 0x85628652528686a58265857382735273a653635287a185a1537152738173867287a175a1a371
private theorem box27686_8_gram562_checked : box27686_8_gram562.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram560_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram562_run (by decide +kernel)

def box27686_8_gram560 : Tree 12 := .split 13 0x8173765387a185716320321082735371213032102173607275a1 1 10 (53069703326372) box27686_8_gram561 box27686_8_gram562
private theorem box27686_8_gram560_checked : box27686_8_gram560.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram558_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram560_run box27686_8_gram560_left_eq box27686_8_gram560_right_eq box27686_8_gram561_checked box27686_8_gram562_checked

def box27686_8_gram558 : Tree 12 := .split 3 0x978398308073 1 7 (-29626527727398) box27686_8_gram559 box27686_8_gram560
private theorem box27686_8_gram558_checked : box27686_8_gram558.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram554_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram558_run box27686_8_gram558_left_eq box27686_8_gram558_right_eq box27686_8_gram559_checked box27686_8_gram560_checked

def box27686_8_gram554 : Tree 12 := .split 1 0x75a1 3 7 (72908962913483) box27686_8_gram555 box27686_8_gram558
private theorem box27686_8_gram554_checked : box27686_8_gram554.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram546_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram554_run box27686_8_gram554_left_eq box27686_8_gram554_right_eq box27686_8_gram555_checked box27686_8_gram558_checked

def box27686_8_gram546 : Tree 12 := .split 8 0x32102173213032102173327021307031 1 10 (41348115526885) box27686_8_gram547 box27686_8_gram554
private theorem box27686_8_gram546_checked : box27686_8_gram546.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram544_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram546_run box27686_8_gram546_left_eq box27686_8_gram546_right_eq box27686_8_gram547_checked box27686_8_gram554_checked

def box27686_8_gram544 : Tree 12 := .split 2 0x98308073 1 7 (-41348115526886) box27686_8_gram545 box27686_8_gram546
theorem box27686_8_gram544_checked : box27686_8_gram544.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram543_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram544_run box27686_8_gram544_left_eq box27686_8_gram544_right_eq box27686_8_gram545_checked box27686_8_gram546_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
