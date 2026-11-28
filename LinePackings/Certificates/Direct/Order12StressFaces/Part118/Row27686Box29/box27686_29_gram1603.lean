module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram1603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1602_left.bind (run row27686Orientation.signs 2 0x847387a1))).map Grid.toRows)
private def box27686_29_gram1603_run0 : Option (Grid 12) := box27686_29_gram1603_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1603_run0_eq : (box27686_29_gram1602_left.bind (run row27686Orientation.signs 2 0x847387a1)) = box27686_29_gram1603_run0 := by decide +kernel

private theorem box27686_29_gram1603_run : box27686_29_gram1602_left.bind (run row27686Orientation.signs 2 0x847387a1) = box27686_29_gram1603_run0 :=
  box27686_29_gram1603_run0_eq

private def box27686_29_gram1603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1603_run0 0 0 1 7 (-40357871039510) false).map Grid.toRows)
private def box27686_29_gram1603_left : Option (Grid 12) := box27686_29_gram1603_leftRows.map Grid.ofRows
private theorem box27686_29_gram1603_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1603_run0 0 0 1 7 (-40357871039510) false = box27686_29_gram1603_left := by decide +kernel

private def box27686_29_gram1603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1603_run0 0 0 1 7 (-40357871039510) true).map Grid.toRows)
private def box27686_29_gram1603_right : Option (Grid 12) := box27686_29_gram1603_rightRows.map Grid.ofRows
private theorem box27686_29_gram1603_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1603_run0 0 0 1 7 (-40357871039510) true = box27686_29_gram1603_right := by decide +kernel

private def box27686_29_gram1604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1603_left.bind (run row27686Orientation.signs 22 0x8174817387a18490984081939031917497839183817387a1408184719831849091838173807387a184a1a471))).map Grid.toRows)
private def box27686_29_gram1604_run0 : Option (Grid 12) := box27686_29_gram1604_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1604_run0_eq : (box27686_29_gram1603_left.bind (run row27686Orientation.signs 22 0x8174817387a18490984081939031917497839183817387a1408184719831849091838173807387a184a1a471)) = box27686_29_gram1604_run0 := by decide +kernel

private theorem box27686_29_gram1604_run : box27686_29_gram1603_left.bind (run row27686Orientation.signs 22 0x8174817387a18490984081939031917497839183817387a1408184719831849091838173807387a184a1a471) = box27686_29_gram1604_run0 :=
  box27686_29_gram1604_run0_eq

def box27686_29_gram1604 : Tree 12 := .close 22 0x8174817387a18490984081939031917497839183817387a1408184719831849091838173807387a184a1a471
private theorem box27686_29_gram1604_checked : box27686_29_gram1604.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1603_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1604_run (by decide +kernel)

private def box27686_29_gram1605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1603_right.bind (run row27686Orientation.signs 8 0x76536372327063756175765375a17031))).map Grid.toRows)
private def box27686_29_gram1605_run0 : Option (Grid 12) := box27686_29_gram1605_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1605_run0_eq : (box27686_29_gram1603_right.bind (run row27686Orientation.signs 8 0x76536372327063756175765375a17031)) = box27686_29_gram1605_run0 := by decide +kernel

private theorem box27686_29_gram1605_run : box27686_29_gram1603_right.bind (run row27686Orientation.signs 8 0x76536372327063756175765375a17031) = box27686_29_gram1605_run0 :=
  box27686_29_gram1605_run0_eq

private def box27686_29_gram1605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1605_run0 0 0 3 7 (97735383607242) false).map Grid.toRows)
private def box27686_29_gram1605_left : Option (Grid 12) := box27686_29_gram1605_leftRows.map Grid.ofRows
private theorem box27686_29_gram1605_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1605_run0 0 0 3 7 (97735383607242) false = box27686_29_gram1605_left := by decide +kernel

private def box27686_29_gram1605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1605_run0 0 0 3 7 (97735383607242) true).map Grid.toRows)
private def box27686_29_gram1605_right : Option (Grid 12) := box27686_29_gram1605_rightRows.map Grid.ofRows
private theorem box27686_29_gram1605_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1605_run0 0 0 3 7 (97735383607242) true = box27686_29_gram1605_right := by decide +kernel

private def box27686_29_gram1606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1605_left.bind (run row27686Orientation.signs 15 0x6370b78381732173763232709830b3a8b0a8a07380736072a37153717031))).map Grid.toRows)
private def box27686_29_gram1606_run0 : Option (Grid 12) := box27686_29_gram1606_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1606_run0_eq : (box27686_29_gram1605_left.bind (run row27686Orientation.signs 15 0x6370b78381732173763232709830b3a8b0a8a07380736072a37153717031)) = box27686_29_gram1606_run0 := by decide +kernel

private theorem box27686_29_gram1606_run : box27686_29_gram1605_left.bind (run row27686Orientation.signs 15 0x6370b78381732173763232709830b3a8b0a8a07380736072a37153717031) = box27686_29_gram1606_run0 :=
  box27686_29_gram1606_run0_eq

private def box27686_29_gram1606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1606_run0 0 0 1 10 (57452483582381) false).map Grid.toRows)
private def box27686_29_gram1606_left : Option (Grid 12) := box27686_29_gram1606_leftRows.map Grid.ofRows
private theorem box27686_29_gram1606_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1606_run0 0 0 1 10 (57452483582381) false = box27686_29_gram1606_left := by decide +kernel

private def box27686_29_gram1606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1606_run0 0 0 1 10 (57452483582381) true).map Grid.toRows)
private def box27686_29_gram1606_right : Option (Grid 12) := box27686_29_gram1606_rightRows.map Grid.ofRows
private theorem box27686_29_gram1606_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1606_run0 0 0 1 10 (57452483582381) true = box27686_29_gram1606_right := by decide +kernel

private def box27686_29_gram1607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1606_left.bind (run row27686Orientation.signs 32 0x918398b0b0626087b285763285a163a8b297b5868073a65382a1b78192a0b18063708640b098b197608764a5978391838573827352738173a6539253b062763287a1b781a0814081537195419831849063706087a6756375b175a974b193a9839783918352738173a0738073765387a175a184a154a1a471a371a271))).map Grid.toRows)
private def box27686_29_gram1607_run0 : Option (Grid 12) := box27686_29_gram1607_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1607_run0_eq : (box27686_29_gram1606_left.bind (run row27686Orientation.signs 32 0x918398b0b0626087b285763285a163a8b297b5868073a65382a1b78192a0b18063708640b098b197608764a5978391838573827352738173a6539253b062763287a1b781a0814081537195419831849063706087a6756375b175a974b193a9839783918352738173a0738073765387a175a184a154a1a471a371a271)) = box27686_29_gram1607_run0 := by decide +kernel

private def box27686_29_gram1607_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1607_run0.bind (run row27686Orientation.signs 30 0x918398b0b0626087b285763285a163a8b297b5868073a65382a1b78192a0b18063708640b098b197608764a5978391838573827352738173a6539253))).map Grid.toRows)
private def box27686_29_gram1607_run32 : Option (Grid 12) := box27686_29_gram1607_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1607_run32_eq : (box27686_29_gram1607_run0.bind (run row27686Orientation.signs 30 0x918398b0b0626087b285763285a163a8b297b5868073a65382a1b78192a0b18063708640b098b197608764a5978391838573827352738173a6539253)) = box27686_29_gram1607_run32 := by decide +kernel

private theorem box27686_29_gram1607_run : box27686_29_gram1606_left.bind (run row27686Orientation.signs 62 0x918398b0b0626087b285763285a163a8b297b5868073a65382a1b78192a0b18063708640b098b197608764a5978391838573827352738173a6539253b062763287a1b781a0814081537195419831849063706087a6756375b175a974b193a9839783918352738173a0738073765387a175a184a154a1a471a371a271) = box27686_29_gram1607_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x918398b0b0626087b285763285a163a8b297b5868073a65382a1b78192a0b18063708640b098b197608764a5978391838573827352738173a6539253b062763287a1b781a0814081537195419831849063706087a6756375b175a974b193a9839783918352738173a0738073765387a175a184a154a1a471a371a271 box27686_29_gram1607_run0_eq (box27686_29_gram1607_run32_eq)

def box27686_29_gram1607 : Tree 12 := .close 62 0x918398b0b0626087b285763285a163a8b297b5868073a65382a1b78192a0b18063708640b098b197608764a5978391838573827352738173a6539253b062763287a1b781a0814081537195419831849063706087a6756375b175a974b193a9839783918352738173a0738073765387a175a184a154a1a471a371a271
private theorem box27686_29_gram1607_checked : box27686_29_gram1607.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1606_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1607_run (by decide +kernel)

private def box27686_29_gram1608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1606_right.bind (run row27686Orientation.signs 22 0x40819831849063709183817380736073763287a184a1637081736073763287a140816371617575a184a1a471))).map Grid.toRows)
private def box27686_29_gram1608_run0 : Option (Grid 12) := box27686_29_gram1608_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1608_run0_eq : (box27686_29_gram1606_right.bind (run row27686Orientation.signs 22 0x40819831849063709183817380736073763287a184a1637081736073763287a140816371617575a184a1a471)) = box27686_29_gram1608_run0 := by decide +kernel

private theorem box27686_29_gram1608_run : box27686_29_gram1606_right.bind (run row27686Orientation.signs 22 0x40819831849063709183817380736073763287a184a1637081736073763287a140816371617575a184a1a471) = box27686_29_gram1608_run0 :=
  box27686_29_gram1608_run0_eq

private def box27686_29_gram1608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1608_run0 0 0 1 7 (-34842497851675) false).map Grid.toRows)
private def box27686_29_gram1608_left : Option (Grid 12) := box27686_29_gram1608_leftRows.map Grid.ofRows
private theorem box27686_29_gram1608_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1608_run0 0 0 1 7 (-34842497851675) false = box27686_29_gram1608_left := by decide +kernel

private def box27686_29_gram1608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1608_run0 0 0 1 7 (-34842497851675) true).map Grid.toRows)
private def box27686_29_gram1608_right : Option (Grid 12) := box27686_29_gram1608_rightRows.map Grid.ofRows
private theorem box27686_29_gram1608_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1608_run0 0 0 1 7 (-34842497851675) true = box27686_29_gram1608_right := by decide +kernel

private def box27686_29_gram1609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1608_left.bind (run row27686Orientation.signs 32 0x98b69653984384715371437195416370864096b863a843a764a5a6759174978391838673817380736073a6536072763287a175a184a154a1a4715471a371637153717031))).map Grid.toRows)
private def box27686_29_gram1609_run0 : Option (Grid 12) := box27686_29_gram1609_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1609_run0_eq : (box27686_29_gram1608_left.bind (run row27686Orientation.signs 32 0x98b69653984384715371437195416370864096b863a843a764a5a6759174978391838673817380736073a6536072763287a175a184a154a1a4715471a371637153717031)) = box27686_29_gram1609_run0 := by decide +kernel

private def box27686_29_gram1609_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1609_run0.bind (run row27686Orientation.signs 2 0x98b69653))).map Grid.toRows)
private def box27686_29_gram1609_run32 : Option (Grid 12) := box27686_29_gram1609_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1609_run32_eq : (box27686_29_gram1609_run0.bind (run row27686Orientation.signs 2 0x98b69653)) = box27686_29_gram1609_run32 := by decide +kernel

private theorem box27686_29_gram1609_run : box27686_29_gram1608_left.bind (run row27686Orientation.signs 34 0x98b69653984384715371437195416370864096b863a843a764a5a6759174978391838673817380736073a6536072763287a175a184a154a1a4715471a371637153717031) = box27686_29_gram1609_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x98b69653984384715371437195416370864096b863a843a764a5a6759174978391838673817380736073a6536072763287a175a184a154a1a4715471a371637153717031 box27686_29_gram1609_run0_eq (box27686_29_gram1609_run32_eq)

def box27686_29_gram1609 : Tree 12 := .close 34 0x98b69653984384715371437195416370864096b863a843a764a5a6759174978391838673817380736073a6536072763287a175a184a154a1a4715471a371637153717031
private theorem box27686_29_gram1609_checked : box27686_29_gram1609.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1608_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1609_run (by decide +kernel)

private def box27686_29_gram1610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1608_right.bind (run row27686Orientation.signs 32 0x82b992b8b29898b682b6b2858673857382739253763287a19541983192a06370964096b863a8b2976087b58664a5a675a9749183867381738073a653763287a1b781408154715371a2719831903192a021a06370327063a8b1976087a675b175a983978391838673857352738173a0738073a6536072763287a175a184a1a471a37163715371a2717031))).map Grid.toRows)
private def box27686_29_gram1610_run0 : Option (Grid 12) := box27686_29_gram1610_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1610_run0_eq : (box27686_29_gram1608_right.bind (run row27686Orientation.signs 32 0x82b992b8b29898b682b6b2858673857382739253763287a19541983192a06370964096b863a8b2976087b58664a5a675a9749183867381738073a653763287a1b781408154715371a2719831903192a021a06370327063a8b1976087a675b175a983978391838673857352738173a0738073a6536072763287a175a184a1a471a37163715371a2717031)) = box27686_29_gram1610_run0 := by decide +kernel

private def box27686_29_gram1610_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1610_run0.bind (run row27686Orientation.signs 32 0x82b992b8b29898b682b6b2858673857382739253763287a19541983192a06370964096b863a8b2976087b58664a5a675a9749183867381738073a653763287a1b781408154715371a271))).map Grid.toRows)
private def box27686_29_gram1610_run32 : Option (Grid 12) := box27686_29_gram1610_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1610_run32_eq : (box27686_29_gram1610_run0.bind (run row27686Orientation.signs 32 0x82b992b8b29898b682b6b2858673857382739253763287a19541983192a06370964096b863a8b2976087b58664a5a675a9749183867381738073a653763287a1b781408154715371a271)) = box27686_29_gram1610_run32 := by decide +kernel

private def box27686_29_gram1610_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1610_run32.bind (run row27686Orientation.signs 5 0x82b992b8b29898b682b6))).map Grid.toRows)
private def box27686_29_gram1610_run64 : Option (Grid 12) := box27686_29_gram1610_run64Rows.map Grid.ofRows
private theorem box27686_29_gram1610_run64_eq : (box27686_29_gram1610_run32.bind (run row27686Orientation.signs 5 0x82b992b8b29898b682b6)) = box27686_29_gram1610_run64 := by decide +kernel

private theorem box27686_29_gram1610_run : box27686_29_gram1608_right.bind (run row27686Orientation.signs 69 0x82b992b8b29898b682b6b2858673857382739253763287a19541983192a06370964096b863a8b2976087b58664a5a675a9749183867381738073a653763287a1b781408154715371a2719831903192a021a06370327063a8b1976087a675b175a983978391838673857352738173a0738073a6536072763287a175a184a1a471a37163715371a2717031) = box27686_29_gram1610_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x82b992b8b29898b682b6b2858673857382739253763287a19541983192a06370964096b863a8b2976087b58664a5a675a9749183867381738073a653763287a1b781408154715371a2719831903192a021a06370327063a8b1976087a675b175a983978391838673857352738173a0738073a6536072763287a175a184a1a471a37163715371a2717031 box27686_29_gram1610_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x82b992b8b29898b682b6b2858673857382739253763287a19541983192a06370964096b863a8b2976087b58664a5a675a9749183867381738073a653763287a1b781408154715371a271 box27686_29_gram1610_run32_eq (box27686_29_gram1610_run64_eq))

def box27686_29_gram1610 : Tree 12 := .close 69 0x82b992b8b29898b682b6b2858673857382739253763287a19541983192a06370964096b863a8b2976087b58664a5a675a9749183867381738073a653763287a1b781408154715371a2719831903192a021a06370327063a8b1976087a675b175a983978391838673857352738173a0738073a6536072763287a175a184a1a471a37163715371a2717031
private theorem box27686_29_gram1610_checked : box27686_29_gram1610.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1608_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1610_run (by decide +kernel)

def box27686_29_gram1608 : Tree 12 := .split 22 0x40819831849063709183817380736073763287a184a1637081736073763287a140816371617575a184a1a471 1 7 (-34842497851675) box27686_29_gram1609 box27686_29_gram1610
private theorem box27686_29_gram1608_checked : box27686_29_gram1608.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1606_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1608_run box27686_29_gram1608_left_eq box27686_29_gram1608_right_eq box27686_29_gram1609_checked box27686_29_gram1610_checked

def box27686_29_gram1606 : Tree 12 := .split 15 0x6370b78381732173763232709830b3a8b0a8a07380736072a37153717031 1 10 (57452483582381) box27686_29_gram1607 box27686_29_gram1608
private theorem box27686_29_gram1606_checked : box27686_29_gram1606.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1605_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1606_run box27686_29_gram1606_left_eq box27686_29_gram1606_right_eq box27686_29_gram1607_checked box27686_29_gram1608_checked

private def box27686_29_gram1611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1605_right.bind (run row27686Orientation.signs 32 0xb1806370b098b297b197978391838573817380736073763287a182a1b78192a0b1806370b0a9b098b197807360737632b781a081a971a27198319031b1806370b0a9b098b193b7839783918381732173763287a198313270b3a8b0a8a98391838173a07380736072a371637153717031))).map Grid.toRows)
private def box27686_29_gram1611_run0 : Option (Grid 12) := box27686_29_gram1611_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1611_run0_eq : (box27686_29_gram1605_right.bind (run row27686Orientation.signs 32 0xb1806370b098b297b197978391838573817380736073763287a182a1b78192a0b1806370b0a9b098b197807360737632b781a081a971a27198319031b1806370b0a9b098b193b7839783918381732173763287a198313270b3a8b0a8a98391838173a07380736072a371637153717031)) = box27686_29_gram1611_run0 := by decide +kernel

private def box27686_29_gram1611_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1611_run0.bind (run row27686Orientation.signs 24 0xb1806370b098b297b197978391838573817380736073763287a182a1b78192a0b1806370b0a9b098b197807360737632))).map Grid.toRows)
private def box27686_29_gram1611_run32 : Option (Grid 12) := box27686_29_gram1611_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1611_run32_eq : (box27686_29_gram1611_run0.bind (run row27686Orientation.signs 24 0xb1806370b098b297b197978391838573817380736073763287a182a1b78192a0b1806370b0a9b098b197807360737632)) = box27686_29_gram1611_run32 := by decide +kernel

private theorem box27686_29_gram1611_run : box27686_29_gram1605_right.bind (run row27686Orientation.signs 56 0xb1806370b098b297b197978391838573817380736073763287a182a1b78192a0b1806370b0a9b098b197807360737632b781a081a971a27198319031b1806370b0a9b098b193b7839783918381732173763287a198313270b3a8b0a8a98391838173a07380736072a371637153717031) = box27686_29_gram1611_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0xb1806370b098b297b197978391838573817380736073763287a182a1b78192a0b1806370b0a9b098b197807360737632b781a081a971a27198319031b1806370b0a9b098b193b7839783918381732173763287a198313270b3a8b0a8a98391838173a07380736072a371637153717031 box27686_29_gram1611_run0_eq (box27686_29_gram1611_run32_eq)

private def box27686_29_gram1611_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1611_run32 0 0 1 10 (57452483582381) false).map Grid.toRows)
private def box27686_29_gram1611_left : Option (Grid 12) := box27686_29_gram1611_leftRows.map Grid.ofRows
private theorem box27686_29_gram1611_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1611_run32 0 0 1 10 (57452483582381) false = box27686_29_gram1611_left := by decide +kernel

private def box27686_29_gram1611_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1611_run32 0 0 1 10 (57452483582381) true).map Grid.toRows)
private def box27686_29_gram1611_right : Option (Grid 12) := box27686_29_gram1611_rightRows.map Grid.ofRows
private theorem box27686_29_gram1611_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1611_run32 0 0 1 10 (57452483582381) true = box27686_29_gram1611_right := by decide +kernel

private def box27686_29_gram1612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1611_left.bind (run row27686Orientation.signs 32 0x98b0b062b281b180218060b8b098b19782b6b2855273b06285a1b781b28153719831b180b297b1976087b58697839183867385738273817380737653b06287a185a175a1b781))).map Grid.toRows)
private def box27686_29_gram1612_run0 : Option (Grid 12) := box27686_29_gram1612_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1612_run0_eq : (box27686_29_gram1611_left.bind (run row27686Orientation.signs 32 0x98b0b062b281b180218060b8b098b19782b6b2855273b06285a1b781b28153719831b180b297b1976087b58697839183867385738273817380737653b06287a185a175a1b781)) = box27686_29_gram1612_run0 := by decide +kernel

private def box27686_29_gram1612_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1612_run0.bind (run row27686Orientation.signs 3 0x98b0b062b281))).map Grid.toRows)
private def box27686_29_gram1612_run32 : Option (Grid 12) := box27686_29_gram1612_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1612_run32_eq : (box27686_29_gram1612_run0.bind (run row27686Orientation.signs 3 0x98b0b062b281)) = box27686_29_gram1612_run32 := by decide +kernel

private theorem box27686_29_gram1612_run : box27686_29_gram1611_left.bind (run row27686Orientation.signs 35 0x98b0b062b281b180218060b8b098b19782b6b2855273b06285a1b781b28153719831b180b297b1976087b58697839183867385738273817380737653b06287a185a175a1b781) = box27686_29_gram1612_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x98b0b062b281b180218060b8b098b19782b6b2855273b06285a1b781b28153719831b180b297b1976087b58697839183867385738273817380737653b06287a185a175a1b781 box27686_29_gram1612_run0_eq (box27686_29_gram1612_run32_eq)

def box27686_29_gram1612 : Tree 12 := .close 35 0x98b0b062b281b180218060b8b098b19782b6b2855273b06285a1b781b28153719831b180b297b1976087b58697839183867385738273817380737653b06287a185a175a1b781
private theorem box27686_29_gram1612_checked : box27686_29_gram1612.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1611_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1612_run (by decide +kernel)

private def box27686_29_gram1613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1611_right.bind (run row27686Orientation.signs 32 0xb490b48080b9b0a990b8b062b2a08490ba8060b8b0624081ba71a271b780b180218060b8b19782b6b285b062b781b281b180b098b19782b6b58697839183867382735273817380736073b062763287a185a184a1b781b2816371537198319031b180b297b19761759783918382738173a0738073b06287a175a182a1b781a471a371))).map Grid.toRows)
private def box27686_29_gram1613_run0 : Option (Grid 12) := box27686_29_gram1613_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1613_run0_eq : (box27686_29_gram1611_right.bind (run row27686Orientation.signs 32 0xb490b48080b9b0a990b8b062b2a08490ba8060b8b0624081ba71a271b780b180218060b8b19782b6b285b062b781b281b180b098b19782b6b58697839183867382735273817380736073b062763287a185a184a1b781b2816371537198319031b180b297b19761759783918382738173a0738073b06287a175a182a1b781a471a371)) = box27686_29_gram1613_run0 := by decide +kernel

private def box27686_29_gram1613_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1613_run0.bind (run row27686Orientation.signs 32 0xb490b48080b9b0a990b8b062b2a08490ba8060b8b0624081ba71a271b780b180218060b8b19782b6b285b062b781b281b180b098b19782b6b5869783918386738273))).map Grid.toRows)
private def box27686_29_gram1613_run32 : Option (Grid 12) := box27686_29_gram1613_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1613_run32_eq : (box27686_29_gram1613_run0.bind (run row27686Orientation.signs 32 0xb490b48080b9b0a990b8b062b2a08490ba8060b8b0624081ba71a271b780b180218060b8b19782b6b285b062b781b281b180b098b19782b6b5869783918386738273)) = box27686_29_gram1613_run32 := by decide +kernel

private def box27686_29_gram1613_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1613_run32.bind (run row27686Orientation.signs 1 0xb490))).map Grid.toRows)
private def box27686_29_gram1613_run64 : Option (Grid 12) := box27686_29_gram1613_run64Rows.map Grid.ofRows
private theorem box27686_29_gram1613_run64_eq : (box27686_29_gram1613_run32.bind (run row27686Orientation.signs 1 0xb490)) = box27686_29_gram1613_run64 := by decide +kernel

private theorem box27686_29_gram1613_run : box27686_29_gram1611_right.bind (run row27686Orientation.signs 65 0xb490b48080b9b0a990b8b062b2a08490ba8060b8b0624081ba71a271b780b180218060b8b19782b6b285b062b781b281b180b098b19782b6b58697839183867382735273817380736073b062763287a185a184a1b781b2816371537198319031b180b297b19761759783918382738173a0738073b06287a175a182a1b781a471a371) = box27686_29_gram1613_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0xb490b48080b9b0a990b8b062b2a08490ba8060b8b0624081ba71a271b780b180218060b8b19782b6b285b062b781b281b180b098b19782b6b58697839183867382735273817380736073b062763287a185a184a1b781b2816371537198319031b180b297b19761759783918382738173a0738073b06287a175a182a1b781a471a371 box27686_29_gram1613_run0_eq (run_from_eq row27686Orientation.signs 32 1 0xb490b48080b9b0a990b8b062b2a08490ba8060b8b0624081ba71a271b780b180218060b8b19782b6b285b062b781b281b180b098b19782b6b5869783918386738273 box27686_29_gram1613_run32_eq (box27686_29_gram1613_run64_eq))

def box27686_29_gram1613 : Tree 12 := .close 65 0xb490b48080b9b0a990b8b062b2a08490ba8060b8b0624081ba71a271b780b180218060b8b19782b6b285b062b781b281b180b098b19782b6b58697839183867382735273817380736073b062763287a185a184a1b781b2816371537198319031b180b297b19761759783918382738173a0738073b06287a175a182a1b781a471a371
private theorem box27686_29_gram1613_checked : box27686_29_gram1613.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1611_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1613_run (by decide +kernel)

def box27686_29_gram1611 : Tree 12 := .split 56 0xb1806370b098b297b197978391838573817380736073763287a182a1b78192a0b1806370b0a9b098b197807360737632b781a081a971a27198319031b1806370b0a9b098b193b7839783918381732173763287a198313270b3a8b0a8a98391838173a07380736072a371637153717031 1 10 (57452483582381) box27686_29_gram1612 box27686_29_gram1613
private theorem box27686_29_gram1611_checked : box27686_29_gram1611.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1605_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1611_run box27686_29_gram1611_left_eq box27686_29_gram1611_right_eq box27686_29_gram1612_checked box27686_29_gram1613_checked

def box27686_29_gram1605 : Tree 12 := .split 8 0x76536372327063756175765375a17031 3 7 (97735383607242) box27686_29_gram1606 box27686_29_gram1611
private theorem box27686_29_gram1605_checked : box27686_29_gram1605.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1603_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1605_run box27686_29_gram1605_left_eq box27686_29_gram1605_right_eq box27686_29_gram1606_checked box27686_29_gram1611_checked

def box27686_29_gram1603 : Tree 12 := .split 2 0x847387a1 1 7 (-40357871039510) box27686_29_gram1604 box27686_29_gram1605
theorem box27686_29_gram1603_checked : box27686_29_gram1603.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1602_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1603_run box27686_29_gram1603_left_eq box27686_29_gram1603_right_eq box27686_29_gram1604_checked box27686_29_gram1605_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
