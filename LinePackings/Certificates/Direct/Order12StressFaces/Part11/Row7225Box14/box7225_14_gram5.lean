module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box14.Bounds

/-! # Gram checks for row 7225 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box7225_14_gram5_run : box7225_14_gram4_left.bind (run row7225Orientation.signs 0 0x0) = box7225_14_gram4_left :=
  run_from_zero row7225Orientation.signs 0 box7225_14_gram4_left

private def box7225_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram4_left 0 0 3 5 (-73916127129659) false).map Grid.toRows)
private def box7225_14_gram5_left : Option (Grid 12) := box7225_14_gram5_leftRows.map Grid.ofRows
private theorem box7225_14_gram5_left_eq : splitChild? row7225Orientation.signs box7225_14_gram4_left 0 0 3 5 (-73916127129659) false = box7225_14_gram5_left := by decide +kernel

private def box7225_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram4_left 0 0 3 5 (-73916127129659) true).map Grid.toRows)
private def box7225_14_gram5_right : Option (Grid 12) := box7225_14_gram5_rightRows.map Grid.ofRows
private theorem box7225_14_gram5_right_eq : splitChild? row7225Orientation.signs box7225_14_gram4_left 0 0 3 5 (-73916127129659) true = box7225_14_gram5_right := by decide +kernel

private def box7225_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram5_left.bind (run row7225Orientation.signs 3 0x758351835163))).map Grid.toRows)
private def box7225_14_gram6_run0 : Option (Grid 12) := box7225_14_gram6_run0Rows.map Grid.ofRows
private theorem box7225_14_gram6_run0_eq : (box7225_14_gram5_left.bind (run row7225Orientation.signs 3 0x758351835163)) = box7225_14_gram6_run0 := by decide +kernel

private theorem box7225_14_gram6_run : box7225_14_gram5_left.bind (run row7225Orientation.signs 3 0x758351835163) = box7225_14_gram6_run0 :=
  box7225_14_gram6_run0_eq

private def box7225_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram6_run0 0 0 3 10 (-69601080167935) false).map Grid.toRows)
private def box7225_14_gram6_left : Option (Grid 12) := box7225_14_gram6_leftRows.map Grid.ofRows
private theorem box7225_14_gram6_left_eq : splitChild? row7225Orientation.signs box7225_14_gram6_run0 0 0 3 10 (-69601080167935) false = box7225_14_gram6_left := by decide +kernel

private def box7225_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram6_run0 0 0 3 10 (-69601080167935) true).map Grid.toRows)
private def box7225_14_gram6_right : Option (Grid 12) := box7225_14_gram6_rightRows.map Grid.ofRows
private theorem box7225_14_gram6_right_eq : splitChild? row7225Orientation.signs box7225_14_gram6_run0 0 0 3 10 (-69601080167935) true = box7225_14_gram6_right := by decide +kernel

private def box7225_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram6_left.bind (run row7225Orientation.signs 7 0xa873a853875353a7a38575a3a873))).map Grid.toRows)
private def box7225_14_gram7_run0 : Option (Grid 12) := box7225_14_gram7_run0Rows.map Grid.ofRows
private theorem box7225_14_gram7_run0_eq : (box7225_14_gram6_left.bind (run row7225Orientation.signs 7 0xa873a853875353a7a38575a3a873)) = box7225_14_gram7_run0 := by decide +kernel

private theorem box7225_14_gram7_run : box7225_14_gram6_left.bind (run row7225Orientation.signs 7 0xa873a853875353a7a38575a3a873) = box7225_14_gram7_run0 :=
  box7225_14_gram7_run0_eq

def box7225_14_gram7 : Tree 12 := .close 7 0xa873a853875353a7a38575a3a873
private theorem box7225_14_gram7_checked : box7225_14_gram7.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box7225_14_gram7_run (by decide +kernel)

private theorem box7225_14_gram8_run : box7225_14_gram6_right.bind (run row7225Orientation.signs 0 0x0) = box7225_14_gram6_right :=
  run_from_zero row7225Orientation.signs 0 box7225_14_gram6_right

private def box7225_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram6_right 0 0 0 5 (66651951537776) false).map Grid.toRows)
private def box7225_14_gram8_left : Option (Grid 12) := box7225_14_gram8_leftRows.map Grid.ofRows
private theorem box7225_14_gram8_left_eq : splitChild? row7225Orientation.signs box7225_14_gram6_right 0 0 0 5 (66651951537776) false = box7225_14_gram8_left := by decide +kernel

private def box7225_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram6_right 0 0 0 5 (66651951537776) true).map Grid.toRows)
private def box7225_14_gram8_right : Option (Grid 12) := box7225_14_gram8_rightRows.map Grid.ofRows
private theorem box7225_14_gram8_right_eq : splitChild? row7225Orientation.signs box7225_14_gram6_right 0 0 0 5 (66651951537776) true = box7225_14_gram8_right := by decide +kernel

private def box7225_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram8_left.bind (run row7225Orientation.signs 6 0x513053105183503151705310))).map Grid.toRows)
private def box7225_14_gram9_run0 : Option (Grid 12) := box7225_14_gram9_run0Rows.map Grid.ofRows
private theorem box7225_14_gram9_run0_eq : (box7225_14_gram8_left.bind (run row7225Orientation.signs 6 0x513053105183503151705310)) = box7225_14_gram9_run0 := by decide +kernel

private theorem box7225_14_gram9_run : box7225_14_gram8_left.bind (run row7225Orientation.signs 6 0x513053105183503151705310) = box7225_14_gram9_run0 :=
  box7225_14_gram9_run0_eq

def box7225_14_gram9 : Tree 12 := .close 6 0x513053105183503151705310
private theorem box7225_14_gram9_checked : box7225_14_gram9.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box7225_14_gram9_run (by decide +kernel)

private theorem box7225_14_gram10_run : box7225_14_gram8_right.bind (run row7225Orientation.signs 0 0x0) = box7225_14_gram8_right :=
  run_from_zero row7225Orientation.signs 0 box7225_14_gram8_right

private def box7225_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram8_right 0 0 3 5 (-96485009565134) false).map Grid.toRows)
private def box7225_14_gram10_left : Option (Grid 12) := box7225_14_gram10_leftRows.map Grid.ofRows
private theorem box7225_14_gram10_left_eq : splitChild? row7225Orientation.signs box7225_14_gram8_right 0 0 3 5 (-96485009565134) false = box7225_14_gram10_left := by decide +kernel

private def box7225_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram8_right 0 0 3 5 (-96485009565134) true).map Grid.toRows)
private def box7225_14_gram10_right : Option (Grid 12) := box7225_14_gram10_rightRows.map Grid.ofRows
private theorem box7225_14_gram10_right_eq : splitChild? row7225Orientation.signs box7225_14_gram8_right 0 0 3 5 (-96485009565134) true = box7225_14_gram10_right := by decide +kernel

private def box7225_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram10_left.bind (run row7225Orientation.signs 32 0xb56454a354b1b561b45164514351b541658064b5b165b19454a3b571b4514351b5865186b165916581658065b19454a3b57143516580b480b870865096b895b854a6b5865486b08650868465b1659165b0658065a65386536481b571643140316580b870431095b8b086b165b065b571b071a631653184318031603140314310b165a153815361534051653196b8b8a7b5a7b18775837183518386735163a85387536453))).map Grid.toRows)
private def box7225_14_gram11_run0 : Option (Grid 12) := box7225_14_gram11_run0Rows.map Grid.ofRows
private theorem box7225_14_gram11_run0_eq : (box7225_14_gram10_left.bind (run row7225Orientation.signs 32 0xb56454a354b1b561b45164514351b541658064b5b165b19454a3b571b4514351b5865186b165916581658065b19454a3b57143516580b480b870865096b895b854a6b5865486b08650868465b1659165b0658065a65386536481b571643140316580b870431095b8b086b165b065b571b071a631653184318031603140314310b165a153815361534051653196b8b8a7b5a7b18775837183518386735163a85387536453)) = box7225_14_gram11_run0 := by decide +kernel

private def box7225_14_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram11_run0.bind (run row7225Orientation.signs 32 0xb56454a354b1b561b45164514351b541658064b5b165b19454a3b571b4514351b5865186b165916581658065b19454a3b57143516580b480b870865096b895b854a6b5865486b08650868465b1659165b0658065a65386536481b571643140316580b870))).map Grid.toRows)
private def box7225_14_gram11_run32 : Option (Grid 12) := box7225_14_gram11_run32Rows.map Grid.ofRows
private theorem box7225_14_gram11_run32_eq : (box7225_14_gram11_run0.bind (run row7225Orientation.signs 32 0xb56454a354b1b561b45164514351b541658064b5b165b19454a3b571b4514351b5865186b165916581658065b19454a3b57143516580b480b870865096b895b854a6b5865486b08650868465b1659165b0658065a65386536481b571643140316580b870)) = box7225_14_gram11_run32 := by decide +kernel

private def box7225_14_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram11_run32.bind (run row7225Orientation.signs 18 0xb56454a354b1b561b45164514351b541658064b5b165b19454a3b571b4514351b5865186))).map Grid.toRows)
private def box7225_14_gram11_run64 : Option (Grid 12) := box7225_14_gram11_run64Rows.map Grid.ofRows
private theorem box7225_14_gram11_run64_eq : (box7225_14_gram11_run32.bind (run row7225Orientation.signs 18 0xb56454a354b1b561b45164514351b541658064b5b165b19454a3b571b4514351b5865186)) = box7225_14_gram11_run64 := by decide +kernel

private theorem box7225_14_gram11_run : box7225_14_gram10_left.bind (run row7225Orientation.signs 82 0xb56454a354b1b561b45164514351b541658064b5b165b19454a3b571b4514351b5865186b165916581658065b19454a3b57143516580b480b870865096b895b854a6b5865486b08650868465b1659165b0658065a65386536481b571643140316580b870431095b8b086b165b065b571b071a631653184318031603140314310b165a153815361534051653196b8b8a7b5a7b18775837183518386735163a85387536453) = box7225_14_gram11_run64 :=
  run_from_eq row7225Orientation.signs 32 50 0xb56454a354b1b561b45164514351b541658064b5b165b19454a3b571b4514351b5865186b165916581658065b19454a3b57143516580b480b870865096b895b854a6b5865486b08650868465b1659165b0658065a65386536481b571643140316580b870431095b8b086b165b065b571b071a631653184318031603140314310b165a153815361534051653196b8b8a7b5a7b18775837183518386735163a85387536453 box7225_14_gram11_run0_eq (run_from_eq row7225Orientation.signs 32 18 0xb56454a354b1b561b45164514351b541658064b5b165b19454a3b571b4514351b5865186b165916581658065b19454a3b57143516580b480b870865096b895b854a6b5865486b08650868465b1659165b0658065a65386536481b571643140316580b870 box7225_14_gram11_run32_eq (box7225_14_gram11_run64_eq))

def box7225_14_gram11 : Tree 12 := .close 82 0xb56454a354b1b561b45164514351b541658064b5b165b19454a3b571b4514351b5865186b165916581658065b19454a3b57143516580b480b870865096b895b854a6b5865486b08650868465b1659165b0658065a65386536481b571643140316580b870431095b8b086b165b065b571b071a631653184318031603140314310b165a153815361534051653196b8b8a7b5a7b18775837183518386735163a85387536453
private theorem box7225_14_gram11_checked : box7225_14_gram11.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box7225_14_gram11_run (by decide +kernel)

private def box7225_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram10_right.bind (run row7225Orientation.signs 2 0x51838153))).map Grid.toRows)
private def box7225_14_gram12_run0 : Option (Grid 12) := box7225_14_gram12_run0Rows.map Grid.ofRows
private theorem box7225_14_gram12_run0_eq : (box7225_14_gram10_right.bind (run row7225Orientation.signs 2 0x51838153)) = box7225_14_gram12_run0 := by decide +kernel

private theorem box7225_14_gram12_run : box7225_14_gram10_right.bind (run row7225Orientation.signs 2 0x51838153) = box7225_14_gram12_run0 :=
  box7225_14_gram12_run0_eq

private def box7225_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram12_run0 0 0 3 10 (-49189721213323) false).map Grid.toRows)
private def box7225_14_gram12_left : Option (Grid 12) := box7225_14_gram12_leftRows.map Grid.ofRows
private theorem box7225_14_gram12_left_eq : splitChild? row7225Orientation.signs box7225_14_gram12_run0 0 0 3 10 (-49189721213323) false = box7225_14_gram12_left := by decide +kernel

private def box7225_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram12_run0 0 0 3 10 (-49189721213323) true).map Grid.toRows)
private def box7225_14_gram12_right : Option (Grid 12) := box7225_14_gram12_rightRows.map Grid.ofRows
private theorem box7225_14_gram12_right_eq : splitChild? row7225Orientation.signs box7225_14_gram12_run0 0 0 3 10 (-49189721213323) true = box7225_14_gram12_right := by decide +kernel

private def box7225_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram12_left.bind (run row7225Orientation.signs 32 0xb561b54154a6518664b5b465b165b19454a361838673a6539172648192717261725184316431432154a09780b58075806580b480517021704210321090a8b8a7a08784a6b586b086a865768371836183a08370836083867381738073a653b071765172514251405190418431643150314031652151702170875043109286b165916571837083a873b5738073815372514051a631503165217580517096b8b8a7b187708587a375a364a3a183a873a673a853))).map Grid.toRows)
private def box7225_14_gram13_run0 : Option (Grid 12) := box7225_14_gram13_run0Rows.map Grid.ofRows
private theorem box7225_14_gram13_run0_eq : (box7225_14_gram12_left.bind (run row7225Orientation.signs 32 0xb561b54154a6518664b5b465b165b19454a361838673a6539172648192717261725184316431432154a09780b58075806580b480517021704210321090a8b8a7a08784a6b586b086a865768371836183a08370836083867381738073a653b071765172514251405190418431643150314031652151702170875043109286b165916571837083a873b5738073815372514051a631503165217580517096b8b8a7b187708587a375a364a3a183a873a673a853)) = box7225_14_gram13_run0 := by decide +kernel

private def box7225_14_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram13_run0.bind (run row7225Orientation.signs 32 0xb561b54154a6518664b5b465b165b19454a361838673a6539172648192717261725184316431432154a09780b58075806580b480517021704210321090a8b8a7a08784a6b586b086a865768371836183a08370836083867381738073a653b071765172514251405190418431643150314031))).map Grid.toRows)
private def box7225_14_gram13_run32 : Option (Grid 12) := box7225_14_gram13_run32Rows.map Grid.ofRows
private theorem box7225_14_gram13_run32_eq : (box7225_14_gram13_run0.bind (run row7225Orientation.signs 32 0xb561b54154a6518664b5b465b165b19454a361838673a6539172648192717261725184316431432154a09780b58075806580b480517021704210321090a8b8a7a08784a6b586b086a865768371836183a08370836083867381738073a653b071765172514251405190418431643150314031)) = box7225_14_gram13_run32 := by decide +kernel

private def box7225_14_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram13_run32.bind (run row7225Orientation.signs 25 0xb561b54154a6518664b5b465b165b19454a361838673a6539172648192717261725184316431432154a09780b58075806580))).map Grid.toRows)
private def box7225_14_gram13_run64 : Option (Grid 12) := box7225_14_gram13_run64Rows.map Grid.ofRows
private theorem box7225_14_gram13_run64_eq : (box7225_14_gram13_run32.bind (run row7225Orientation.signs 25 0xb561b54154a6518664b5b465b165b19454a361838673a6539172648192717261725184316431432154a09780b58075806580)) = box7225_14_gram13_run64 := by decide +kernel

private theorem box7225_14_gram13_run : box7225_14_gram12_left.bind (run row7225Orientation.signs 89 0xb561b54154a6518664b5b465b165b19454a361838673a6539172648192717261725184316431432154a09780b58075806580b480517021704210321090a8b8a7a08784a6b586b086a865768371836183a08370836083867381738073a653b071765172514251405190418431643150314031652151702170875043109286b165916571837083a873b5738073815372514051a631503165217580517096b8b8a7b187708587a375a364a3a183a873a673a853) = box7225_14_gram13_run64 :=
  run_from_eq row7225Orientation.signs 32 57 0xb561b54154a6518664b5b465b165b19454a361838673a6539172648192717261725184316431432154a09780b58075806580b480517021704210321090a8b8a7a08784a6b586b086a865768371836183a08370836083867381738073a653b071765172514251405190418431643150314031652151702170875043109286b165916571837083a873b5738073815372514051a631503165217580517096b8b8a7b187708587a375a364a3a183a873a673a853 box7225_14_gram13_run0_eq (run_from_eq row7225Orientation.signs 32 25 0xb561b54154a6518664b5b465b165b19454a361838673a6539172648192717261725184316431432154a09780b58075806580b480517021704210321090a8b8a7a08784a6b586b086a865768371836183a08370836083867381738073a653b071765172514251405190418431643150314031 box7225_14_gram13_run32_eq (box7225_14_gram13_run64_eq))

def box7225_14_gram13 : Tree 12 := .close 89 0xb561b54154a6518664b5b465b165b19454a361838673a6539172648192717261725184316431432154a09780b58075806580b480517021704210321090a8b8a7a08784a6b586b086a865768371836183a08370836083867381738073a653b071765172514251405190418431643150314031652151702170875043109286b165916571837083a873b5738073815372514051a631503165217580517096b8b8a7b187708587a375a364a3a183a873a673a853
private theorem box7225_14_gram13_checked : box7225_14_gram13.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box7225_14_gram13_run (by decide +kernel)

private theorem box7225_14_gram14_run : box7225_14_gram12_right.bind (run row7225Orientation.signs 0 0x0) = box7225_14_gram12_right :=
  run_from_zero row7225Orientation.signs 0 box7225_14_gram12_right

private def box7225_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram12_right 0 0 0 5 (85588746177309) false).map Grid.toRows)
private def box7225_14_gram14_left : Option (Grid 12) := box7225_14_gram14_leftRows.map Grid.ofRows
private theorem box7225_14_gram14_left_eq : splitChild? row7225Orientation.signs box7225_14_gram12_right 0 0 0 5 (85588746177309) false = box7225_14_gram14_left := by decide +kernel

private def box7225_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram12_right 0 0 0 5 (85588746177309) true).map Grid.toRows)
private def box7225_14_gram14_right : Option (Grid 12) := box7225_14_gram14_rightRows.map Grid.ofRows
private theorem box7225_14_gram14_right_eq : splitChild? row7225Orientation.signs box7225_14_gram12_right 0 0 0 5 (85588746177309) true = box7225_14_gram14_right := by decide +kernel

private def box7225_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram14_left.bind (run row7225Orientation.signs 1 0x5130))).map Grid.toRows)
private def box7225_14_gram15_run0 : Option (Grid 12) := box7225_14_gram15_run0Rows.map Grid.ofRows
private theorem box7225_14_gram15_run0_eq : (box7225_14_gram14_left.bind (run row7225Orientation.signs 1 0x5130)) = box7225_14_gram15_run0 := by decide +kernel

private theorem box7225_14_gram15_run : box7225_14_gram14_left.bind (run row7225Orientation.signs 1 0x5130) = box7225_14_gram15_run0 :=
  box7225_14_gram15_run0_eq

def box7225_14_gram15 : Tree 12 := .close 1 0x5130
private theorem box7225_14_gram15_checked : box7225_14_gram15.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box7225_14_gram15_run (by decide +kernel)

private def box7225_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram14_right.bind (run row7225Orientation.signs 1 0x4051))).map Grid.toRows)
private def box7225_14_gram16_run0 : Option (Grid 12) := box7225_14_gram16_run0Rows.map Grid.ofRows
private theorem box7225_14_gram16_run0_eq : (box7225_14_gram14_right.bind (run row7225Orientation.signs 1 0x4051)) = box7225_14_gram16_run0 := by decide +kernel

private theorem box7225_14_gram16_run : box7225_14_gram14_right.bind (run row7225Orientation.signs 1 0x4051) = box7225_14_gram16_run0 :=
  box7225_14_gram16_run0_eq

private def box7225_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram16_run0 0 0 3 5 (-85200568347397) false).map Grid.toRows)
private def box7225_14_gram16_left : Option (Grid 12) := box7225_14_gram16_leftRows.map Grid.ofRows
private theorem box7225_14_gram16_left_eq : splitChild? row7225Orientation.signs box7225_14_gram16_run0 0 0 3 5 (-85200568347397) false = box7225_14_gram16_left := by decide +kernel

private def box7225_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram16_run0 0 0 3 5 (-85200568347397) true).map Grid.toRows)
private def box7225_14_gram16_right : Option (Grid 12) := box7225_14_gram16_rightRows.map Grid.ofRows
private theorem box7225_14_gram16_right_eq : splitChild? row7225Orientation.signs box7225_14_gram16_run0 0 0 3 5 (-85200568347397) true = box7225_14_gram16_right := by decide +kernel

private def box7225_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram16_left.bind (run row7225Orientation.signs 32 0xb56454a3b5716451435164b5b465b165b19454a37563b4516451435165808650b450b5a7b586b086b165916554a3ba71b571b07143516431803160316521431096b8b16586a37183a6538153615354a14051a631403165212150431095a8b8a7b5a7ba87b187a15487a375a3a18351835163a85340314310))).map Grid.toRows)
private def box7225_14_gram17_run0 : Option (Grid 12) := box7225_14_gram17_run0Rows.map Grid.ofRows
private theorem box7225_14_gram17_run0_eq : (box7225_14_gram16_left.bind (run row7225Orientation.signs 32 0xb56454a3b5716451435164b5b465b165b19454a37563b4516451435165808650b450b5a7b586b086b165916554a3ba71b571b07143516431803160316521431096b8b16586a37183a6538153615354a14051a631403165212150431095a8b8a7b5a7ba87b187a15487a375a3a18351835163a85340314310)) = box7225_14_gram17_run0 := by decide +kernel

private def box7225_14_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram17_run0.bind (run row7225Orientation.signs 28 0xb56454a3b5716451435164b5b465b165b19454a37563b4516451435165808650b450b5a7b586b086b165916554a3ba71b571b07143516431))).map Grid.toRows)
private def box7225_14_gram17_run32 : Option (Grid 12) := box7225_14_gram17_run32Rows.map Grid.ofRows
private theorem box7225_14_gram17_run32_eq : (box7225_14_gram17_run0.bind (run row7225Orientation.signs 28 0xb56454a3b5716451435164b5b465b165b19454a37563b4516451435165808650b450b5a7b586b086b165916554a3ba71b571b07143516431)) = box7225_14_gram17_run32 := by decide +kernel

private theorem box7225_14_gram17_run : box7225_14_gram16_left.bind (run row7225Orientation.signs 60 0xb56454a3b5716451435164b5b465b165b19454a37563b4516451435165808650b450b5a7b586b086b165916554a3ba71b571b07143516431803160316521431096b8b16586a37183a6538153615354a14051a631403165212150431095a8b8a7b5a7ba87b187a15487a375a3a18351835163a85340314310) = box7225_14_gram17_run32 :=
  run_from_eq row7225Orientation.signs 32 28 0xb56454a3b5716451435164b5b465b165b19454a37563b4516451435165808650b450b5a7b586b086b165916554a3ba71b571b07143516431803160316521431096b8b16586a37183a6538153615354a14051a631403165212150431095a8b8a7b5a7ba87b187a15487a375a3a18351835163a85340314310 box7225_14_gram17_run0_eq (box7225_14_gram17_run32_eq)

def box7225_14_gram17 : Tree 12 := .close 60 0xb56454a3b5716451435164b5b465b165b19454a37563b4516451435165808650b450b5a7b586b086b165916554a3ba71b571b07143516431803160316521431096b8b16586a37183a6538153615354a14051a631403165212150431095a8b8a7b5a7ba87b187a15487a375a3a18351835163a85340314310
private theorem box7225_14_gram17_checked : box7225_14_gram17.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box7225_14_gram17_run (by decide +kernel)

private def box7225_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram16_right.bind (run row7225Orientation.signs 4 0x1083815380535130))).map Grid.toRows)
private def box7225_14_gram18_run0 : Option (Grid 12) := box7225_14_gram18_run0Rows.map Grid.ofRows
private theorem box7225_14_gram18_run0_eq : (box7225_14_gram16_right.bind (run row7225Orientation.signs 4 0x1083815380535130)) = box7225_14_gram18_run0 := by decide +kernel

private theorem box7225_14_gram18_run : box7225_14_gram16_right.bind (run row7225Orientation.signs 4 0x1083815380535130) = box7225_14_gram18_run0 :=
  box7225_14_gram18_run0_eq

def box7225_14_gram18 : Tree 12 := .close 4 0x1083815380535130
private theorem box7225_14_gram18_checked : box7225_14_gram18.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box7225_14_gram18_run (by decide +kernel)

def box7225_14_gram16 : Tree 12 := .split 1 0x4051 3 5 (-85200568347397) box7225_14_gram17 box7225_14_gram18
private theorem box7225_14_gram16_checked : box7225_14_gram16.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box7225_14_gram16_run box7225_14_gram16_left_eq box7225_14_gram16_right_eq box7225_14_gram17_checked box7225_14_gram18_checked

def box7225_14_gram14 : Tree 12 := .split 0 0x0 0 5 (85588746177309) box7225_14_gram15 box7225_14_gram16
private theorem box7225_14_gram14_checked : box7225_14_gram14.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box7225_14_gram14_run box7225_14_gram14_left_eq box7225_14_gram14_right_eq box7225_14_gram15_checked box7225_14_gram16_checked

def box7225_14_gram12 : Tree 12 := .split 2 0x51838153 3 10 (-49189721213323) box7225_14_gram13 box7225_14_gram14
private theorem box7225_14_gram12_checked : box7225_14_gram12.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box7225_14_gram12_run box7225_14_gram12_left_eq box7225_14_gram12_right_eq box7225_14_gram13_checked box7225_14_gram14_checked

def box7225_14_gram10 : Tree 12 := .split 0 0x0 3 5 (-96485009565134) box7225_14_gram11 box7225_14_gram12
private theorem box7225_14_gram10_checked : box7225_14_gram10.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box7225_14_gram10_run box7225_14_gram10_left_eq box7225_14_gram10_right_eq box7225_14_gram11_checked box7225_14_gram12_checked

def box7225_14_gram8 : Tree 12 := .split 0 0x0 0 5 (66651951537776) box7225_14_gram9 box7225_14_gram10
private theorem box7225_14_gram8_checked : box7225_14_gram8.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box7225_14_gram8_run box7225_14_gram8_left_eq box7225_14_gram8_right_eq box7225_14_gram9_checked box7225_14_gram10_checked

def box7225_14_gram6 : Tree 12 := .split 3 0x758351835163 3 10 (-69601080167935) box7225_14_gram7 box7225_14_gram8
private theorem box7225_14_gram6_checked : box7225_14_gram6.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box7225_14_gram6_run box7225_14_gram6_left_eq box7225_14_gram6_right_eq box7225_14_gram7_checked box7225_14_gram8_checked

private def box7225_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram5_right.bind (run row7225Orientation.signs 1 0x5183))).map Grid.toRows)
private def box7225_14_gram19_run0 : Option (Grid 12) := box7225_14_gram19_run0Rows.map Grid.ofRows
private theorem box7225_14_gram19_run0_eq : (box7225_14_gram5_right.bind (run row7225Orientation.signs 1 0x5183)) = box7225_14_gram19_run0 := by decide +kernel

private theorem box7225_14_gram19_run : box7225_14_gram5_right.bind (run row7225Orientation.signs 1 0x5183) = box7225_14_gram19_run0 :=
  box7225_14_gram19_run0_eq

private def box7225_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram19_run0 0 0 3 10 (-69601080167935) false).map Grid.toRows)
private def box7225_14_gram19_left : Option (Grid 12) := box7225_14_gram19_leftRows.map Grid.ofRows
private theorem box7225_14_gram19_left_eq : splitChild? row7225Orientation.signs box7225_14_gram19_run0 0 0 3 10 (-69601080167935) false = box7225_14_gram19_left := by decide +kernel

private def box7225_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram19_run0 0 0 3 10 (-69601080167935) true).map Grid.toRows)
private def box7225_14_gram19_right : Option (Grid 12) := box7225_14_gram19_rightRows.map Grid.ofRows
private theorem box7225_14_gram19_right_eq : splitChild? row7225Orientation.signs box7225_14_gram19_run0 0 0 3 10 (-69601080167935) true = box7225_14_gram19_right := by decide +kernel

private def box7225_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram19_left.bind (run row7225Orientation.signs 7 0xa15350314031517043a575a351a3))).map Grid.toRows)
private def box7225_14_gram20_run0 : Option (Grid 12) := box7225_14_gram20_run0Rows.map Grid.ofRows
private theorem box7225_14_gram20_run0_eq : (box7225_14_gram19_left.bind (run row7225Orientation.signs 7 0xa15350314031517043a575a351a3)) = box7225_14_gram20_run0 := by decide +kernel

private theorem box7225_14_gram20_run : box7225_14_gram19_left.bind (run row7225Orientation.signs 7 0xa15350314031517043a575a351a3) = box7225_14_gram20_run0 :=
  box7225_14_gram20_run0_eq

private def box7225_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram20_run0 0 0 0 5 (67319172536582) false).map Grid.toRows)
private def box7225_14_gram20_left : Option (Grid 12) := box7225_14_gram20_leftRows.map Grid.ofRows
private theorem box7225_14_gram20_left_eq : splitChild? row7225Orientation.signs box7225_14_gram20_run0 0 0 0 5 (67319172536582) false = box7225_14_gram20_left := by decide +kernel

private def box7225_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram20_run0 0 0 0 5 (67319172536582) true).map Grid.toRows)
private def box7225_14_gram20_right : Option (Grid 12) := box7225_14_gram20_rightRows.map Grid.ofRows
private theorem box7225_14_gram20_right_eq : splitChild? row7225Orientation.signs box7225_14_gram20_run0 0 0 0 5 (67319172536582) true = box7225_14_gram20_right := by decide +kernel

private def box7225_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram20_left.bind (run row7225Orientation.signs 8 0x108380738753815353a1758051305310))).map Grid.toRows)
private def box7225_14_gram21_run0 : Option (Grid 12) := box7225_14_gram21_run0Rows.map Grid.ofRows
private theorem box7225_14_gram21_run0_eq : (box7225_14_gram20_left.bind (run row7225Orientation.signs 8 0x108380738753815353a1758051305310)) = box7225_14_gram21_run0 := by decide +kernel

private theorem box7225_14_gram21_run : box7225_14_gram20_left.bind (run row7225Orientation.signs 8 0x108380738753815353a1758051305310) = box7225_14_gram21_run0 :=
  box7225_14_gram21_run0_eq

def box7225_14_gram21 : Tree 12 := .close 8 0x108380738753815353a1758051305310
private theorem box7225_14_gram21_checked : box7225_14_gram21.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box7225_14_gram21_run (by decide +kernel)

private def box7225_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram20_right.bind (run row7225Orientation.signs 25 0x708575a375837063875360525341503151304310518365734051534140315130431075a35183534140314310405151305120))).map Grid.toRows)
private def box7225_14_gram22_run0 : Option (Grid 12) := box7225_14_gram22_run0Rows.map Grid.ofRows
private theorem box7225_14_gram22_run0_eq : (box7225_14_gram20_right.bind (run row7225Orientation.signs 25 0x708575a375837063875360525341503151304310518365734051534140315130431075a35183534140314310405151305120)) = box7225_14_gram22_run0 := by decide +kernel

private theorem box7225_14_gram22_run : box7225_14_gram20_right.bind (run row7225Orientation.signs 25 0x708575a375837063875360525341503151304310518365734051534140315130431075a35183534140314310405151305120) = box7225_14_gram22_run0 :=
  box7225_14_gram22_run0_eq

def box7225_14_gram22 : Tree 12 := .close 25 0x708575a375837063875360525341503151304310518365734051534140315130431075a35183534140314310405151305120
private theorem box7225_14_gram22_checked : box7225_14_gram22.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box7225_14_gram22_run (by decide +kernel)

def box7225_14_gram20 : Tree 12 := .split 7 0xa15350314031517043a575a351a3 0 5 (67319172536582) box7225_14_gram21 box7225_14_gram22
private theorem box7225_14_gram20_checked : box7225_14_gram20.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram19_left = true :=
  Tree.checkToFrom_split_eq box7225_14_gram20_run box7225_14_gram20_left_eq box7225_14_gram20_right_eq box7225_14_gram21_checked box7225_14_gram22_checked

private theorem box7225_14_gram23_run : box7225_14_gram19_right.bind (run row7225Orientation.signs 0 0x0) = box7225_14_gram19_right :=
  run_from_zero row7225Orientation.signs 0 box7225_14_gram19_right

private def box7225_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram19_right 0 0 0 5 (66651951537776) false).map Grid.toRows)
private def box7225_14_gram23_left : Option (Grid 12) := box7225_14_gram23_leftRows.map Grid.ofRows
private theorem box7225_14_gram23_left_eq : splitChild? row7225Orientation.signs box7225_14_gram19_right 0 0 0 5 (66651951537776) false = box7225_14_gram23_left := by decide +kernel

private def box7225_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram19_right 0 0 0 5 (66651951537776) true).map Grid.toRows)
private def box7225_14_gram23_right : Option (Grid 12) := box7225_14_gram23_rightRows.map Grid.ofRows
private theorem box7225_14_gram23_right_eq : splitChild? row7225Orientation.signs box7225_14_gram19_right 0 0 0 5 (66651951537776) true = box7225_14_gram23_right := by decide +kernel

private def box7225_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram23_left.bind (run row7225Orientation.signs 6 0x435054305410431040515130))).map Grid.toRows)
private def box7225_14_gram24_run0 : Option (Grid 12) := box7225_14_gram24_run0Rows.map Grid.ofRows
private theorem box7225_14_gram24_run0_eq : (box7225_14_gram23_left.bind (run row7225Orientation.signs 6 0x435054305410431040515130)) = box7225_14_gram24_run0 := by decide +kernel

private theorem box7225_14_gram24_run : box7225_14_gram23_left.bind (run row7225Orientation.signs 6 0x435054305410431040515130) = box7225_14_gram24_run0 :=
  box7225_14_gram24_run0_eq

def box7225_14_gram24 : Tree 12 := .close 6 0x435054305410431040515130
private theorem box7225_14_gram24_checked : box7225_14_gram24.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram23_left = true :=
  Tree.checkToFrom_close_eq box7225_14_gram24_run (by decide +kernel)

private theorem box7225_14_gram25_run : box7225_14_gram23_right.bind (run row7225Orientation.signs 0 0x0) = box7225_14_gram23_right :=
  run_from_zero row7225Orientation.signs 0 box7225_14_gram23_right

private def box7225_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram23_right 0 0 3 5 (-51347244694185) false).map Grid.toRows)
private def box7225_14_gram25_left : Option (Grid 12) := box7225_14_gram25_leftRows.map Grid.ofRows
private theorem box7225_14_gram25_left_eq : splitChild? row7225Orientation.signs box7225_14_gram23_right 0 0 3 5 (-51347244694185) false = box7225_14_gram25_left := by decide +kernel

private def box7225_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram23_right 0 0 3 5 (-51347244694185) true).map Grid.toRows)
private def box7225_14_gram25_right : Option (Grid 12) := box7225_14_gram25_rightRows.map Grid.ofRows
private theorem box7225_14_gram25_right_eq : splitChild? row7225Orientation.signs box7225_14_gram23_right 0 0 3 5 (-51347244694185) true = box7225_14_gram25_right := by decide +kernel

private def box7225_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram25_left.bind (run row7225Orientation.signs 9 0x534151305310431040515031513051835163))).map Grid.toRows)
private def box7225_14_gram26_run0 : Option (Grid 12) := box7225_14_gram26_run0Rows.map Grid.ofRows
private theorem box7225_14_gram26_run0_eq : (box7225_14_gram25_left.bind (run row7225Orientation.signs 9 0x534151305310431040515031513051835163)) = box7225_14_gram26_run0 := by decide +kernel

private theorem box7225_14_gram26_run : box7225_14_gram25_left.bind (run row7225Orientation.signs 9 0x534151305310431040515031513051835163) = box7225_14_gram26_run0 :=
  box7225_14_gram26_run0_eq

def box7225_14_gram26 : Tree 12 := .close 9 0x534151305310431040515031513051835163
private theorem box7225_14_gram26_checked : box7225_14_gram26.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box7225_14_gram26_run (by decide +kernel)

private def box7225_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram25_right.bind (run row7225Orientation.signs 4 0x5341431040515130))).map Grid.toRows)
private def box7225_14_gram27_run0 : Option (Grid 12) := box7225_14_gram27_run0Rows.map Grid.ofRows
private theorem box7225_14_gram27_run0_eq : (box7225_14_gram25_right.bind (run row7225Orientation.signs 4 0x5341431040515130)) = box7225_14_gram27_run0 := by decide +kernel

private theorem box7225_14_gram27_run : box7225_14_gram25_right.bind (run row7225Orientation.signs 4 0x5341431040515130) = box7225_14_gram27_run0 :=
  box7225_14_gram27_run0_eq

def box7225_14_gram27 : Tree 12 := .close 4 0x5341431040515130
private theorem box7225_14_gram27_checked : box7225_14_gram27.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box7225_14_gram27_run (by decide +kernel)

def box7225_14_gram25 : Tree 12 := .split 0 0x0 3 5 (-51347244694185) box7225_14_gram26 box7225_14_gram27
private theorem box7225_14_gram25_checked : box7225_14_gram25.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram23_right = true :=
  Tree.checkToFrom_split_eq box7225_14_gram25_run box7225_14_gram25_left_eq box7225_14_gram25_right_eq box7225_14_gram26_checked box7225_14_gram27_checked

def box7225_14_gram23 : Tree 12 := .split 0 0x0 0 5 (66651951537776) box7225_14_gram24 box7225_14_gram25
private theorem box7225_14_gram23_checked : box7225_14_gram23.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram19_right = true :=
  Tree.checkToFrom_split_eq box7225_14_gram23_run box7225_14_gram23_left_eq box7225_14_gram23_right_eq box7225_14_gram24_checked box7225_14_gram25_checked

def box7225_14_gram19 : Tree 12 := .split 1 0x5183 3 10 (-69601080167935) box7225_14_gram20 box7225_14_gram23
private theorem box7225_14_gram19_checked : box7225_14_gram19.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box7225_14_gram19_run box7225_14_gram19_left_eq box7225_14_gram19_right_eq box7225_14_gram20_checked box7225_14_gram23_checked

def box7225_14_gram5 : Tree 12 := .split 0 0x0 3 5 (-73916127129659) box7225_14_gram6 box7225_14_gram19
theorem box7225_14_gram5_checked : box7225_14_gram5.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box7225_14_gram5_run box7225_14_gram5_left_eq box7225_14_gram5_right_eq box7225_14_gram6_checked box7225_14_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
