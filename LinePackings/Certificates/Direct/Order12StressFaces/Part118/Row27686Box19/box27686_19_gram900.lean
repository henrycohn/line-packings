module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_19_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram899_left.bind (run row27686Orientation.signs 8 0x76539783983092308073637287a13270))).map Grid.toRows)
private def box27686_19_gram900_run0 : Option (Grid 12) := box27686_19_gram900_run0Rows.map Grid.ofRows
private theorem box27686_19_gram900_run0_eq : (box27686_19_gram899_left.bind (run row27686Orientation.signs 8 0x76539783983092308073637287a13270)) = box27686_19_gram900_run0 := by decide +kernel

private theorem box27686_19_gram900_run : box27686_19_gram899_left.bind (run row27686Orientation.signs 8 0x76539783983092308073637287a13270) = box27686_19_gram900_run0 :=
  box27686_19_gram900_run0_eq

private def box27686_19_gram900_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram900_run0 0 0 1 7 (-35337628032461) false).map Grid.toRows)
private def box27686_19_gram900_left : Option (Grid 12) := box27686_19_gram900_leftRows.map Grid.ofRows
private theorem box27686_19_gram900_left_eq : splitChild? row27686Orientation.signs box27686_19_gram900_run0 0 0 1 7 (-35337628032461) false = box27686_19_gram900_left := by decide +kernel

private def box27686_19_gram900_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram900_run0 0 0 1 7 (-35337628032461) true).map Grid.toRows)
private def box27686_19_gram900_right : Option (Grid 12) := box27686_19_gram900_rightRows.map Grid.ofRows
private theorem box27686_19_gram900_right_eq : splitChild? row27686Orientation.signs box27686_19_gram900_run0 0 0 1 7 (-35337628032461) true = box27686_19_gram900_right := by decide +kernel

private def box27686_19_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram900_left.bind (run row27686Orientation.signs 32 0xa871874184909840719491748193978391838173807387a140818471974187419031849091748193978391838173984387a184a14081437184a0849043a7917491738173a073807387a1a471a3717031))).map Grid.toRows)
private def box27686_19_gram901_run0 : Option (Grid 12) := box27686_19_gram901_run0Rows.map Grid.ofRows
private theorem box27686_19_gram901_run0_eq : (box27686_19_gram900_left.bind (run row27686Orientation.signs 32 0xa871874184909840719491748193978391838173807387a140818471974187419031849091748193978391838173984387a184a14081437184a0849043a7917491738173a073807387a1a471a3717031)) = box27686_19_gram901_run0 := by decide +kernel

private def box27686_19_gram901_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram901_run0.bind (run row27686Orientation.signs 8 0xa8718741849098407194917481939783))).map Grid.toRows)
private def box27686_19_gram901_run32 : Option (Grid 12) := box27686_19_gram901_run32Rows.map Grid.ofRows
private theorem box27686_19_gram901_run32_eq : (box27686_19_gram901_run0.bind (run row27686Orientation.signs 8 0xa8718741849098407194917481939783)) = box27686_19_gram901_run32 := by decide +kernel

private theorem box27686_19_gram901_run : box27686_19_gram900_left.bind (run row27686Orientation.signs 40 0xa871874184909840719491748193978391838173807387a140818471974187419031849091748193978391838173984387a184a14081437184a0849043a7917491738173a073807387a1a471a3717031) = box27686_19_gram901_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xa871874184909840719491748193978391838173807387a140818471974187419031849091748193978391838173984387a184a14081437184a0849043a7917491738173a073807387a1a471a3717031 box27686_19_gram901_run0_eq (box27686_19_gram901_run32_eq)

def box27686_19_gram901 : Tree 12 := .close 40 0xa871874184909840719491748193978391838173807387a140818471974187419031849091748193978391838173984387a184a14081437184a0849043a7917491738173a073807387a1a471a3717031
private theorem box27686_19_gram901_checked : box27686_19_gram901.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram900_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram901_run (by decide +kernel)

private def box27686_19_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram900_right.bind (run row27686Orientation.signs 9 0x817321737653914363723270607243717031))).map Grid.toRows)
private def box27686_19_gram902_run0 : Option (Grid 12) := box27686_19_gram902_run0Rows.map Grid.ofRows
private theorem box27686_19_gram902_run0_eq : (box27686_19_gram900_right.bind (run row27686Orientation.signs 9 0x817321737653914363723270607243717031)) = box27686_19_gram902_run0 := by decide +kernel

private theorem box27686_19_gram902_run : box27686_19_gram900_right.bind (run row27686Orientation.signs 9 0x817321737653914363723270607243717031) = box27686_19_gram902_run0 :=
  box27686_19_gram902_run0_eq

private def box27686_19_gram902_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram902_run0 0 0 1 10 (58290243255844) false).map Grid.toRows)
private def box27686_19_gram902_left : Option (Grid 12) := box27686_19_gram902_leftRows.map Grid.ofRows
private theorem box27686_19_gram902_left_eq : splitChild? row27686Orientation.signs box27686_19_gram902_run0 0 0 1 10 (58290243255844) false = box27686_19_gram902_left := by decide +kernel

private def box27686_19_gram902_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram902_run0 0 0 1 10 (58290243255844) true).map Grid.toRows)
private def box27686_19_gram902_right : Option (Grid 12) := box27686_19_gram902_rightRows.map Grid.ofRows
private theorem box27686_19_gram902_right_eq : splitChild? row27686Orientation.signs box27686_19_gram902_run0 0 0 1 10 (58290243255844) true = box27686_19_gram902_right := by decide +kernel

private def box27686_19_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram902_left.bind (run row27686Orientation.signs 32 0x864064a5a6537653849063709840765387a185a184a1b781a0814081645184906370b193b783b1839183857381738073765387a184a1547153719830b3a8617584738173a0738073637287a175a1a471a371a271))).map Grid.toRows)
private def box27686_19_gram903_run0 : Option (Grid 12) := box27686_19_gram903_run0Rows.map Grid.ofRows
private theorem box27686_19_gram903_run0_eq : (box27686_19_gram902_left.bind (run row27686Orientation.signs 32 0x864064a5a6537653849063709840765387a185a184a1b781a0814081645184906370b193b783b1839183857381738073765387a184a1547153719830b3a8617584738173a0738073637287a175a1a471a371a271)) = box27686_19_gram903_run0 := by decide +kernel

private def box27686_19_gram903_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram903_run0.bind (run row27686Orientation.signs 10 0x864064a5a6537653849063709840765387a185a1))).map Grid.toRows)
private def box27686_19_gram903_run32 : Option (Grid 12) := box27686_19_gram903_run32Rows.map Grid.ofRows
private theorem box27686_19_gram903_run32_eq : (box27686_19_gram903_run0.bind (run row27686Orientation.signs 10 0x864064a5a6537653849063709840765387a185a1)) = box27686_19_gram903_run32 := by decide +kernel

private theorem box27686_19_gram903_run : box27686_19_gram902_left.bind (run row27686Orientation.signs 42 0x864064a5a6537653849063709840765387a185a184a1b781a0814081645184906370b193b783b1839183857381738073765387a184a1547153719830b3a8617584738173a0738073637287a175a1a471a371a271) = box27686_19_gram903_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x864064a5a6537653849063709840765387a185a184a1b781a0814081645184906370b193b783b1839183857381738073765387a184a1547153719830b3a8617584738173a0738073637287a175a1a471a371a271 box27686_19_gram903_run0_eq (box27686_19_gram903_run32_eq)

private def box27686_19_gram903_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram903_run32 0 0 3 7 (94484908982472) false).map Grid.toRows)
private def box27686_19_gram903_left : Option (Grid 12) := box27686_19_gram903_leftRows.map Grid.ofRows
private theorem box27686_19_gram903_left_eq : splitChild? row27686Orientation.signs box27686_19_gram903_run32 0 0 3 7 (94484908982472) false = box27686_19_gram903_left := by decide +kernel

private def box27686_19_gram903_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram903_run32 0 0 3 7 (94484908982472) true).map Grid.toRows)
private def box27686_19_gram903_right : Option (Grid 12) := box27686_19_gram903_rightRows.map Grid.ofRows
private theorem box27686_19_gram903_right_eq : splitChild? row27686Orientation.signs box27686_19_gram903_run32 0 0 3 7 (94484908982472) true = box27686_19_gram903_right := by decide +kernel

private def box27686_19_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram903_left.bind (run row27686Orientation.signs 29 0x31203287218782b6b285b253b586528686738273763287a16370638760877632637032708640b3a863a8a6858573527381736072a37153717031))).map Grid.toRows)
private def box27686_19_gram904_run0 : Option (Grid 12) := box27686_19_gram904_run0Rows.map Grid.ofRows
private theorem box27686_19_gram904_run0_eq : (box27686_19_gram903_left.bind (run row27686Orientation.signs 29 0x31203287218782b6b285b253b586528686738273763287a16370638760877632637032708640b3a863a8a6858573527381736072a37153717031)) = box27686_19_gram904_run0 := by decide +kernel

private theorem box27686_19_gram904_run : box27686_19_gram903_left.bind (run row27686Orientation.signs 29 0x31203287218782b6b285b253b586528686738273763287a16370638760877632637032708640b3a863a8a6858573527381736072a37153717031) = box27686_19_gram904_run0 :=
  box27686_19_gram904_run0_eq

def box27686_19_gram904 : Tree 12 := .close 29 0x31203287218782b6b285b253b586528686738273763287a16370638760877632637032708640b3a863a8a6858573527381736072a37153717031
private theorem box27686_19_gram904_checked : box27686_19_gram904.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram903_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram904_run (by decide +kernel)

private def box27686_19_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram903_right.bind (run row27686Orientation.signs 32 0x20a992b890b8b29898b682b6b285867396539253b062763292a0b25096b860b863a8b09882b6b5865286a685a9748673857382738073a653b062763287a185a150a1a2719541983190316370b29763876087978391838173217380739253763287a1b781a0819541983192a0b1806370327063a8b098b197a685a974a98397839183b083857352738173a07380735073a6536072a371537170316370))).map Grid.toRows)
private def box27686_19_gram905_run0 : Option (Grid 12) := box27686_19_gram905_run0Rows.map Grid.ofRows
private theorem box27686_19_gram905_run0_eq : (box27686_19_gram903_right.bind (run row27686Orientation.signs 32 0x20a992b890b8b29898b682b6b285867396539253b062763292a0b25096b860b863a8b09882b6b5865286a685a9748673857382738073a653b062763287a185a150a1a2719541983190316370b29763876087978391838173217380739253763287a1b781a0819541983192a0b1806370327063a8b098b197a685a974a98397839183b083857352738173a07380735073a6536072a371537170316370)) = box27686_19_gram905_run0 := by decide +kernel

private def box27686_19_gram905_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram905_run0.bind (run row27686Orientation.signs 32 0x20a992b890b8b29898b682b6b285867396539253b062763292a0b25096b860b863a8b09882b6b5865286a685a9748673857382738073a653b062763287a185a150a1a2719541983190316370b2976387608797839183817321738073))).map Grid.toRows)
private def box27686_19_gram905_run32 : Option (Grid 12) := box27686_19_gram905_run32Rows.map Grid.ofRows
private theorem box27686_19_gram905_run32_eq : (box27686_19_gram905_run0.bind (run row27686Orientation.signs 32 0x20a992b890b8b29898b682b6b285867396539253b062763292a0b25096b860b863a8b09882b6b5865286a685a9748673857382738073a653b062763287a185a150a1a2719541983190316370b2976387608797839183817321738073)) = box27686_19_gram905_run32 := by decide +kernel

private def box27686_19_gram905_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram905_run32.bind (run row27686Orientation.signs 14 0x20a992b890b8b29898b682b6b285867396539253b062763292a0b250))).map Grid.toRows)
private def box27686_19_gram905_run64 : Option (Grid 12) := box27686_19_gram905_run64Rows.map Grid.ofRows
private theorem box27686_19_gram905_run64_eq : (box27686_19_gram905_run32.bind (run row27686Orientation.signs 14 0x20a992b890b8b29898b682b6b285867396539253b062763292a0b250)) = box27686_19_gram905_run64 := by decide +kernel

private theorem box27686_19_gram905_run : box27686_19_gram903_right.bind (run row27686Orientation.signs 78 0x20a992b890b8b29898b682b6b285867396539253b062763292a0b25096b860b863a8b09882b6b5865286a685a9748673857382738073a653b062763287a185a150a1a2719541983190316370b29763876087978391838173217380739253763287a1b781a0819541983192a0b1806370327063a8b098b197a685a974a98397839183b083857352738173a07380735073a6536072a371537170316370) = box27686_19_gram905_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x20a992b890b8b29898b682b6b285867396539253b062763292a0b25096b860b863a8b09882b6b5865286a685a9748673857382738073a653b062763287a185a150a1a2719541983190316370b29763876087978391838173217380739253763287a1b781a0819541983192a0b1806370327063a8b098b197a685a974a98397839183b083857352738173a07380735073a6536072a371537170316370 box27686_19_gram905_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x20a992b890b8b29898b682b6b285867396539253b062763292a0b25096b860b863a8b09882b6b5865286a685a9748673857382738073a653b062763287a185a150a1a2719541983190316370b2976387608797839183817321738073 box27686_19_gram905_run32_eq (box27686_19_gram905_run64_eq))

def box27686_19_gram905 : Tree 12 := .close 78 0x20a992b890b8b29898b682b6b285867396539253b062763292a0b25096b860b863a8b09882b6b5865286a685a9748673857382738073a653b062763287a185a150a1a2719541983190316370b29763876087978391838173217380739253763287a1b781a0819541983192a0b1806370327063a8b098b197a685a974a98397839183b083857352738173a07380735073a6536072a371537170316370
private theorem box27686_19_gram905_checked : box27686_19_gram905.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram903_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram905_run (by decide +kernel)

def box27686_19_gram903 : Tree 12 := .split 42 0x864064a5a6537653849063709840765387a185a184a1b781a0814081645184906370b193b783b1839183857381738073765387a184a1547153719830b3a8617584738173a0738073637287a175a1a471a371a271 3 7 (94484908982472) box27686_19_gram904 box27686_19_gram905
private theorem box27686_19_gram903_checked : box27686_19_gram903.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram902_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram903_run box27686_19_gram903_left_eq box27686_19_gram903_right_eq box27686_19_gram904_checked box27686_19_gram905_checked

private def box27686_19_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram902_right.bind (run row27686Orientation.signs 6 0x84a76175637287a175a1a471))).map Grid.toRows)
private def box27686_19_gram906_run0 : Option (Grid 12) := box27686_19_gram906_run0Rows.map Grid.ofRows
private theorem box27686_19_gram906_run0_eq : (box27686_19_gram902_right.bind (run row27686Orientation.signs 6 0x84a76175637287a175a1a471)) = box27686_19_gram906_run0 := by decide +kernel

private theorem box27686_19_gram906_run : box27686_19_gram902_right.bind (run row27686Orientation.signs 6 0x84a76175637287a175a1a471) = box27686_19_gram906_run0 :=
  box27686_19_gram906_run0_eq

private def box27686_19_gram906_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram906_run0 0 0 3 7 (94484908982472) false).map Grid.toRows)
private def box27686_19_gram906_left : Option (Grid 12) := box27686_19_gram906_leftRows.map Grid.ofRows
private theorem box27686_19_gram906_left_eq : splitChild? row27686Orientation.signs box27686_19_gram906_run0 0 0 3 7 (94484908982472) false = box27686_19_gram906_left := by decide +kernel

private def box27686_19_gram906_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram906_run0 0 0 3 7 (94484908982472) true).map Grid.toRows)
private def box27686_19_gram906_right : Option (Grid 12) := box27686_19_gram906_rightRows.map Grid.ofRows
private theorem box27686_19_gram906_right_eq : splitChild? row27686Orientation.signs box27686_19_gram906_run0 0 0 3 7 (94484908982472) true = box27686_19_gram906_right := by decide +kernel

private def box27686_19_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram906_left.bind (run row27686Orientation.signs 30 0x8573817387a184a1408184908173807387a1408161a58173a653635287a184a15273817321737653635287a163703270527381737653a37153717031))).map Grid.toRows)
private def box27686_19_gram907_run0 : Option (Grid 12) := box27686_19_gram907_run0Rows.map Grid.ofRows
private theorem box27686_19_gram907_run0_eq : (box27686_19_gram906_left.bind (run row27686Orientation.signs 30 0x8573817387a184a1408184908173807387a1408161a58173a653635287a184a15273817321737653635287a163703270527381737653a37153717031)) = box27686_19_gram907_run0 := by decide +kernel

private theorem box27686_19_gram907_run : box27686_19_gram906_left.bind (run row27686Orientation.signs 30 0x8573817387a184a1408184908173807387a1408161a58173a653635287a184a15273817321737653635287a163703270527381737653a37153717031) = box27686_19_gram907_run0 :=
  box27686_19_gram907_run0_eq

private def box27686_19_gram907_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram907_run0 0 0 1 7 (-29599474226615) false).map Grid.toRows)
private def box27686_19_gram907_left : Option (Grid 12) := box27686_19_gram907_leftRows.map Grid.ofRows
private theorem box27686_19_gram907_left_eq : splitChild? row27686Orientation.signs box27686_19_gram907_run0 0 0 1 7 (-29599474226615) false = box27686_19_gram907_left := by decide +kernel

private def box27686_19_gram907_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram907_run0 0 0 1 7 (-29599474226615) true).map Grid.toRows)
private def box27686_19_gram907_right : Option (Grid 12) := box27686_19_gram907_rightRows.map Grid.ofRows
private theorem box27686_19_gram907_right_eq : splitChild? row27686Orientation.signs box27686_19_gram907_run0 0 0 1 7 (-29599474226615) true = box27686_19_gram907_right := by decide +kernel

private def box27686_19_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram907_left.bind (run row27686Orientation.signs 32 0x98b6967597839843763287a18471437195419731637032709640864096b863a843a764a5a6859174978391838673857381738073a65360726352763287a185a175a184a14081a4715471a37163715371703184909840))).map Grid.toRows)
private def box27686_19_gram908_run0 : Option (Grid 12) := box27686_19_gram908_run0Rows.map Grid.ofRows
private theorem box27686_19_gram908_run0_eq : (box27686_19_gram907_left.bind (run row27686Orientation.signs 32 0x98b6967597839843763287a18471437195419731637032709640864096b863a843a764a5a6859174978391838673857381738073a65360726352763287a185a175a184a14081a4715471a37163715371703184909840)) = box27686_19_gram908_run0 := by decide +kernel

private def box27686_19_gram908_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram908_run0.bind (run row27686Orientation.signs 11 0x98b6967597839843763287a184714371954197316370))).map Grid.toRows)
private def box27686_19_gram908_run32 : Option (Grid 12) := box27686_19_gram908_run32Rows.map Grid.ofRows
private theorem box27686_19_gram908_run32_eq : (box27686_19_gram908_run0.bind (run row27686Orientation.signs 11 0x98b6967597839843763287a184714371954197316370)) = box27686_19_gram908_run32 := by decide +kernel

private theorem box27686_19_gram908_run : box27686_19_gram907_left.bind (run row27686Orientation.signs 43 0x98b6967597839843763287a18471437195419731637032709640864096b863a843a764a5a6859174978391838673857381738073a65360726352763287a185a175a184a14081a4715471a37163715371703184909840) = box27686_19_gram908_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x98b6967597839843763287a18471437195419731637032709640864096b863a843a764a5a6859174978391838673857381738073a65360726352763287a185a175a184a14081a4715471a37163715371703184909840 box27686_19_gram908_run0_eq (box27686_19_gram908_run32_eq)

def box27686_19_gram908 : Tree 12 := .close 43 0x98b6967597839843763287a18471437195419731637032709640864096b863a843a764a5a6859174978391838673857381738073a65360726352763287a185a175a184a14081a4715471a37163715371703184909840
private theorem box27686_19_gram908_checked : box27686_19_gram908.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram907_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram908_run (by decide +kernel)

private def box27686_19_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram907_right.bind (run row27686Orientation.signs 32 0x2186218561758265817352638562763287a18671762163a85286a68561758265867385738273527381732173a6536352763287a1857153716370327063a8a6858673857352738173a6536072635287a175a1a3716371537170317621))).map Grid.toRows)
private def box27686_19_gram909_run0 : Option (Grid 12) := box27686_19_gram909_run0Rows.map Grid.ofRows
private theorem box27686_19_gram909_run0_eq : (box27686_19_gram907_right.bind (run row27686Orientation.signs 32 0x2186218561758265817352638562763287a18671762163a85286a68561758265867385738273527381732173a6536352763287a1857153716370327063a8a6858673857352738173a6536072635287a175a1a3716371537170317621)) = box27686_19_gram909_run0 := by decide +kernel

private def box27686_19_gram909_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram909_run0.bind (run row27686Orientation.signs 14 0x2186218561758265817352638562763287a18671762163a85286a685))).map Grid.toRows)
private def box27686_19_gram909_run32 : Option (Grid 12) := box27686_19_gram909_run32Rows.map Grid.ofRows
private theorem box27686_19_gram909_run32_eq : (box27686_19_gram909_run0.bind (run row27686Orientation.signs 14 0x2186218561758265817352638562763287a18671762163a85286a685)) = box27686_19_gram909_run32 := by decide +kernel

private theorem box27686_19_gram909_run : box27686_19_gram907_right.bind (run row27686Orientation.signs 46 0x2186218561758265817352638562763287a18671762163a85286a68561758265867385738273527381732173a6536352763287a1857153716370327063a8a6858673857352738173a6536072635287a175a1a3716371537170317621) = box27686_19_gram909_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x2186218561758265817352638562763287a18671762163a85286a68561758265867385738273527381732173a6536352763287a1857153716370327063a8a6858673857352738173a6536072635287a175a1a3716371537170317621 box27686_19_gram909_run0_eq (box27686_19_gram909_run32_eq)

def box27686_19_gram909 : Tree 12 := .close 46 0x2186218561758265817352638562763287a18671762163a85286a68561758265867385738273527381732173a6536352763287a1857153716370327063a8a6858673857352738173a6536072635287a175a1a3716371537170317621
private theorem box27686_19_gram909_checked : box27686_19_gram909.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram907_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram909_run (by decide +kernel)

def box27686_19_gram907 : Tree 12 := .split 30 0x8573817387a184a1408184908173807387a1408161a58173a653635287a184a15273817321737653635287a163703270527381737653a37153717031 1 7 (-29599474226615) box27686_19_gram908 box27686_19_gram909
private theorem box27686_19_gram907_checked : box27686_19_gram907.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram906_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram907_run box27686_19_gram907_left_eq box27686_19_gram907_right_eq box27686_19_gram908_checked box27686_19_gram909_checked

private def box27686_19_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram906_right.bind (run row27686Orientation.signs 21 0x8490765385a140816370978385738073765387a184a16370327098308173217380737653537170313270))).map Grid.toRows)
private def box27686_19_gram910_run0 : Option (Grid 12) := box27686_19_gram910_run0Rows.map Grid.ofRows
private theorem box27686_19_gram910_run0_eq : (box27686_19_gram906_right.bind (run row27686Orientation.signs 21 0x8490765385a140816370978385738073765387a184a16370327098308173217380737653537170313270)) = box27686_19_gram910_run0 := by decide +kernel

private theorem box27686_19_gram910_run : box27686_19_gram906_right.bind (run row27686Orientation.signs 21 0x8490765385a140816370978385738073765387a184a16370327098308173217380737653537170313270) = box27686_19_gram910_run0 :=
  box27686_19_gram910_run0_eq

private def box27686_19_gram910_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram910_run0 0 0 1 7 (-29599474226615) false).map Grid.toRows)
private def box27686_19_gram910_left : Option (Grid 12) := box27686_19_gram910_leftRows.map Grid.ofRows
private theorem box27686_19_gram910_left_eq : splitChild? row27686Orientation.signs box27686_19_gram910_run0 0 0 1 7 (-29599474226615) false = box27686_19_gram910_left := by decide +kernel

private def box27686_19_gram910_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram910_run0 0 0 1 7 (-29599474226615) true).map Grid.toRows)
private def box27686_19_gram910_right : Option (Grid 12) := box27686_19_gram910_rightRows.map Grid.ofRows
private theorem box27686_19_gram910_right_eq : splitChild? row27686Orientation.signs box27686_19_gram910_run0 0 0 1 7 (-29599474226615) true = box27686_19_gram910_right := by decide +kernel

private def box27686_19_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram910_left.bind (run row27686Orientation.signs 32 0x86b996b89675978398439672763287a18471637143719741954192a063703270864043a764a5a68561756084a9749174a983918385738173a0738073a653645364726072763287a175a184a142a1a4715471a371637153714371a27170316370))).map Grid.toRows)
private def box27686_19_gram911_run0 : Option (Grid 12) := box27686_19_gram911_run0Rows.map Grid.ofRows
private theorem box27686_19_gram911_run0_eq : (box27686_19_gram910_left.bind (run row27686Orientation.signs 32 0x86b996b89675978398439672763287a18471637143719741954192a063703270864043a764a5a68561756084a9749174a983918385738173a0738073a653645364726072763287a175a184a142a1a4715471a371637153714371a27170316370)) = box27686_19_gram911_run0 := by decide +kernel

private def box27686_19_gram911_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram911_run0.bind (run row27686Orientation.signs 16 0x86b996b89675978398439672763287a18471637143719741954192a063703270))).map Grid.toRows)
private def box27686_19_gram911_run32 : Option (Grid 12) := box27686_19_gram911_run32Rows.map Grid.ofRows
private theorem box27686_19_gram911_run32_eq : (box27686_19_gram911_run0.bind (run row27686Orientation.signs 16 0x86b996b89675978398439672763287a18471637143719741954192a063703270)) = box27686_19_gram911_run32 := by decide +kernel

private theorem box27686_19_gram911_run : box27686_19_gram910_left.bind (run row27686Orientation.signs 48 0x86b996b89675978398439672763287a18471637143719741954192a063703270864043a764a5a68561756084a9749174a983918385738173a0738073a653645364726072763287a175a184a142a1a4715471a371637153714371a27170316370) = box27686_19_gram911_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x86b996b89675978398439672763287a18471637143719741954192a063703270864043a764a5a68561756084a9749174a983918385738173a0738073a653645364726072763287a175a184a142a1a4715471a371637153714371a27170316370 box27686_19_gram911_run0_eq (box27686_19_gram911_run32_eq)

def box27686_19_gram911 : Tree 12 := .close 48 0x86b996b89675978398439672763287a18471637143719741954192a063703270864043a764a5a68561756084a9749174a983918385738173a0738073a653645364726072763287a175a184a142a1a4715471a371637153714371a27170316370
private theorem box27686_19_gram911_checked : box27686_19_gram911.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram910_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram911_run (by decide +kernel)

private def box27686_19_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram910_right.bind (run row27686Orientation.signs 32 0x98b69675978386736352763287a195419831637096b863a860875286a6859183857382738173a65360726352763287a185a163703270864064a5527381738073a6536453607287a175a15471a37163715371437140717031))).map Grid.toRows)
private def box27686_19_gram912_run0 : Option (Grid 12) := box27686_19_gram912_run0Rows.map Grid.ofRows
private theorem box27686_19_gram912_run0_eq : (box27686_19_gram910_right.bind (run row27686Orientation.signs 32 0x98b69675978386736352763287a195419831637096b863a860875286a6859183857382738173a65360726352763287a185a163703270864064a5527381738073a6536453607287a175a15471a37163715371437140717031)) = box27686_19_gram912_run0 := by decide +kernel

private def box27686_19_gram912_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram912_run0.bind (run row27686Orientation.signs 12 0x98b69675978386736352763287a195419831637096b863a8))).map Grid.toRows)
private def box27686_19_gram912_run32 : Option (Grid 12) := box27686_19_gram912_run32Rows.map Grid.ofRows
private theorem box27686_19_gram912_run32_eq : (box27686_19_gram912_run0.bind (run row27686Orientation.signs 12 0x98b69675978386736352763287a195419831637096b863a8)) = box27686_19_gram912_run32 := by decide +kernel

private theorem box27686_19_gram912_run : box27686_19_gram910_right.bind (run row27686Orientation.signs 44 0x98b69675978386736352763287a195419831637096b863a860875286a6859183857382738173a65360726352763287a185a163703270864064a5527381738073a6536453607287a175a15471a37163715371437140717031) = box27686_19_gram912_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x98b69675978386736352763287a195419831637096b863a860875286a6859183857382738173a65360726352763287a185a163703270864064a5527381738073a6536453607287a175a15471a37163715371437140717031 box27686_19_gram912_run0_eq (box27686_19_gram912_run32_eq)

def box27686_19_gram912 : Tree 12 := .close 44 0x98b69675978386736352763287a195419831637096b863a860875286a6859183857382738173a65360726352763287a185a163703270864064a5527381738073a6536453607287a175a15471a37163715371437140717031
private theorem box27686_19_gram912_checked : box27686_19_gram912.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram910_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram912_run (by decide +kernel)

def box27686_19_gram910 : Tree 12 := .split 21 0x8490765385a140816370978385738073765387a184a16370327098308173217380737653537170313270 1 7 (-29599474226615) box27686_19_gram911 box27686_19_gram912
private theorem box27686_19_gram910_checked : box27686_19_gram910.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram906_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram910_run box27686_19_gram910_left_eq box27686_19_gram910_right_eq box27686_19_gram911_checked box27686_19_gram912_checked

def box27686_19_gram906 : Tree 12 := .split 6 0x84a76175637287a175a1a471 3 7 (94484908982472) box27686_19_gram907 box27686_19_gram910
private theorem box27686_19_gram906_checked : box27686_19_gram906.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram902_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram906_run box27686_19_gram906_left_eq box27686_19_gram906_right_eq box27686_19_gram907_checked box27686_19_gram910_checked

def box27686_19_gram902 : Tree 12 := .split 9 0x817321737653914363723270607243717031 1 10 (58290243255844) box27686_19_gram903 box27686_19_gram906
private theorem box27686_19_gram902_checked : box27686_19_gram902.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram900_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram902_run box27686_19_gram902_left_eq box27686_19_gram902_right_eq box27686_19_gram903_checked box27686_19_gram906_checked

def box27686_19_gram900 : Tree 12 := .split 8 0x76539783983092308073637287a13270 1 7 (-35337628032461) box27686_19_gram901 box27686_19_gram902
theorem box27686_19_gram900_checked : box27686_19_gram900.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram899_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram900_run box27686_19_gram900_left_eq box27686_19_gram900_right_eq box27686_19_gram901_checked box27686_19_gram902_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
