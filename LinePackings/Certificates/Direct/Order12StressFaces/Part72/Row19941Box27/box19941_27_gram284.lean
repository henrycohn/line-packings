module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.Bounds

/-! # Gram checks for row 19941 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_27_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram266_right.bind (run row19941Orientation.signs 7 0x4351a251a5b4a1b454b1b051b731))).map Grid.toRows)
private def box19941_27_gram284_run0 : Option (Grid 12) := box19941_27_gram284_run0Rows.map Grid.ofRows
private theorem box19941_27_gram284_run0_eq : (box19941_27_gram266_right.bind (run row19941Orientation.signs 7 0x4351a251a5b4a1b454b1b051b731)) = box19941_27_gram284_run0 := by decide +kernel

private theorem box19941_27_gram284_run : box19941_27_gram266_right.bind (run row19941Orientation.signs 7 0x4351a251a5b4a1b454b1b051b731) = box19941_27_gram284_run0 :=
  box19941_27_gram284_run0_eq

private def box19941_27_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram284_run0 0 0 3 11 (-107299416468304) false).map Grid.toRows)
private def box19941_27_gram284_left : Option (Grid 12) := box19941_27_gram284_leftRows.map Grid.ofRows
private theorem box19941_27_gram284_left_eq : splitChild? row19941Orientation.signs box19941_27_gram284_run0 0 0 3 11 (-107299416468304) false = box19941_27_gram284_left := by decide +kernel

private def box19941_27_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram284_run0 0 0 3 11 (-107299416468304) true).map Grid.toRows)
private def box19941_27_gram284_right : Option (Grid 12) := box19941_27_gram284_rightRows.map Grid.ofRows
private theorem box19941_27_gram284_right_eq : splitChild? row19941Orientation.signs box19941_27_gram284_run0 0 0 3 11 (-107299416468304) true = box19941_27_gram284_right := by decide +kernel

private def box19941_27_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram284_left.bind (run row19941Orientation.signs 14 0x6532954163206052653265206320605250b1b073708187b381b3b731))).map Grid.toRows)
private def box19941_27_gram285_run0 : Option (Grid 12) := box19941_27_gram285_run0Rows.map Grid.ofRows
private theorem box19941_27_gram285_run0_eq : (box19941_27_gram284_left.bind (run row19941Orientation.signs 14 0x6532954163206052653265206320605250b1b073708187b381b3b731)) = box19941_27_gram285_run0 := by decide +kernel

private theorem box19941_27_gram285_run : box19941_27_gram284_left.bind (run row19941Orientation.signs 14 0x6532954163206052653265206320605250b1b073708187b381b3b731) = box19941_27_gram285_run0 :=
  box19941_27_gram285_run0_eq

private def box19941_27_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram285_run0 0 0 4 11 (62116941193960) false).map Grid.toRows)
private def box19941_27_gram285_left : Option (Grid 12) := box19941_27_gram285_leftRows.map Grid.ofRows
private theorem box19941_27_gram285_left_eq : splitChild? row19941Orientation.signs box19941_27_gram285_run0 0 0 4 11 (62116941193960) false = box19941_27_gram285_left := by decide +kernel

private def box19941_27_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram285_run0 0 0 4 11 (62116941193960) true).map Grid.toRows)
private def box19941_27_gram285_right : Option (Grid 12) := box19941_27_gram285_rightRows.map Grid.ofRows
private theorem box19941_27_gram285_right_eq : splitChild? row19941Orientation.signs box19941_27_gram285_run0 0 0 4 11 (62116941193960) true = box19941_27_gram285_right := by decide +kernel

private def box19941_27_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram285_left.bind (run row19941Orientation.signs 25 0xb6a760b4a2532153a632b671a341403184b021303210b6a7a653a25321534351a051a34153414031612043baa5b4a1b454b1))).map Grid.toRows)
private def box19941_27_gram286_run0 : Option (Grid 12) := box19941_27_gram286_run0Rows.map Grid.ofRows
private theorem box19941_27_gram286_run0_eq : (box19941_27_gram285_left.bind (run row19941Orientation.signs 25 0xb6a760b4a2532153a632b671a341403184b021303210b6a7a653a25321534351a051a34153414031612043baa5b4a1b454b1)) = box19941_27_gram286_run0 := by decide +kernel

private theorem box19941_27_gram286_run : box19941_27_gram285_left.bind (run row19941Orientation.signs 25 0xb6a760b4a2532153a632b671a341403184b021303210b6a7a653a25321534351a051a34153414031612043baa5b4a1b454b1) = box19941_27_gram286_run0 :=
  box19941_27_gram286_run0_eq

private def box19941_27_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram286_run0 0 0 1 11 (90355988240424) false).map Grid.toRows)
private def box19941_27_gram286_left : Option (Grid 12) := box19941_27_gram286_leftRows.map Grid.ofRows
private theorem box19941_27_gram286_left_eq : splitChild? row19941Orientation.signs box19941_27_gram286_run0 0 0 1 11 (90355988240424) false = box19941_27_gram286_left := by decide +kernel

private def box19941_27_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram286_run0 0 0 1 11 (90355988240424) true).map Grid.toRows)
private def box19941_27_gram286_right : Option (Grid 12) := box19941_27_gram286_rightRows.map Grid.ofRows
private theorem box19941_27_gram286_right_eq : splitChild? row19941Orientation.signs box19941_27_gram286_run0 0 0 1 11 (90355988240424) true = box19941_27_gram286_right := by decide +kernel

private def box19941_27_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram286_left.bind (run row19941Orientation.signs 32 0xb6a72153978184b0a63021306320321060b491842153b6715341403184b0a3416120817380734351a05171baa1b4a0b460b487b370b36052a5b154b150b1b671b051b731))).map Grid.toRows)
private def box19941_27_gram287_run0 : Option (Grid 12) := box19941_27_gram287_run0Rows.map Grid.ofRows
private theorem box19941_27_gram287_run0_eq : (box19941_27_gram286_left.bind (run row19941Orientation.signs 32 0xb6a72153978184b0a63021306320321060b491842153b6715341403184b0a3416120817380734351a05171baa1b4a0b460b487b370b36052a5b154b150b1b671b051b731)) = box19941_27_gram287_run0 := by decide +kernel

private def box19941_27_gram287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram287_run0.bind (run row19941Orientation.signs 2 0xb6a72153))).map Grid.toRows)
private def box19941_27_gram287_run32 : Option (Grid 12) := box19941_27_gram287_run32Rows.map Grid.ofRows
private theorem box19941_27_gram287_run32_eq : (box19941_27_gram287_run0.bind (run row19941Orientation.signs 2 0xb6a72153)) = box19941_27_gram287_run32 := by decide +kernel

private theorem box19941_27_gram287_run : box19941_27_gram286_left.bind (run row19941Orientation.signs 34 0xb6a72153978184b0a63021306320321060b491842153b6715341403184b0a3416120817380734351a05171baa1b4a0b460b487b370b36052a5b154b150b1b671b051b731) = box19941_27_gram287_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0xb6a72153978184b0a63021306320321060b491842153b6715341403184b0a3416120817380734351a05171baa1b4a0b460b487b370b36052a5b154b150b1b671b051b731 box19941_27_gram287_run0_eq (box19941_27_gram287_run32_eq)

private def box19941_27_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram287_run32 0 0 3 11 (-112947225877597) false).map Grid.toRows)
private def box19941_27_gram287_left : Option (Grid 12) := box19941_27_gram287_leftRows.map Grid.ofRows
private theorem box19941_27_gram287_left_eq : splitChild? row19941Orientation.signs box19941_27_gram287_run32 0 0 3 11 (-112947225877597) false = box19941_27_gram287_left := by decide +kernel

private def box19941_27_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram287_run32 0 0 3 11 (-112947225877597) true).map Grid.toRows)
private def box19941_27_gram287_right : Option (Grid 12) := box19941_27_gram287_rightRows.map Grid.ofRows
private theorem box19941_27_gram287_right_eq : splitChild? row19941Orientation.signs box19941_27_gram287_run32 0 0 3 11 (-112947225877597) true = box19941_27_gram287_right := by decide +kernel

private def box19941_27_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram287_left.bind (run row19941Orientation.signs 32 0x908480a3a063a653536290626052653250b184b063b092a032a08490a0b460b49084a964a8b3b6a38073a263b063a0639062927197617261a3419041403184b064b063b061b0b6302130b6a761b460b4918487b381b3b073725363b143b140b1b671b731b03164b061203210))).map Grid.toRows)
private def box19941_27_gram288_run0 : Option (Grid 12) := box19941_27_gram288_run0Rows.map Grid.ofRows
private theorem box19941_27_gram288_run0_eq : (box19941_27_gram287_left.bind (run row19941Orientation.signs 32 0x908480a3a063a653536290626052653250b184b063b092a032a08490a0b460b49084a964a8b3b6a38073a263b063a0639062927197617261a3419041403184b064b063b061b0b6302130b6a761b460b4918487b381b3b073725363b143b140b1b671b731b03164b061203210)) = box19941_27_gram288_run0 := by decide +kernel

private def box19941_27_gram288_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram288_run0.bind (run row19941Orientation.signs 22 0x908480a3a063a653536290626052653250b184b063b092a032a08490a0b460b49084a964a8b3b6a38073a263))).map Grid.toRows)
private def box19941_27_gram288_run32 : Option (Grid 12) := box19941_27_gram288_run32Rows.map Grid.ofRows
private theorem box19941_27_gram288_run32_eq : (box19941_27_gram288_run0.bind (run row19941Orientation.signs 22 0x908480a3a063a653536290626052653250b184b063b092a032a08490a0b460b49084a964a8b3b6a38073a263)) = box19941_27_gram288_run32 := by decide +kernel

private theorem box19941_27_gram288_run : box19941_27_gram287_left.bind (run row19941Orientation.signs 54 0x908480a3a063a653536290626052653250b184b063b092a032a08490a0b460b49084a964a8b3b6a38073a263b063a0639062927197617261a3419041403184b064b063b061b0b6302130b6a761b460b4918487b381b3b073725363b143b140b1b671b731b03164b061203210) = box19941_27_gram288_run32 :=
  run_from_eq row19941Orientation.signs 32 22 0x908480a3a063a653536290626052653250b184b063b092a032a08490a0b460b49084a964a8b3b6a38073a263b063a0639062927197617261a3419041403184b064b063b061b0b6302130b6a761b460b4918487b381b3b073725363b143b140b1b671b731b03164b061203210 box19941_27_gram288_run0_eq (box19941_27_gram288_run32_eq)

def box19941_27_gram288 : Tree 12 := .close 54 0x908480a3a063a653536290626052653250b184b063b092a032a08490a0b460b49084a964a8b3b6a38073a263b063a0639062927197617261a3419041403184b064b063b061b0b6302130b6a761b460b4918487b381b3b073725363b143b140b1b671b731b03164b061203210
private theorem box19941_27_gram288_checked : box19941_27_gram288.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram287_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram288_run (by decide +kernel)

private def box19941_27_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram287_right.bind (run row19941Orientation.signs 32 0x908480b3b093b0839062605265329231903184b093b063b0b6908490b980b94093b891b4809460949084906292b18490b980b94060b49184b654215390626052653292b1b25184b064b0b980b940213063203210b6a7907660b491848173807321536052653250b1978153419041403184b0a63021306320321043ba60b4918487b381b3a0b370b3b073215321303210))).map Grid.toRows)
private def box19941_27_gram289_run0 : Option (Grid 12) := box19941_27_gram289_run0Rows.map Grid.ofRows
private theorem box19941_27_gram289_run0_eq : (box19941_27_gram287_right.bind (run row19941Orientation.signs 32 0x908480b3b093b0839062605265329231903184b093b063b0b6908490b980b94093b891b4809460949084906292b18490b980b94060b49184b654215390626052653292b1b25184b064b0b980b940213063203210b6a7907660b491848173807321536052653250b1978153419041403184b0a63021306320321043ba60b4918487b381b3a0b370b3b073215321303210)) = box19941_27_gram289_run0 := by decide +kernel

private def box19941_27_gram289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram289_run0.bind (run row19941Orientation.signs 32 0x908480b3b093b0839062605265329231903184b093b063b0b6908490b980b94093b891b4809460949084906292b18490b980b94060b49184b654215390626052653292b1b25184b064b0b980b9402130))).map Grid.toRows)
private def box19941_27_gram289_run32 : Option (Grid 12) := box19941_27_gram289_run32Rows.map Grid.ofRows
private theorem box19941_27_gram289_run32_eq : (box19941_27_gram289_run0.bind (run row19941Orientation.signs 32 0x908480b3b093b0839062605265329231903184b093b063b0b6908490b980b94093b891b4809460949084906292b18490b980b94060b49184b654215390626052653292b1b25184b064b0b980b9402130)) = box19941_27_gram289_run32 := by decide +kernel

private def box19941_27_gram289_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram289_run32.bind (run row19941Orientation.signs 8 0x908480b3b093b0839062605265329231))).map Grid.toRows)
private def box19941_27_gram289_run64 : Option (Grid 12) := box19941_27_gram289_run64Rows.map Grid.ofRows
private theorem box19941_27_gram289_run64_eq : (box19941_27_gram289_run32.bind (run row19941Orientation.signs 8 0x908480b3b093b0839062605265329231)) = box19941_27_gram289_run64 := by decide +kernel

private theorem box19941_27_gram289_run : box19941_27_gram287_right.bind (run row19941Orientation.signs 72 0x908480b3b093b0839062605265329231903184b093b063b0b6908490b980b94093b891b4809460949084906292b18490b980b94060b49184b654215390626052653292b1b25184b064b0b980b940213063203210b6a7907660b491848173807321536052653250b1978153419041403184b0a63021306320321043ba60b4918487b381b3a0b370b3b073215321303210) = box19941_27_gram289_run64 :=
  run_from_eq row19941Orientation.signs 32 40 0x908480b3b093b0839062605265329231903184b093b063b0b6908490b980b94093b891b4809460949084906292b18490b980b94060b49184b654215390626052653292b1b25184b064b0b980b940213063203210b6a7907660b491848173807321536052653250b1978153419041403184b0a63021306320321043ba60b4918487b381b3a0b370b3b073215321303210 box19941_27_gram289_run0_eq (run_from_eq row19941Orientation.signs 32 8 0x908480b3b093b0839062605265329231903184b093b063b0b6908490b980b94093b891b4809460949084906292b18490b980b94060b49184b654215390626052653292b1b25184b064b0b980b9402130 box19941_27_gram289_run32_eq (box19941_27_gram289_run64_eq))

def box19941_27_gram289 : Tree 12 := .close 72 0x908480b3b093b0839062605265329231903184b093b063b0b6908490b980b94093b891b4809460949084906292b18490b980b94060b49184b654215390626052653292b1b25184b064b0b980b940213063203210b6a7907660b491848173807321536052653250b1978153419041403184b0a63021306320321043ba60b4918487b381b3a0b370b3b073215321303210
private theorem box19941_27_gram289_checked : box19941_27_gram289.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram287_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram289_run (by decide +kernel)

def box19941_27_gram287 : Tree 12 := .split 34 0xb6a72153978184b0a63021306320321060b491842153b6715341403184b0a3416120817380734351a05171baa1b4a0b460b487b370b36052a5b154b150b1b671b051b731 3 11 (-112947225877597) box19941_27_gram288 box19941_27_gram289
private theorem box19941_27_gram287_checked : box19941_27_gram287.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram286_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram287_run box19941_27_gram287_left_eq box19941_27_gram287_right_eq box19941_27_gram288_checked box19941_27_gram289_checked

private def box19941_27_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram286_right.bind (run row19941Orientation.signs 32 0x4098809480a3a063a65390626052653292b1b2515041403184b063b0b9802130321043bab6a79076b26560b4b9749174b654a8b370b3b0a3807321536052653263b19781a051b341a341534190415041403164b0a6306120321074ba43ba71bab6a7a5b4a1b460b4918487b381b370b3b07321536052a63254b1a3b143b150b140b1b671b341b731b03164b02130632061203210))).map Grid.toRows)
private def box19941_27_gram290_run0 : Option (Grid 12) := box19941_27_gram290_run0Rows.map Grid.ofRows
private theorem box19941_27_gram290_run0_eq : (box19941_27_gram286_right.bind (run row19941Orientation.signs 32 0x4098809480a3a063a65390626052653292b1b2515041403184b063b0b9802130321043bab6a79076b26560b4b9749174b654a8b370b3b0a3807321536052653263b19781a051b341a341534190415041403164b0a6306120321074ba43ba71bab6a7a5b4a1b460b4918487b381b370b3b07321536052a63254b1a3b143b150b140b1b671b341b731b03164b02130632061203210)) = box19941_27_gram290_run0 := by decide +kernel

private def box19941_27_gram290_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram290_run0.bind (run row19941Orientation.signs 32 0x4098809480a3a063a65390626052653292b1b2515041403184b063b0b9802130321043bab6a79076b26560b4b9749174b654a8b370b3b0a3807321536052653263b19781a051b341a341534190415041403164b0))).map Grid.toRows)
private def box19941_27_gram290_run32 : Option (Grid 12) := box19941_27_gram290_run32Rows.map Grid.ofRows
private theorem box19941_27_gram290_run32_eq : (box19941_27_gram290_run0.bind (run row19941Orientation.signs 32 0x4098809480a3a063a65390626052653292b1b2515041403184b063b0b9802130321043bab6a79076b26560b4b9749174b654a8b370b3b0a3807321536052653263b19781a051b341a341534190415041403164b0)) = box19941_27_gram290_run32 := by decide +kernel

private def box19941_27_gram290_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram290_run32.bind (run row19941Orientation.signs 10 0x4098809480a3a063a65390626052653292b1b251))).map Grid.toRows)
private def box19941_27_gram290_run64 : Option (Grid 12) := box19941_27_gram290_run64Rows.map Grid.ofRows
private theorem box19941_27_gram290_run64_eq : (box19941_27_gram290_run32.bind (run row19941Orientation.signs 10 0x4098809480a3a063a65390626052653292b1b251)) = box19941_27_gram290_run64 := by decide +kernel

private theorem box19941_27_gram290_run : box19941_27_gram286_right.bind (run row19941Orientation.signs 74 0x4098809480a3a063a65390626052653292b1b2515041403184b063b0b9802130321043bab6a79076b26560b4b9749174b654a8b370b3b0a3807321536052653263b19781a051b341a341534190415041403164b0a6306120321074ba43ba71bab6a7a5b4a1b460b4918487b381b370b3b07321536052a63254b1a3b143b150b140b1b671b341b731b03164b02130632061203210) = box19941_27_gram290_run64 :=
  run_from_eq row19941Orientation.signs 32 42 0x4098809480a3a063a65390626052653292b1b2515041403184b063b0b9802130321043bab6a79076b26560b4b9749174b654a8b370b3b0a3807321536052653263b19781a051b341a341534190415041403164b0a6306120321074ba43ba71bab6a7a5b4a1b460b4918487b381b370b3b07321536052a63254b1a3b143b150b140b1b671b341b731b03164b02130632061203210 box19941_27_gram290_run0_eq (run_from_eq row19941Orientation.signs 32 10 0x4098809480a3a063a65390626052653292b1b2515041403184b063b0b9802130321043bab6a79076b26560b4b9749174b654a8b370b3b0a3807321536052653263b19781a051b341a341534190415041403164b0 box19941_27_gram290_run32_eq (box19941_27_gram290_run64_eq))

def box19941_27_gram290 : Tree 12 := .close 74 0x4098809480a3a063a65390626052653292b1b2515041403184b063b0b9802130321043bab6a79076b26560b4b9749174b654a8b370b3b0a3807321536052653263b19781a051b341a341534190415041403164b0a6306120321074ba43ba71bab6a7a5b4a1b460b4918487b381b370b3b07321536052a63254b1a3b143b150b140b1b671b341b731b03164b02130632061203210
private theorem box19941_27_gram290_checked : box19941_27_gram290.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram286_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram290_run (by decide +kernel)

def box19941_27_gram286 : Tree 12 := .split 25 0xb6a760b4a2532153a632b671a341403184b021303210b6a7a653a25321534351a051a34153414031612043baa5b4a1b454b1 1 11 (90355988240424) box19941_27_gram287 box19941_27_gram290
private theorem box19941_27_gram286_checked : box19941_27_gram286.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram285_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram286_run box19941_27_gram286_left_eq box19941_27_gram286_right_eq box19941_27_gram287_checked box19941_27_gram290_checked

private def box19941_27_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram285_right.bind (run row19941Orientation.signs 17 0x61b484b060b4b67164b06120b6a781738073a653a3417031403143ba71baa5b4a1b4))).map Grid.toRows)
private def box19941_27_gram291_run0 : Option (Grid 12) := box19941_27_gram291_run0Rows.map Grid.ofRows
private theorem box19941_27_gram291_run0_eq : (box19941_27_gram285_right.bind (run row19941Orientation.signs 17 0x61b484b060b4b67164b06120b6a781738073a653a3417031403143ba71baa5b4a1b4)) = box19941_27_gram291_run0 := by decide +kernel

private theorem box19941_27_gram291_run : box19941_27_gram285_right.bind (run row19941Orientation.signs 17 0x61b484b060b4b67164b06120b6a781738073a653a3417031403143ba71baa5b4a1b4) = box19941_27_gram291_run0 :=
  box19941_27_gram291_run0_eq

private def box19941_27_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram291_run0 0 0 1 11 (90355988240424) false).map Grid.toRows)
private def box19941_27_gram291_left : Option (Grid 12) := box19941_27_gram291_leftRows.map Grid.ofRows
private theorem box19941_27_gram291_left_eq : splitChild? row19941Orientation.signs box19941_27_gram291_run0 0 0 1 11 (90355988240424) false = box19941_27_gram291_left := by decide +kernel

private def box19941_27_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram291_run0 0 0 1 11 (90355988240424) true).map Grid.toRows)
private def box19941_27_gram291_right : Option (Grid 12) := box19941_27_gram291_rightRows.map Grid.ofRows
private theorem box19941_27_gram291_right_eq : splitChild? row19941Orientation.signs box19941_27_gram291_run0 0 0 1 11 (90355988240424) true = box19941_27_gram291_right := by decide +kernel

private def box19941_27_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram291_left.bind (run row19941Orientation.signs 20 0xb6a7a63060b4b671a05170316320612074ba71baa1b460b46052a3b150b140b1b671b051b7316120))).map Grid.toRows)
private def box19941_27_gram292_run0 : Option (Grid 12) := box19941_27_gram292_run0Rows.map Grid.ofRows
private theorem box19941_27_gram292_run0_eq : (box19941_27_gram291_left.bind (run row19941Orientation.signs 20 0xb6a7a63060b4b671a05170316320612074ba71baa1b460b46052a3b150b140b1b671b051b7316120)) = box19941_27_gram292_run0 := by decide +kernel

private theorem box19941_27_gram292_run : box19941_27_gram291_left.bind (run row19941Orientation.signs 20 0xb6a7a63060b4b671a05170316320612074ba71baa1b460b46052a3b150b140b1b671b051b7316120) = box19941_27_gram292_run0 :=
  box19941_27_gram292_run0_eq

private def box19941_27_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram292_run0 0 0 4 11 (67764750603253) false).map Grid.toRows)
private def box19941_27_gram292_left : Option (Grid 12) := box19941_27_gram292_leftRows.map Grid.ofRows
private theorem box19941_27_gram292_left_eq : splitChild? row19941Orientation.signs box19941_27_gram292_run0 0 0 4 11 (67764750603253) false = box19941_27_gram292_left := by decide +kernel

private def box19941_27_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram292_run0 0 0 4 11 (67764750603253) true).map Grid.toRows)
private def box19941_27_gram292_right : Option (Grid 12) := box19941_27_gram292_rightRows.map Grid.ofRows
private theorem box19941_27_gram292_right_eq : splitChild? row19941Orientation.signs box19941_27_gram292_run0 0 0 4 11 (67764750603253) true = box19941_27_gram292_right := by decide +kernel

private def box19941_27_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram292_left.bind (run row19941Orientation.signs 32 0xb980b94090659574b054b063906250626532b6a192719761726163a0726021303210a07621b561a5a675b26561b460b4b6546152a632653264b1a341403163b0637021306120321061b460b49184b6548173a2532153653264b143a19781b6714351a0515341703184b06370612075ba43ba71baa5b4a1b461b460b454b140b1))).map Grid.toRows)
private def box19941_27_gram293_run0 : Option (Grid 12) := box19941_27_gram293_run0Rows.map Grid.ofRows
private theorem box19941_27_gram293_run0_eq : (box19941_27_gram292_left.bind (run row19941Orientation.signs 32 0xb980b94090659574b054b063906250626532b6a192719761726163a0726021303210a07621b561a5a675b26561b460b4b6546152a632653264b1a341403163b0637021306120321061b460b49184b6548173a2532153653264b143a19781b6714351a0515341703184b06370612075ba43ba71baa5b4a1b461b460b454b140b1)) = box19941_27_gram293_run0 := by decide +kernel

private def box19941_27_gram293_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram293_run0.bind (run row19941Orientation.signs 32 0xb980b94090659574b054b063906250626532b6a192719761726163a0726021303210a07621b561a5a675b26561b460b4b6546152a632653264b1a341403163b0))).map Grid.toRows)
private def box19941_27_gram293_run32 : Option (Grid 12) := box19941_27_gram293_run32Rows.map Grid.ofRows
private theorem box19941_27_gram293_run32_eq : (box19941_27_gram293_run0.bind (run row19941Orientation.signs 32 0xb980b94090659574b054b063906250626532b6a192719761726163a0726021303210a07621b561a5a675b26561b460b4b6546152a632653264b1a341403163b0)) = box19941_27_gram293_run32 := by decide +kernel

private theorem box19941_27_gram293_run : box19941_27_gram292_left.bind (run row19941Orientation.signs 64 0xb980b94090659574b054b063906250626532b6a192719761726163a0726021303210a07621b561a5a675b26561b460b4b6546152a632653264b1a341403163b0637021306120321061b460b49184b6548173a2532153653264b143a19781b6714351a0515341703184b06370612075ba43ba71baa5b4a1b461b460b454b140b1) = box19941_27_gram293_run32 :=
  run_from_eq row19941Orientation.signs 32 32 0xb980b94090659574b054b063906250626532b6a192719761726163a0726021303210a07621b561a5a675b26561b460b4b6546152a632653264b1a341403163b0637021306120321061b460b49184b6548173a2532153653264b143a19781b6714351a0515341703184b06370612075ba43ba71baa5b4a1b461b460b454b140b1 box19941_27_gram293_run0_eq (box19941_27_gram293_run32_eq)

def box19941_27_gram293 : Tree 12 := .close 64 0xb980b94090659574b054b063906250626532b6a192719761726163a0726021303210a07621b561a5a675b26561b460b4b6546152a632653264b1a341403163b0637021306120321061b460b49184b6548173a2532153653264b143a19781b6714351a0515341703184b06370612075ba43ba71baa5b4a1b461b460b454b140b1
private theorem box19941_27_gram293_checked : box19941_27_gram293.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram292_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram293_run (by decide +kernel)

private def box19941_27_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram292_right.bind (run row19941Orientation.signs 32 0x10b550b4b064b054b063b653536250626052653264b063b0b6a765a7a675637560b4b674653275b164b1b7a175a16370a630612074ba71baa5b4a1b461b4a0b454b140b1))).map Grid.toRows)
private def box19941_27_gram294_run0 : Option (Grid 12) := box19941_27_gram294_run0Rows.map Grid.ofRows
private theorem box19941_27_gram294_run0_eq : (box19941_27_gram292_right.bind (run row19941Orientation.signs 32 0x10b550b4b064b054b063b653536250626052653264b063b0b6a765a7a675637560b4b674653275b164b1b7a175a16370a630612074ba71baa5b4a1b461b4a0b454b140b1)) = box19941_27_gram294_run0 := by decide +kernel

private def box19941_27_gram294_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram294_run0.bind (run row19941Orientation.signs 2 0x10b550b4))).map Grid.toRows)
private def box19941_27_gram294_run32 : Option (Grid 12) := box19941_27_gram294_run32Rows.map Grid.ofRows
private theorem box19941_27_gram294_run32_eq : (box19941_27_gram294_run0.bind (run row19941Orientation.signs 2 0x10b550b4)) = box19941_27_gram294_run32 := by decide +kernel

private theorem box19941_27_gram294_run : box19941_27_gram292_right.bind (run row19941Orientation.signs 34 0x10b550b4b064b054b063b653536250626052653264b063b0b6a765a7a675637560b4b674653275b164b1b7a175a16370a630612074ba71baa5b4a1b461b4a0b454b140b1) = box19941_27_gram294_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x10b550b4b064b054b063b653536250626052653264b063b0b6a765a7a675637560b4b674653275b164b1b7a175a16370a630612074ba71baa5b4a1b461b4a0b454b140b1 box19941_27_gram294_run0_eq (box19941_27_gram294_run32_eq)

def box19941_27_gram294 : Tree 12 := .close 34 0x10b550b4b064b054b063b653536250626052653264b063b0b6a765a7a675637560b4b674653275b164b1b7a175a16370a630612074ba71baa5b4a1b461b4a0b454b140b1
private theorem box19941_27_gram294_checked : box19941_27_gram294.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram292_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram294_run (by decide +kernel)

def box19941_27_gram292 : Tree 12 := .split 20 0xb6a7a63060b4b671a05170316320612074ba71baa1b460b46052a3b150b140b1b671b051b7316120 4 11 (67764750603253) box19941_27_gram293 box19941_27_gram294
private theorem box19941_27_gram292_checked : box19941_27_gram292.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram291_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram292_run box19941_27_gram292_left_eq box19941_27_gram292_right_eq box19941_27_gram293_checked box19941_27_gram294_checked

private def box19941_27_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram291_right.bind (run row19941Orientation.signs 32 0x84908410409880948173807390626052653292b150b1b2519041403184b063b0b980b6302130321043ba9076b26560b4b974917487b381b3b073807321536052653250b197816381b671b341534190417031403121306120321074ba43ba71bab6a7a1b461b460b4918487b381b3b073a6532153605264b154b1a3b153b143b150b140b1b671b341b731b0316120))).map Grid.toRows)
private def box19941_27_gram295_run0 : Option (Grid 12) := box19941_27_gram295_run0Rows.map Grid.ofRows
private theorem box19941_27_gram295_run0_eq : (box19941_27_gram291_right.bind (run row19941Orientation.signs 32 0x84908410409880948173807390626052653292b150b1b2519041403184b063b0b980b6302130321043ba9076b26560b4b974917487b381b3b073807321536052653250b197816381b671b341534190417031403121306120321074ba43ba71bab6a7a1b461b460b4918487b381b3b073a6532153605264b154b1a3b153b143b150b140b1b671b341b731b0316120)) = box19941_27_gram295_run0 := by decide +kernel

private def box19941_27_gram295_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram295_run0.bind (run row19941Orientation.signs 32 0x84908410409880948173807390626052653292b150b1b2519041403184b063b0b980b6302130321043ba9076b26560b4b974917487b381b3b073807321536052653250b197816381b671b3415341))).map Grid.toRows)
private def box19941_27_gram295_run32 : Option (Grid 12) := box19941_27_gram295_run32Rows.map Grid.ofRows
private theorem box19941_27_gram295_run32_eq : (box19941_27_gram295_run0.bind (run row19941Orientation.signs 32 0x84908410409880948173807390626052653292b150b1b2519041403184b063b0b980b6302130321043ba9076b26560b4b974917487b381b3b073807321536052653250b197816381b671b3415341)) = box19941_27_gram295_run32 := by decide +kernel

private def box19941_27_gram295_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram295_run32.bind (run row19941Orientation.signs 7 0x8490841040988094817380739062))).map Grid.toRows)
private def box19941_27_gram295_run64 : Option (Grid 12) := box19941_27_gram295_run64Rows.map Grid.ofRows
private theorem box19941_27_gram295_run64_eq : (box19941_27_gram295_run32.bind (run row19941Orientation.signs 7 0x8490841040988094817380739062)) = box19941_27_gram295_run64 := by decide +kernel

private theorem box19941_27_gram295_run : box19941_27_gram291_right.bind (run row19941Orientation.signs 71 0x84908410409880948173807390626052653292b150b1b2519041403184b063b0b980b6302130321043ba9076b26560b4b974917487b381b3b073807321536052653250b197816381b671b341534190417031403121306120321074ba43ba71bab6a7a1b461b460b4918487b381b3b073a6532153605264b154b1a3b153b143b150b140b1b671b341b731b0316120) = box19941_27_gram295_run64 :=
  run_from_eq row19941Orientation.signs 32 39 0x84908410409880948173807390626052653292b150b1b2519041403184b063b0b980b6302130321043ba9076b26560b4b974917487b381b3b073807321536052653250b197816381b671b341534190417031403121306120321074ba43ba71bab6a7a1b461b460b4918487b381b3b073a6532153605264b154b1a3b153b143b150b140b1b671b341b731b0316120 box19941_27_gram295_run0_eq (run_from_eq row19941Orientation.signs 32 7 0x84908410409880948173807390626052653292b150b1b2519041403184b063b0b980b6302130321043ba9076b26560b4b974917487b381b3b073807321536052653250b197816381b671b3415341 box19941_27_gram295_run32_eq (box19941_27_gram295_run64_eq))

def box19941_27_gram295 : Tree 12 := .close 71 0x84908410409880948173807390626052653292b150b1b2519041403184b063b0b980b6302130321043ba9076b26560b4b974917487b381b3b073807321536052653250b197816381b671b341534190417031403121306120321074ba43ba71bab6a7a1b461b460b4918487b381b3b073a6532153605264b154b1a3b153b143b150b140b1b671b341b731b0316120
private theorem box19941_27_gram295_checked : box19941_27_gram295.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram291_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram295_run (by decide +kernel)

def box19941_27_gram291 : Tree 12 := .split 17 0x61b484b060b4b67164b06120b6a781738073a653a3417031403143ba71baa5b4a1b4 1 11 (90355988240424) box19941_27_gram292 box19941_27_gram295
private theorem box19941_27_gram291_checked : box19941_27_gram291.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram285_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram291_run box19941_27_gram291_left_eq box19941_27_gram291_right_eq box19941_27_gram292_checked box19941_27_gram295_checked

def box19941_27_gram285 : Tree 12 := .split 14 0x6532954163206052653265206320605250b1b073708187b381b3b731 4 11 (62116941193960) box19941_27_gram286 box19941_27_gram291
private theorem box19941_27_gram285_checked : box19941_27_gram285.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram284_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram285_run box19941_27_gram285_left_eq box19941_27_gram285_right_eq box19941_27_gram286_checked box19941_27_gram291_checked

private def box19941_27_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram284_right.bind (run row19941Orientation.signs 10 0x6532657163206120605250b1b073708187b381b3))).map Grid.toRows)
private def box19941_27_gram296_run0 : Option (Grid 12) := box19941_27_gram296_run0Rows.map Grid.ofRows
private theorem box19941_27_gram296_run0_eq : (box19941_27_gram284_right.bind (run row19941Orientation.signs 10 0x6532657163206120605250b1b073708187b381b3)) = box19941_27_gram296_run0 := by decide +kernel

private theorem box19941_27_gram296_run : box19941_27_gram284_right.bind (run row19941Orientation.signs 10 0x6532657163206120605250b1b073708187b381b3) = box19941_27_gram296_run0 :=
  box19941_27_gram296_run0_eq

private def box19941_27_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram296_run0 0 0 4 11 (62116941193960) false).map Grid.toRows)
private def box19941_27_gram296_left : Option (Grid 12) := box19941_27_gram296_leftRows.map Grid.ofRows
private theorem box19941_27_gram296_left_eq : splitChild? row19941Orientation.signs box19941_27_gram296_run0 0 0 4 11 (62116941193960) false = box19941_27_gram296_left := by decide +kernel

private def box19941_27_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram296_run0 0 0 4 11 (62116941193960) true).map Grid.toRows)
private def box19941_27_gram296_right : Option (Grid 12) := box19941_27_gram296_rightRows.map Grid.ofRows
private theorem box19941_27_gram296_right_eq : splitChild? row19941Orientation.signs box19941_27_gram296_run0 0 0 4 11 (62116941193960) true = box19941_27_gram296_right := by decide +kernel

private def box19941_27_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram296_left.bind (run row19941Orientation.signs 29 0xb6a72153a63263203210a2532153605250b1b73021303210b0a3a341a5b3a65321534351a0517051a34153415041403175ba43baa5b4a1b454b1))).map Grid.toRows)
private def box19941_27_gram297_run0 : Option (Grid 12) := box19941_27_gram297_run0Rows.map Grid.ofRows
private theorem box19941_27_gram297_run0_eq : (box19941_27_gram296_left.bind (run row19941Orientation.signs 29 0xb6a72153a63263203210a2532153605250b1b73021303210b0a3a341a5b3a65321534351a0517051a34153415041403175ba43baa5b4a1b454b1)) = box19941_27_gram297_run0 := by decide +kernel

private theorem box19941_27_gram297_run : box19941_27_gram296_left.bind (run row19941Orientation.signs 29 0xb6a72153a63263203210a2532153605250b1b73021303210b0a3a341a5b3a65321534351a0517051a34153415041403175ba43baa5b4a1b454b1) = box19941_27_gram297_run0 :=
  box19941_27_gram297_run0_eq

private def box19941_27_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram297_run0 0 0 1 11 (90355988240424) false).map Grid.toRows)
private def box19941_27_gram297_left : Option (Grid 12) := box19941_27_gram297_leftRows.map Grid.ofRows
private theorem box19941_27_gram297_left_eq : splitChild? row19941Orientation.signs box19941_27_gram297_run0 0 0 1 11 (90355988240424) false = box19941_27_gram297_left := by decide +kernel

private def box19941_27_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram297_run0 0 0 1 11 (90355988240424) true).map Grid.toRows)
private def box19941_27_gram297_right : Option (Grid 12) := box19941_27_gram297_rightRows.map Grid.ofRows
private theorem box19941_27_gram297_right_eq : splitChild? row19941Orientation.signs box19941_27_gram297_run0 0 0 1 11 (90355988240424) true = box19941_27_gram297_right := by decide +kernel

private def box19941_27_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram297_left.bind (run row19941Orientation.signs 18 0x546064506540653065206320531060b46052653254b150b140b1b051b03164b063203210))).map Grid.toRows)
private def box19941_27_gram298_run0 : Option (Grid 12) := box19941_27_gram298_run0Rows.map Grid.ofRows
private theorem box19941_27_gram298_run0_eq : (box19941_27_gram297_left.bind (run row19941Orientation.signs 18 0x546064506540653065206320531060b46052653254b150b140b1b051b03164b063203210)) = box19941_27_gram298_run0 := by decide +kernel

private theorem box19941_27_gram298_run : box19941_27_gram297_left.bind (run row19941Orientation.signs 18 0x546064506540653065206320531060b46052653254b150b140b1b051b03164b063203210) = box19941_27_gram298_run0 :=
  box19941_27_gram298_run0_eq

def box19941_27_gram298 : Tree 12 := .close 18 0x546064506540653065206320531060b46052653254b150b140b1b051b03164b063203210
private theorem box19941_27_gram298_checked : box19941_27_gram298.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram297_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram298_run (by decide +kernel)

private def box19941_27_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram297_right.bind (run row19941Orientation.signs 32 0xa362a35163b0b63063203210b6a721b5a675a5b3a2b3a653b253a25353626052653260325341b73021306320321075ba21b5a5b4a1b4b253605254b150b1b251b051))).map Grid.toRows)
private def box19941_27_gram299_run0 : Option (Grid 12) := box19941_27_gram299_run0Rows.map Grid.ofRows
private theorem box19941_27_gram299_run0_eq : (box19941_27_gram297_right.bind (run row19941Orientation.signs 32 0xa362a35163b0b63063203210b6a721b5a675a5b3a2b3a653b253a25353626052653260325341b73021306320321075ba21b5a5b4a1b4b253605254b150b1b251b051)) = box19941_27_gram299_run0 := by decide +kernel

private def box19941_27_gram299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram299_run0.bind (run row19941Orientation.signs 1 0xa362))).map Grid.toRows)
private def box19941_27_gram299_run32 : Option (Grid 12) := box19941_27_gram299_run32Rows.map Grid.ofRows
private theorem box19941_27_gram299_run32_eq : (box19941_27_gram299_run0.bind (run row19941Orientation.signs 1 0xa362)) = box19941_27_gram299_run32 := by decide +kernel

private theorem box19941_27_gram299_run : box19941_27_gram297_right.bind (run row19941Orientation.signs 33 0xa362a35163b0b63063203210b6a721b5a675a5b3a2b3a653b253a25353626052653260325341b73021306320321075ba21b5a5b4a1b4b253605254b150b1b251b051) = box19941_27_gram299_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0xa362a35163b0b63063203210b6a721b5a675a5b3a2b3a653b253a25353626052653260325341b73021306320321075ba21b5a5b4a1b4b253605254b150b1b251b051 box19941_27_gram299_run0_eq (box19941_27_gram299_run32_eq)

def box19941_27_gram299 : Tree 12 := .close 33 0xa362a35163b0b63063203210b6a721b5a675a5b3a2b3a653b253a25353626052653260325341b73021306320321075ba21b5a5b4a1b4b253605254b150b1b251b051
private theorem box19941_27_gram299_checked : box19941_27_gram299.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram297_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram299_run (by decide +kernel)

def box19941_27_gram297 : Tree 12 := .split 29 0xb6a72153a63263203210a2532153605250b1b73021303210b0a3a341a5b3a65321534351a0517051a34153415041403175ba43baa5b4a1b454b1 1 11 (90355988240424) box19941_27_gram298 box19941_27_gram299
private theorem box19941_27_gram297_checked : box19941_27_gram297.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram296_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram297_run box19941_27_gram297_left_eq box19941_27_gram297_right_eq box19941_27_gram298_checked box19941_27_gram299_checked

private def box19941_27_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram296_right.bind (run row19941Orientation.signs 5 0xb073703143ba71baa1b4))).map Grid.toRows)
private def box19941_27_gram300_run0 : Option (Grid 12) := box19941_27_gram300_run0Rows.map Grid.ofRows
private theorem box19941_27_gram300_run0_eq : (box19941_27_gram296_right.bind (run row19941Orientation.signs 5 0xb073703143ba71baa1b4)) = box19941_27_gram300_run0 := by decide +kernel

private theorem box19941_27_gram300_run : box19941_27_gram296_right.bind (run row19941Orientation.signs 5 0xb073703143ba71baa1b4) = box19941_27_gram300_run0 :=
  box19941_27_gram300_run0_eq

private def box19941_27_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram300_run0 0 0 1 11 (90355988240424) false).map Grid.toRows)
private def box19941_27_gram300_left : Option (Grid 12) := box19941_27_gram300_leftRows.map Grid.ofRows
private theorem box19941_27_gram300_left_eq : splitChild? row19941Orientation.signs box19941_27_gram300_run0 0 0 1 11 (90355988240424) false = box19941_27_gram300_left := by decide +kernel

private def box19941_27_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram300_run0 0 0 1 11 (90355988240424) true).map Grid.toRows)
private def box19941_27_gram300_right : Option (Grid 12) := box19941_27_gram300_rightRows.map Grid.ofRows
private theorem box19941_27_gram300_right_eq : splitChild? row19941Orientation.signs box19941_27_gram300_run0 0 0 1 11 (90355988240424) true = box19941_27_gram300_right := by decide +kernel

private def box19941_27_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram300_left.bind (run row19941Orientation.signs 32 0x6094908480b390626052653264b150b140b1635190419231b03184b061b021303210b6a760b49384918484b381b380b340b321538143b0436052a63243b150b1b671b341a341321043bab6a7b073a653a253215361526532a5b1a3b14351a341534184b0b730632043ba71baa1b4605254b1a3b150b140b1b051b341))).map Grid.toRows)
private def box19941_27_gram301_run0 : Option (Grid 12) := box19941_27_gram301_run0Rows.map Grid.ofRows
private theorem box19941_27_gram301_run0_eq : (box19941_27_gram300_left.bind (run row19941Orientation.signs 32 0x6094908480b390626052653264b150b140b1635190419231b03184b061b021303210b6a760b49384918484b381b380b340b321538143b0436052a63243b150b1b671b341a341321043bab6a7b073a653a253215361526532a5b1a3b14351a341534184b0b730632043ba71baa1b4605254b1a3b150b140b1b051b341)) = box19941_27_gram301_run0 := by decide +kernel

private def box19941_27_gram301_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram301_run0.bind (run row19941Orientation.signs 30 0x6094908480b390626052653264b150b140b1635190419231b03184b061b021303210b6a760b49384918484b381b380b340b321538143b0436052a632))).map Grid.toRows)
private def box19941_27_gram301_run32 : Option (Grid 12) := box19941_27_gram301_run32Rows.map Grid.ofRows
private theorem box19941_27_gram301_run32_eq : (box19941_27_gram301_run0.bind (run row19941Orientation.signs 30 0x6094908480b390626052653264b150b140b1635190419231b03184b061b021303210b6a760b49384918484b381b380b340b321538143b0436052a632)) = box19941_27_gram301_run32 := by decide +kernel

private theorem box19941_27_gram301_run : box19941_27_gram300_left.bind (run row19941Orientation.signs 62 0x6094908480b390626052653264b150b140b1635190419231b03184b061b021303210b6a760b49384918484b381b380b340b321538143b0436052a63243b150b1b671b341a341321043bab6a7b073a653a253215361526532a5b1a3b14351a341534184b0b730632043ba71baa1b4605254b1a3b150b140b1b051b341) = box19941_27_gram301_run32 :=
  run_from_eq row19941Orientation.signs 32 30 0x6094908480b390626052653264b150b140b1635190419231b03184b061b021303210b6a760b49384918484b381b380b340b321538143b0436052a63243b150b1b671b341a341321043bab6a7b073a653a253215361526532a5b1a3b14351a341534184b0b730632043ba71baa1b4605254b1a3b150b140b1b051b341 box19941_27_gram301_run0_eq (box19941_27_gram301_run32_eq)

def box19941_27_gram301 : Tree 12 := .close 62 0x6094908480b390626052653264b150b140b1635190419231b03184b061b021303210b6a760b49384918484b381b380b340b321538143b0436052a63243b150b1b671b341a341321043bab6a7b073a653a253215361526532a5b1a3b14351a341534184b0b730632043ba71baa1b4605254b1a3b150b140b1b051b341
private theorem box19941_27_gram301_checked : box19941_27_gram301.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram300_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram301_run (by decide +kernel)

private def box19941_27_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram300_right.bind (run row19941Orientation.signs 32 0xa2b3a263b253536263b0b6303210b6a721b560b4b2535362b632a632b671b251a34140312130632061203210b6a721b5a653b253a2534351a3415341b7306052a5b154b150b1b251b051))).map Grid.toRows)
private def box19941_27_gram302_run0 : Option (Grid 12) := box19941_27_gram302_run0Rows.map Grid.ofRows
private theorem box19941_27_gram302_run0_eq : (box19941_27_gram300_right.bind (run row19941Orientation.signs 32 0xa2b3a263b253536263b0b6303210b6a721b560b4b2535362b632a632b671b251a34140312130632061203210b6a721b5a653b253a2534351a3415341b7306052a5b154b150b1b251b051)) = box19941_27_gram302_run0 := by decide +kernel

private def box19941_27_gram302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram302_run0.bind (run row19941Orientation.signs 5 0xa2b3a263b253536263b0))).map Grid.toRows)
private def box19941_27_gram302_run32 : Option (Grid 12) := box19941_27_gram302_run32Rows.map Grid.ofRows
private theorem box19941_27_gram302_run32_eq : (box19941_27_gram302_run0.bind (run row19941Orientation.signs 5 0xa2b3a263b253536263b0)) = box19941_27_gram302_run32 := by decide +kernel

private theorem box19941_27_gram302_run : box19941_27_gram300_right.bind (run row19941Orientation.signs 37 0xa2b3a263b253536263b0b6303210b6a721b560b4b2535362b632a632b671b251a34140312130632061203210b6a721b5a653b253a2534351a3415341b7306052a5b154b150b1b251b051) = box19941_27_gram302_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0xa2b3a263b253536263b0b6303210b6a721b560b4b2535362b632a632b671b251a34140312130632061203210b6a721b5a653b253a2534351a3415341b7306052a5b154b150b1b251b051 box19941_27_gram302_run0_eq (box19941_27_gram302_run32_eq)

def box19941_27_gram302 : Tree 12 := .close 37 0xa2b3a263b253536263b0b6303210b6a721b560b4b2535362b632a632b671b251a34140312130632061203210b6a721b5a653b253a2534351a3415341b7306052a5b154b150b1b251b051
private theorem box19941_27_gram302_checked : box19941_27_gram302.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram300_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram302_run (by decide +kernel)

def box19941_27_gram300 : Tree 12 := .split 5 0xb073703143ba71baa1b4 1 11 (90355988240424) box19941_27_gram301 box19941_27_gram302
private theorem box19941_27_gram300_checked : box19941_27_gram300.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram296_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram300_run box19941_27_gram300_left_eq box19941_27_gram300_right_eq box19941_27_gram301_checked box19941_27_gram302_checked

def box19941_27_gram296 : Tree 12 := .split 10 0x6532657163206120605250b1b073708187b381b3 4 11 (62116941193960) box19941_27_gram297 box19941_27_gram300
private theorem box19941_27_gram296_checked : box19941_27_gram296.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram284_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram296_run box19941_27_gram296_left_eq box19941_27_gram296_right_eq box19941_27_gram297_checked box19941_27_gram300_checked

def box19941_27_gram284 : Tree 12 := .split 7 0x4351a251a5b4a1b454b1b051b731 3 11 (-107299416468304) box19941_27_gram285 box19941_27_gram296
theorem box19941_27_gram284_checked : box19941_27_gram284.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram266_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram284_run box19941_27_gram284_left_eq box19941_27_gram284_right_eq box19941_27_gram285_checked box19941_27_gram296_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
