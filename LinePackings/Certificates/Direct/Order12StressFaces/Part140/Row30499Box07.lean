module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30499Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30499Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30499 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30499_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30499Pattern row30499Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box30499_7_start : Option (Grid 12) := box30499_7_startRows.map Grid.ofRows
private theorem box30499_7_start_eq : (some (angleStart row30499Pattern row30499Cuts (207851678114774, 208221114021707))) = box30499_7_start := by decide +kernel

private def box30499_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_7_start.bind (run row30499Orientation.signs 8 0x70a2a07265b742a770a6a0828762a062))).map Grid.toRows)
private def box30499_7_gram0_run0 : Option (Grid 12) := box30499_7_gram0_run0Rows.map Grid.ofRows
private theorem box30499_7_gram0_run0_eq : (box30499_7_start.bind (run row30499Orientation.signs 8 0x70a2a07265b742a770a6a0828762a062)) = box30499_7_gram0_run0 := by decide +kernel

private theorem box30499_7_gram0_run : box30499_7_start.bind (run row30499Orientation.signs 8 0x70a2a07265b742a770a6a0828762a062) = box30499_7_gram0_run0 :=
  box30499_7_gram0_run0_eq

private def box30499_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_7_gram0_run0 0 0 5 10 (80795210297794) false).map Grid.toRows)
private def box30499_7_gram0_left : Option (Grid 12) := box30499_7_gram0_leftRows.map Grid.ofRows
private theorem box30499_7_gram0_left_eq : splitChild? row30499Orientation.signs box30499_7_gram0_run0 0 0 5 10 (80795210297794) false = box30499_7_gram0_left := by decide +kernel

private def box30499_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_7_gram0_run0 0 0 5 10 (80795210297794) true).map Grid.toRows)
private def box30499_7_gram0_right : Option (Grid 12) := box30499_7_gram0_rightRows.map Grid.ofRows
private theorem box30499_7_gram0_right_eq : splitChild? row30499Orientation.signs box30499_7_gram0_run0 0 0 5 10 (80795210297794) true = box30499_7_gram0_right := by decide +kernel

private def box30499_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_7_gram0_left.bind (run row30499Orientation.signs 5 0x215095b765a775a250a2))).map Grid.toRows)
private def box30499_7_gram1_run0 : Option (Grid 12) := box30499_7_gram1_run0Rows.map Grid.ofRows
private theorem box30499_7_gram1_run0_eq : (box30499_7_gram0_left.bind (run row30499Orientation.signs 5 0x215095b765a775a250a2)) = box30499_7_gram1_run0 := by decide +kernel

private theorem box30499_7_gram1_run : box30499_7_gram0_left.bind (run row30499Orientation.signs 5 0x215095b765a775a250a2) = box30499_7_gram1_run0 :=
  box30499_7_gram1_run0_eq

private def box30499_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_7_gram1_run0 0 0 5 10 (53145590351446) false).map Grid.toRows)
private def box30499_7_gram1_left : Option (Grid 12) := box30499_7_gram1_leftRows.map Grid.ofRows
private theorem box30499_7_gram1_left_eq : splitChild? row30499Orientation.signs box30499_7_gram1_run0 0 0 5 10 (53145590351446) false = box30499_7_gram1_left := by decide +kernel

private def box30499_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_7_gram1_run0 0 0 5 10 (53145590351446) true).map Grid.toRows)
private def box30499_7_gram1_right : Option (Grid 12) := box30499_7_gram1_rightRows.map Grid.ofRows
private theorem box30499_7_gram1_right_eq : splitChild? row30499Orientation.signs box30499_7_gram1_run0 0 0 5 10 (53145590351446) true = box30499_7_gram1_right := by decide +kernel

private def box30499_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_7_gram1_left.bind (run row30499Orientation.signs 21 0x754171b954b7b497b7a674a5ba75b17591a4ba6275625471712054b7b497a975b275b26575a265a2a152))).map Grid.toRows)
private def box30499_7_gram2_run0 : Option (Grid 12) := box30499_7_gram2_run0Rows.map Grid.ofRows
private theorem box30499_7_gram2_run0_eq : (box30499_7_gram1_left.bind (run row30499Orientation.signs 21 0x754171b954b7b497b7a674a5ba75b17591a4ba6275625471712054b7b497a975b275b26575a265a2a152)) = box30499_7_gram2_run0 := by decide +kernel

private theorem box30499_7_gram2_run : box30499_7_gram1_left.bind (run row30499Orientation.signs 21 0x754171b954b7b497b7a674a5ba75b17591a4ba6275625471712054b7b497a975b275b26575a265a2a152) = box30499_7_gram2_run0 :=
  box30499_7_gram2_run0_eq

def box30499_7_gram2 : Tree 12 := .close 21 0x754171b954b7b497b7a674a5ba75b17591a4ba6275625471712054b7b497a975b275b26575a265a2a152
private theorem box30499_7_gram2_checked : box30499_7_gram2.checkToFrom row30499Orientation.signs (fun _ => false) box30499_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box30499_7_gram2_run (by decide +kernel)

private def box30499_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_7_gram1_right.bind (run row30499Orientation.signs 19 0x549774a521a5a1945471549774a59175547171205497a97570a2a082756295b782a575a265a2))).map Grid.toRows)
private def box30499_7_gram3_run0 : Option (Grid 12) := box30499_7_gram3_run0Rows.map Grid.ofRows
private theorem box30499_7_gram3_run0_eq : (box30499_7_gram1_right.bind (run row30499Orientation.signs 19 0x549774a521a5a1945471549774a59175547171205497a97570a2a082756295b782a575a265a2)) = box30499_7_gram3_run0 := by decide +kernel

private theorem box30499_7_gram3_run : box30499_7_gram1_right.bind (run row30499Orientation.signs 19 0x549774a521a5a1945471549774a59175547171205497a97570a2a082756295b782a575a265a2) = box30499_7_gram3_run0 :=
  box30499_7_gram3_run0_eq

private def box30499_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_7_gram3_run0 0 0 5 10 (66970400324620) false).map Grid.toRows)
private def box30499_7_gram3_left : Option (Grid 12) := box30499_7_gram3_leftRows.map Grid.ofRows
private theorem box30499_7_gram3_left_eq : splitChild? row30499Orientation.signs box30499_7_gram3_run0 0 0 5 10 (66970400324620) false = box30499_7_gram3_left := by decide +kernel

private def box30499_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_7_gram3_run0 0 0 5 10 (66970400324620) true).map Grid.toRows)
private def box30499_7_gram3_right : Option (Grid 12) := box30499_7_gram3_rightRows.map Grid.ofRows
private theorem box30499_7_gram3_right_eq : splitChild? row30499Orientation.signs box30499_7_gram3_run0 0 0 5 10 (66970400324620) true = box30499_7_gram3_right := by decide +kernel

private def box30499_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_7_gram3_left.bind (run row30499Orientation.signs 10 0x754171b954b7b49774a5b175b76591a465a2a152))).map Grid.toRows)
private def box30499_7_gram4_run0 : Option (Grid 12) := box30499_7_gram4_run0Rows.map Grid.ofRows
private theorem box30499_7_gram4_run0_eq : (box30499_7_gram3_left.bind (run row30499Orientation.signs 10 0x754171b954b7b49774a5b175b76591a465a2a152)) = box30499_7_gram4_run0 := by decide +kernel

private theorem box30499_7_gram4_run : box30499_7_gram3_left.bind (run row30499Orientation.signs 10 0x754171b954b7b49774a5b175b76591a465a2a152) = box30499_7_gram4_run0 :=
  box30499_7_gram4_run0_eq

def box30499_7_gram4 : Tree 12 := .close 10 0x754171b954b7b49774a5b175b76591a465a2a152
private theorem box30499_7_gram4_checked : box30499_7_gram4.checkToFrom row30499Orientation.signs (fun _ => false) box30499_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box30499_7_gram4_run (by decide +kernel)

private def box30499_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_7_gram3_right.bind (run row30499Orientation.signs 32 0x31b931a8b3a7a397a38797a581a5a195ba75a975b1759175a1b491a49574a954715487a2ba62b762756295715471b361ba41316071b995b754b7b49774a582a571a5ba75a975b475b175b765b26591a475a265a2a152615254717120))).map Grid.toRows)
private def box30499_7_gram5_run0 : Option (Grid 12) := box30499_7_gram5_run0Rows.map Grid.ofRows
private theorem box30499_7_gram5_run0_eq : (box30499_7_gram3_right.bind (run row30499Orientation.signs 32 0x31b931a8b3a7a397a38797a581a5a195ba75a975b1759175a1b491a49574a954715487a2ba62b762756295715471b361ba41316071b995b754b7b49774a582a571a5ba75a975b475b175b765b26591a475a265a2a152615254717120)) = box30499_7_gram5_run0 := by decide +kernel

private def box30499_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_7_gram5_run0.bind (run row30499Orientation.signs 14 0x31b931a8b3a7a397a38797a581a5a195ba75a975b1759175a1b491a4))).map Grid.toRows)
private def box30499_7_gram5_run32 : Option (Grid 12) := box30499_7_gram5_run32Rows.map Grid.ofRows
private theorem box30499_7_gram5_run32_eq : (box30499_7_gram5_run0.bind (run row30499Orientation.signs 14 0x31b931a8b3a7a397a38797a581a5a195ba75a975b1759175a1b491a4)) = box30499_7_gram5_run32 := by decide +kernel

private theorem box30499_7_gram5_run : box30499_7_gram3_right.bind (run row30499Orientation.signs 46 0x31b931a8b3a7a397a38797a581a5a195ba75a975b1759175a1b491a49574a954715487a2ba62b762756295715471b361ba41316071b995b754b7b49774a582a571a5ba75a975b475b175b765b26591a475a265a2a152615254717120) = box30499_7_gram5_run32 :=
  run_from_eq row30499Orientation.signs 32 14 0x31b931a8b3a7a397a38797a581a5a195ba75a975b1759175a1b491a49574a954715487a2ba62b762756295715471b361ba41316071b995b754b7b49774a582a571a5ba75a975b475b175b765b26591a475a265a2a152615254717120 box30499_7_gram5_run0_eq (box30499_7_gram5_run32_eq)

def box30499_7_gram5 : Tree 12 := .close 46 0x31b931a8b3a7a397a38797a581a5a195ba75a975b1759175a1b491a49574a954715487a2ba62b762756295715471b361ba41316071b995b754b7b49774a582a571a5ba75a975b475b175b765b26591a475a265a2a152615254717120
private theorem box30499_7_gram5_checked : box30499_7_gram5.checkToFrom row30499Orientation.signs (fun _ => false) box30499_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box30499_7_gram5_run (by decide +kernel)

def box30499_7_gram3 : Tree 12 := .split 19 0x549774a521a5a1945471549774a59175547171205497a97570a2a082756295b782a575a265a2 5 10 (66970400324620) box30499_7_gram4 box30499_7_gram5
private theorem box30499_7_gram3_checked : box30499_7_gram3.checkToFrom row30499Orientation.signs (fun _ => false) box30499_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box30499_7_gram3_run box30499_7_gram3_left_eq box30499_7_gram3_right_eq box30499_7_gram4_checked box30499_7_gram5_checked

def box30499_7_gram1 : Tree 12 := .split 5 0x215095b765a775a250a2 5 10 (53145590351446) box30499_7_gram2 box30499_7_gram3
private theorem box30499_7_gram1_checked : box30499_7_gram1.checkToFrom row30499Orientation.signs (fun _ => false) box30499_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box30499_7_gram1_run box30499_7_gram1_left_eq box30499_7_gram1_right_eq box30499_7_gram2_checked box30499_7_gram3_checked

private theorem box30499_7_gram6_run : box30499_7_gram0_right.bind (run row30499Orientation.signs 0 0x0) = box30499_7_gram0_right :=
  run_from_zero row30499Orientation.signs 0 box30499_7_gram0_right

private def box30499_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_7_gram0_right 0 0 5 10 (108444830244142) false).map Grid.toRows)
private def box30499_7_gram6_left : Option (Grid 12) := box30499_7_gram6_leftRows.map Grid.ofRows
private theorem box30499_7_gram6_left_eq : splitChild? row30499Orientation.signs box30499_7_gram0_right 0 0 5 10 (108444830244142) false = box30499_7_gram6_left := by decide +kernel

private def box30499_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_7_gram0_right 0 0 5 10 (108444830244142) true).map Grid.toRows)
private def box30499_7_gram6_right : Option (Grid 12) := box30499_7_gram6_rightRows.map Grid.ofRows
private theorem box30499_7_gram6_right_eq : splitChild? row30499Orientation.signs box30499_7_gram0_right 0 0 5 10 (108444830244142) true = box30499_7_gram6_right := by decide +kernel

private def box30499_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_7_gram6_left.bind (run row30499Orientation.signs 15 0x806363a7a38232607120a38787a286a270a2a082215095b782a575a250a2))).map Grid.toRows)
private def box30499_7_gram7_run0 : Option (Grid 12) := box30499_7_gram7_run0Rows.map Grid.ofRows
private theorem box30499_7_gram7_run0_eq : (box30499_7_gram6_left.bind (run row30499Orientation.signs 15 0x806363a7a38232607120a38787a286a270a2a082215095b782a575a250a2)) = box30499_7_gram7_run0 := by decide +kernel

private theorem box30499_7_gram7_run : box30499_7_gram6_left.bind (run row30499Orientation.signs 15 0x806363a7a38232607120a38787a286a270a2a082215095b782a575a250a2) = box30499_7_gram7_run0 :=
  box30499_7_gram7_run0_eq

private def box30499_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_7_gram7_run0 0 0 5 10 (94620020270968) false).map Grid.toRows)
private def box30499_7_gram7_left : Option (Grid 12) := box30499_7_gram7_leftRows.map Grid.ofRows
private theorem box30499_7_gram7_left_eq : splitChild? row30499Orientation.signs box30499_7_gram7_run0 0 0 5 10 (94620020270968) false = box30499_7_gram7_left := by decide +kernel

private def box30499_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_7_gram7_run0 0 0 5 10 (94620020270968) true).map Grid.toRows)
private def box30499_7_gram7_right : Option (Grid 12) := box30499_7_gram7_rightRows.map Grid.ofRows
private theorem box30499_7_gram7_right_eq : splitChild? row30499Orientation.signs box30499_7_gram7_run0 0 0 5 10 (94620020270968) true = box30499_7_gram7_right := by decide +kernel

private def box30499_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_7_gram7_left.bind (run row30499Orientation.signs 32 0x41a0a14040a5a194a054a08240515041549782b574a540a5a975a1759175b8657194806386a250a2a08260725471712095b763a75497a387a38682b59175b86571948063b8a287a286a270a2a082ba62b7627562215095b763a7a38787a582a59175b765b26575a265a250a2))).map Grid.toRows)
private def box30499_7_gram8_run0 : Option (Grid 12) := box30499_7_gram8_run0Rows.map Grid.ofRows
private theorem box30499_7_gram8_run0_eq : (box30499_7_gram7_left.bind (run row30499Orientation.signs 32 0x41a0a14040a5a194a054a08240515041549782b574a540a5a975a1759175b8657194806386a250a2a08260725471712095b763a75497a387a38682b59175b86571948063b8a287a286a270a2a082ba62b7627562215095b763a7a38787a582a59175b765b26575a265a250a2)) = box30499_7_gram8_run0 := by decide +kernel

private def box30499_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_7_gram8_run0.bind (run row30499Orientation.signs 22 0x41a0a14040a5a194a054a08240515041549782b574a540a5a975a1759175b8657194806386a250a2a0826072))).map Grid.toRows)
private def box30499_7_gram8_run32 : Option (Grid 12) := box30499_7_gram8_run32Rows.map Grid.ofRows
private theorem box30499_7_gram8_run32_eq : (box30499_7_gram8_run0.bind (run row30499Orientation.signs 22 0x41a0a14040a5a194a054a08240515041549782b574a540a5a975a1759175b8657194806386a250a2a0826072)) = box30499_7_gram8_run32 := by decide +kernel

private theorem box30499_7_gram8_run : box30499_7_gram7_left.bind (run row30499Orientation.signs 54 0x41a0a14040a5a194a054a08240515041549782b574a540a5a975a1759175b8657194806386a250a2a08260725471712095b763a75497a387a38682b59175b86571948063b8a287a286a270a2a082ba62b7627562215095b763a7a38787a582a59175b765b26575a265a250a2) = box30499_7_gram8_run32 :=
  run_from_eq row30499Orientation.signs 32 22 0x41a0a14040a5a194a054a08240515041549782b574a540a5a975a1759175b8657194806386a250a2a08260725471712095b763a75497a387a38682b59175b86571948063b8a287a286a270a2a082ba62b7627562215095b763a7a38787a582a59175b765b26575a265a250a2 box30499_7_gram8_run0_eq (box30499_7_gram8_run32_eq)

def box30499_7_gram8 : Tree 12 := .close 54 0x41a0a14040a5a194a054a08240515041549782b574a540a5a975a1759175b8657194806386a250a2a08260725471712095b763a75497a387a38682b59175b86571948063b8a287a286a270a2a082ba62b7627562215095b763a7a38787a582a59175b765b26575a265a250a2
private theorem box30499_7_gram8_checked : box30499_7_gram8.checkToFrom row30499Orientation.signs (fun _ => false) box30499_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box30499_7_gram8_run (by decide +kernel)

private def box30499_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_7_gram7_right.bind (run row30499Orientation.signs 32 0x719470a2a082215050a891757194806360729175719470a2a08271209175719491757194806370a2a08260722150712050a89175806370a2a08271b02150712050a863a75497a387a386806387a286a2b0a270a250a2a082215050a895b763a7a38787a582a5ba75a975b765b26575a265a2))).map Grid.toRows)
private def box30499_7_gram9_run0 : Option (Grid 12) := box30499_7_gram9_run0Rows.map Grid.ofRows
private theorem box30499_7_gram9_run0_eq : (box30499_7_gram7_right.bind (run row30499Orientation.signs 32 0x719470a2a082215050a891757194806360729175719470a2a08271209175719491757194806370a2a08260722150712050a89175806370a2a08271b02150712050a863a75497a387a386806387a286a2b0a270a250a2a082215050a895b763a7a38787a582a5ba75a975b765b26575a265a2)) = box30499_7_gram9_run0 := by decide +kernel

private def box30499_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_7_gram9_run0.bind (run row30499Orientation.signs 25 0x719470a2a082215050a891757194806360729175719470a2a08271209175719491757194806370a2a08260722150712050a8))).map Grid.toRows)
private def box30499_7_gram9_run32 : Option (Grid 12) := box30499_7_gram9_run32Rows.map Grid.ofRows
private theorem box30499_7_gram9_run32_eq : (box30499_7_gram9_run0.bind (run row30499Orientation.signs 25 0x719470a2a082215050a891757194806360729175719470a2a08271209175719491757194806370a2a08260722150712050a8)) = box30499_7_gram9_run32 := by decide +kernel

private theorem box30499_7_gram9_run : box30499_7_gram7_right.bind (run row30499Orientation.signs 57 0x719470a2a082215050a891757194806360729175719470a2a08271209175719491757194806370a2a08260722150712050a89175806370a2a08271b02150712050a863a75497a387a386806387a286a2b0a270a250a2a082215050a895b763a7a38787a582a5ba75a975b765b26575a265a2) = box30499_7_gram9_run32 :=
  run_from_eq row30499Orientation.signs 32 25 0x719470a2a082215050a891757194806360729175719470a2a08271209175719491757194806370a2a08260722150712050a89175806370a2a08271b02150712050a863a75497a387a386806387a286a2b0a270a250a2a082215050a895b763a7a38787a582a5ba75a975b765b26575a265a2 box30499_7_gram9_run0_eq (box30499_7_gram9_run32_eq)

private def box30499_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_7_gram9_run32 0 0 5 10 (101532425257555) false).map Grid.toRows)
private def box30499_7_gram9_left : Option (Grid 12) := box30499_7_gram9_leftRows.map Grid.ofRows
private theorem box30499_7_gram9_left_eq : splitChild? row30499Orientation.signs box30499_7_gram9_run32 0 0 5 10 (101532425257555) false = box30499_7_gram9_left := by decide +kernel

private def box30499_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_7_gram9_run32 0 0 5 10 (101532425257555) true).map Grid.toRows)
private def box30499_7_gram9_right : Option (Grid 12) := box30499_7_gram9_rightRows.map Grid.ofRows
private theorem box30499_7_gram9_right_eq : splitChild? row30499Orientation.signs box30499_7_gram9_run32 0 0 5 10 (101532425257555) true = box30499_7_gram9_right := by decide +kernel

private def box30499_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_7_gram9_left.bind (run row30499Orientation.signs 16 0x821081a521a5a1b4a15454b7b49774a582a5b475b175a175b76575a265a25471))).map Grid.toRows)
private def box30499_7_gram10_run0 : Option (Grid 12) := box30499_7_gram10_run0Rows.map Grid.ofRows
private theorem box30499_7_gram10_run0_eq : (box30499_7_gram9_left.bind (run row30499Orientation.signs 16 0x821081a521a5a1b4a15454b7b49774a582a5b475b175a175b76575a265a25471)) = box30499_7_gram10_run0 := by decide +kernel

private theorem box30499_7_gram10_run : box30499_7_gram9_left.bind (run row30499Orientation.signs 16 0x821081a521a5a1b4a15454b7b49774a582a5b475b175a175b76575a265a25471) = box30499_7_gram10_run0 :=
  box30499_7_gram10_run0_eq

def box30499_7_gram10 : Tree 12 := .close 16 0x821081a521a5a1b4a15454b7b49774a582a5b475b175a175b76575a265a25471
private theorem box30499_7_gram10_checked : box30499_7_gram10.checkToFrom row30499Orientation.signs (fun _ => false) box30499_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box30499_7_gram10_run (by decide +kernel)

private def box30499_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_7_gram9_right.bind (run row30499Orientation.signs 32 0xa042405142a042ba40bab4975497978398a287a250a2a082ba629842405192ba50a895b754b7b49792b684a574a582a542a5ba759675b475b765b265a954806375a265a2607254717120))).map Grid.toRows)
private def box30499_7_gram11_run0 : Option (Grid 12) := box30499_7_gram11_run0Rows.map Grid.ofRows
private theorem box30499_7_gram11_run0_eq : (box30499_7_gram9_right.bind (run row30499Orientation.signs 32 0xa042405142a042ba40bab4975497978398a287a250a2a082ba629842405192ba50a895b754b7b49792b684a574a582a542a5ba759675b475b765b265a954806375a265a2607254717120)) = box30499_7_gram11_run0 := by decide +kernel

private def box30499_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_7_gram11_run0.bind (run row30499Orientation.signs 5 0xa042405142a042ba40ba))).map Grid.toRows)
private def box30499_7_gram11_run32 : Option (Grid 12) := box30499_7_gram11_run32Rows.map Grid.ofRows
private theorem box30499_7_gram11_run32_eq : (box30499_7_gram11_run0.bind (run row30499Orientation.signs 5 0xa042405142a042ba40ba)) = box30499_7_gram11_run32 := by decide +kernel

private theorem box30499_7_gram11_run : box30499_7_gram9_right.bind (run row30499Orientation.signs 37 0xa042405142a042ba40bab4975497978398a287a250a2a082ba629842405192ba50a895b754b7b49792b684a574a582a542a5ba759675b475b765b265a954806375a265a2607254717120) = box30499_7_gram11_run32 :=
  run_from_eq row30499Orientation.signs 32 5 0xa042405142a042ba40bab4975497978398a287a250a2a082ba629842405192ba50a895b754b7b49792b684a574a582a542a5ba759675b475b765b265a954806375a265a2607254717120 box30499_7_gram11_run0_eq (box30499_7_gram11_run32_eq)

def box30499_7_gram11 : Tree 12 := .close 37 0xa042405142a042ba40bab4975497978398a287a250a2a082ba629842405192ba50a895b754b7b49792b684a574a582a542a5ba759675b475b765b265a954806375a265a2607254717120
private theorem box30499_7_gram11_checked : box30499_7_gram11.checkToFrom row30499Orientation.signs (fun _ => false) box30499_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box30499_7_gram11_run (by decide +kernel)

def box30499_7_gram9 : Tree 12 := .split 57 0x719470a2a082215050a891757194806360729175719470a2a08271209175719491757194806370a2a08260722150712050a89175806370a2a08271b02150712050a863a75497a387a386806387a286a2b0a270a250a2a082215050a895b763a7a38787a582a5ba75a975b765b26575a265a2 5 10 (101532425257555) box30499_7_gram10 box30499_7_gram11
private theorem box30499_7_gram9_checked : box30499_7_gram9.checkToFrom row30499Orientation.signs (fun _ => false) box30499_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box30499_7_gram9_run box30499_7_gram9_left_eq box30499_7_gram9_right_eq box30499_7_gram10_checked box30499_7_gram11_checked

def box30499_7_gram7 : Tree 12 := .split 15 0x806363a7a38232607120a38787a286a270a2a082215095b782a575a250a2 5 10 (94620020270968) box30499_7_gram8 box30499_7_gram9
private theorem box30499_7_gram7_checked : box30499_7_gram7.checkToFrom row30499Orientation.signs (fun _ => false) box30499_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box30499_7_gram7_run box30499_7_gram7_left_eq box30499_7_gram7_right_eq box30499_7_gram8_checked box30499_7_gram9_checked

private def box30499_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_7_gram6_right.bind (run row30499Orientation.signs 32 0x92ba82b542a5b17570a2a082a942547171b0b8a092ba82b542a5b1758063b0a270a2a082a942547171b0b8a092ba63a7a38782b542a5b175806387a286a2b0a270a2a0827562a942547171b0b8a095b765b782b542a5b17580637562547171b0b8a092ba65b763a7a387806387a286a2b0a270a2a082756265b742a682b5a9756475b1757562547171b0b8a0541040ba8063b0a2ba62405150a8a5b765b7b49775b6b7a5b2a5a37565a254a250a2ba52))).map Grid.toRows)
private def box30499_7_gram12_run0 : Option (Grid 12) := box30499_7_gram12_run0Rows.map Grid.ofRows
private theorem box30499_7_gram12_run0_eq : (box30499_7_gram6_right.bind (run row30499Orientation.signs 32 0x92ba82b542a5b17570a2a082a942547171b0b8a092ba82b542a5b1758063b0a270a2a082a942547171b0b8a092ba63a7a38782b542a5b175806387a286a2b0a270a2a0827562a942547171b0b8a095b765b782b542a5b17580637562547171b0b8a092ba65b763a7a387806387a286a2b0a270a2a082756265b742a682b5a9756475b1757562547171b0b8a0541040ba8063b0a2ba62405150a8a5b765b7b49775b6b7a5b2a5a37565a254a250a2ba52)) = box30499_7_gram12_run0 := by decide +kernel

private def box30499_7_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_7_gram12_run0.bind (run row30499Orientation.signs 32 0x92ba82b542a5b17570a2a082a942547171b0b8a092ba82b542a5b1758063b0a270a2a082a942547171b0b8a092ba63a7a38782b542a5b175806387a286a2b0a270a2a0827562a942547171b0b8a095b765b782b542a5b17580637562547171b0b8a092ba65b763a7a387806387a286a2))).map Grid.toRows)
private def box30499_7_gram12_run32 : Option (Grid 12) := box30499_7_gram12_run32Rows.map Grid.ofRows
private theorem box30499_7_gram12_run32_eq : (box30499_7_gram12_run0.bind (run row30499Orientation.signs 32 0x92ba82b542a5b17570a2a082a942547171b0b8a092ba82b542a5b1758063b0a270a2a082a942547171b0b8a092ba63a7a38782b542a5b175806387a286a2b0a270a2a0827562a942547171b0b8a095b765b782b542a5b17580637562547171b0b8a092ba65b763a7a387806387a286a2)) = box30499_7_gram12_run32 := by decide +kernel

private def box30499_7_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_7_gram12_run32.bind (run row30499Orientation.signs 24 0x92ba82b542a5b17570a2a082a942547171b0b8a092ba82b542a5b1758063b0a270a2a082a942547171b0b8a092ba63a7))).map Grid.toRows)
private def box30499_7_gram12_run64 : Option (Grid 12) := box30499_7_gram12_run64Rows.map Grid.ofRows
private theorem box30499_7_gram12_run64_eq : (box30499_7_gram12_run32.bind (run row30499Orientation.signs 24 0x92ba82b542a5b17570a2a082a942547171b0b8a092ba82b542a5b1758063b0a270a2a082a942547171b0b8a092ba63a7)) = box30499_7_gram12_run64 := by decide +kernel

private theorem box30499_7_gram12_run : box30499_7_gram6_right.bind (run row30499Orientation.signs 88 0x92ba82b542a5b17570a2a082a942547171b0b8a092ba82b542a5b1758063b0a270a2a082a942547171b0b8a092ba63a7a38782b542a5b175806387a286a2b0a270a2a0827562a942547171b0b8a095b765b782b542a5b17580637562547171b0b8a092ba65b763a7a387806387a286a2b0a270a2a082756265b742a682b5a9756475b1757562547171b0b8a0541040ba8063b0a2ba62405150a8a5b765b7b49775b6b7a5b2a5a37565a254a250a2ba52) = box30499_7_gram12_run64 :=
  run_from_eq row30499Orientation.signs 32 56 0x92ba82b542a5b17570a2a082a942547171b0b8a092ba82b542a5b1758063b0a270a2a082a942547171b0b8a092ba63a7a38782b542a5b175806387a286a2b0a270a2a0827562a942547171b0b8a095b765b782b542a5b17580637562547171b0b8a092ba65b763a7a387806387a286a2b0a270a2a082756265b742a682b5a9756475b1757562547171b0b8a0541040ba8063b0a2ba62405150a8a5b765b7b49775b6b7a5b2a5a37565a254a250a2ba52 box30499_7_gram12_run0_eq (run_from_eq row30499Orientation.signs 32 24 0x92ba82b542a5b17570a2a082a942547171b0b8a092ba82b542a5b1758063b0a270a2a082a942547171b0b8a092ba63a7a38782b542a5b175806387a286a2b0a270a2a0827562a942547171b0b8a095b765b782b542a5b17580637562547171b0b8a092ba65b763a7a387806387a286a2 box30499_7_gram12_run32_eq (box30499_7_gram12_run64_eq))

private def box30499_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_7_gram12_run64 0 0 5 10 (121471100200313) false).map Grid.toRows)
private def box30499_7_gram12_left : Option (Grid 12) := box30499_7_gram12_leftRows.map Grid.ofRows
private theorem box30499_7_gram12_left_eq : splitChild? row30499Orientation.signs box30499_7_gram12_run64 0 0 5 10 (121471100200313) false = box30499_7_gram12_left := by decide +kernel

private def box30499_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_7_gram12_run64 0 0 5 10 (121471100200313) true).map Grid.toRows)
private def box30499_7_gram12_right : Option (Grid 12) := box30499_7_gram12_rightRows.map Grid.ofRows
private theorem box30499_7_gram12_right_eq : splitChild? row30499Orientation.signs box30499_7_gram12_run64 0 0 5 10 (121471100200313) true = box30499_7_gram12_right := by decide +kernel

private def box30499_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_7_gram12_left.bind (run row30499Orientation.signs 32 0x10a881a5a085a1b48173806380a2a04240515041a1b042803160712040ba50a8a1b763a7b4975497a38721a5b475b17561a47194219492749783806387a286a284a264a2b0a270a29842a04254714051a1b071b092ba50a895b754b7a1b763a7b497a38782b574a542a5b475a375b1759175b865719492749783806387a286a284a26072a9429842547171b092ba53a863a7a38782b574a542a5a375b1759175b865719487a286a284a2b0a270a2a082a942547171b092ba53a8a38782b542a5b1759175b865719487a286a2b0a2a082a942547171b092ba95b782b5b8a542a5ba75b1759175b86586a275a265a2b0a270a2a082a942547171b0))).map Grid.toRows)
private def box30499_7_gram13_run0 : Option (Grid 12) := box30499_7_gram13_run0Rows.map Grid.ofRows
private theorem box30499_7_gram13_run0_eq : (box30499_7_gram12_left.bind (run row30499Orientation.signs 32 0x10a881a5a085a1b48173806380a2a04240515041a1b042803160712040ba50a8a1b763a7b4975497a38721a5b475b17561a47194219492749783806387a286a284a264a2b0a270a29842a04254714051a1b071b092ba50a895b754b7a1b763a7b497a38782b574a542a5b475a375b1759175b865719492749783806387a286a284a26072a9429842547171b092ba53a863a7a38782b574a542a5a375b1759175b865719487a286a284a2b0a270a2a082a942547171b092ba53a8a38782b542a5b1759175b865719487a286a2b0a2a082a942547171b092ba95b782b5b8a542a5ba75b1759175b86586a275a265a2b0a270a2a082a942547171b0)) = box30499_7_gram13_run0 := by decide +kernel

private def box30499_7_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_7_gram13_run0.bind (run row30499Orientation.signs 32 0x10a881a5a085a1b48173806380a2a04240515041a1b042803160712040ba50a8a1b763a7b4975497a38721a5b475b17561a47194219492749783806387a286a284a264a2b0a270a29842a04254714051a1b071b092ba50a895b754b7a1b763a7b497a38782b574a542a5b475a375b1759175b865719492749783806387a286a284a26072a9429842547171b092ba53a863a7a38782b574a542a5a375b1759175b865719487a286a284a2b0a270a2a082a942547171b092ba53a8))).map Grid.toRows)
private def box30499_7_gram13_run32 : Option (Grid 12) := box30499_7_gram13_run32Rows.map Grid.ofRows
private theorem box30499_7_gram13_run32_eq : (box30499_7_gram13_run0.bind (run row30499Orientation.signs 32 0x10a881a5a085a1b48173806380a2a04240515041a1b042803160712040ba50a8a1b763a7b4975497a38721a5b475b17561a47194219492749783806387a286a284a264a2b0a270a29842a04254714051a1b071b092ba50a895b754b7a1b763a7b497a38782b574a542a5b475a375b1759175b865719492749783806387a286a284a26072a9429842547171b092ba53a863a7a38782b574a542a5a375b1759175b865719487a286a284a2b0a270a2a082a942547171b092ba53a8)) = box30499_7_gram13_run32 := by decide +kernel

private def box30499_7_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_7_gram13_run32.bind (run row30499Orientation.signs 32 0x10a881a5a085a1b48173806380a2a04240515041a1b042803160712040ba50a8a1b763a7b4975497a38721a5b475b17561a47194219492749783806387a286a284a264a2b0a270a29842a04254714051a1b071b092ba50a895b754b7a1b763a7b497a38782b574a542a5b475a375b1759175b865719492749783))).map Grid.toRows)
private def box30499_7_gram13_run64 : Option (Grid 12) := box30499_7_gram13_run64Rows.map Grid.ofRows
private theorem box30499_7_gram13_run64_eq : (box30499_7_gram13_run32.bind (run row30499Orientation.signs 32 0x10a881a5a085a1b48173806380a2a04240515041a1b042803160712040ba50a8a1b763a7b4975497a38721a5b475b17561a47194219492749783806387a286a284a264a2b0a270a29842a04254714051a1b071b092ba50a895b754b7a1b763a7b497a38782b574a542a5b475a375b1759175b865719492749783)) = box30499_7_gram13_run64 := by decide +kernel

private def box30499_7_gram13_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_7_gram13_run64.bind (run row30499Orientation.signs 29 0x10a881a5a085a1b48173806380a2a04240515041a1b042803160712040ba50a8a1b763a7b4975497a38721a5b475b17561a47194219492749783))).map Grid.toRows)
private def box30499_7_gram13_run96 : Option (Grid 12) := box30499_7_gram13_run96Rows.map Grid.ofRows
private theorem box30499_7_gram13_run96_eq : (box30499_7_gram13_run64.bind (run row30499Orientation.signs 29 0x10a881a5a085a1b48173806380a2a04240515041a1b042803160712040ba50a8a1b763a7b4975497a38721a5b475b17561a47194219492749783)) = box30499_7_gram13_run96 := by decide +kernel

private theorem box30499_7_gram13_run : box30499_7_gram12_left.bind (run row30499Orientation.signs 125 0x10a881a5a085a1b48173806380a2a04240515041a1b042803160712040ba50a8a1b763a7b4975497a38721a5b475b17561a47194219492749783806387a286a284a264a2b0a270a29842a04254714051a1b071b092ba50a895b754b7a1b763a7b497a38782b574a542a5b475a375b1759175b865719492749783806387a286a284a26072a9429842547171b092ba53a863a7a38782b574a542a5a375b1759175b865719487a286a284a2b0a270a2a082a942547171b092ba53a8a38782b542a5b1759175b865719487a286a2b0a2a082a942547171b092ba95b782b5b8a542a5ba75b1759175b86586a275a265a2b0a270a2a082a942547171b0) = box30499_7_gram13_run96 :=
  run_from_eq row30499Orientation.signs 32 93 0x10a881a5a085a1b48173806380a2a04240515041a1b042803160712040ba50a8a1b763a7b4975497a38721a5b475b17561a47194219492749783806387a286a284a264a2b0a270a29842a04254714051a1b071b092ba50a895b754b7a1b763a7b497a38782b574a542a5b475a375b1759175b865719492749783806387a286a284a26072a9429842547171b092ba53a863a7a38782b574a542a5a375b1759175b865719487a286a284a2b0a270a2a082a942547171b092ba53a8a38782b542a5b1759175b865719487a286a2b0a2a082a942547171b092ba95b782b5b8a542a5ba75b1759175b86586a275a265a2b0a270a2a082a942547171b0 box30499_7_gram13_run0_eq (run_from_eq row30499Orientation.signs 32 61 0x10a881a5a085a1b48173806380a2a04240515041a1b042803160712040ba50a8a1b763a7b4975497a38721a5b475b17561a47194219492749783806387a286a284a264a2b0a270a29842a04254714051a1b071b092ba50a895b754b7a1b763a7b497a38782b574a542a5b475a375b1759175b865719492749783806387a286a284a26072a9429842547171b092ba53a863a7a38782b574a542a5a375b1759175b865719487a286a284a2b0a270a2a082a942547171b092ba53a8 box30499_7_gram13_run32_eq (run_from_eq row30499Orientation.signs 32 29 0x10a881a5a085a1b48173806380a2a04240515041a1b042803160712040ba50a8a1b763a7b4975497a38721a5b475b17561a47194219492749783806387a286a284a264a2b0a270a29842a04254714051a1b071b092ba50a895b754b7a1b763a7b497a38782b574a542a5b475a375b1759175b865719492749783 box30499_7_gram13_run64_eq (box30499_7_gram13_run96_eq)))

def box30499_7_gram13 : Tree 12 := .close 125 0x10a881a5a085a1b48173806380a2a04240515041a1b042803160712040ba50a8a1b763a7b4975497a38721a5b475b17561a47194219492749783806387a286a284a264a2b0a270a29842a04254714051a1b071b092ba50a895b754b7a1b763a7b497a38782b574a542a5b475a375b1759175b865719492749783806387a286a284a26072a9429842547171b092ba53a863a7a38782b574a542a5a375b1759175b865719487a286a284a2b0a270a2a082a942547171b092ba53a8a38782b542a5b1759175b865719487a286a2b0a2a082a942547171b092ba95b782b5b8a542a5ba75b1759175b86586a275a265a2b0a270a2a082a942547171b0
private theorem box30499_7_gram13_checked : box30499_7_gram13.checkToFrom row30499Orientation.signs (fun _ => false) box30499_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box30499_7_gram13_run (by decide +kernel)

private def box30499_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_7_gram12_right.bind (run row30499Orientation.signs 8 0x6310318681a5617561a4a15454a2a1b0))).map Grid.toRows)
private def box30499_7_gram14_run0 : Option (Grid 12) := box30499_7_gram14_run0Rows.map Grid.ofRows
private theorem box30499_7_gram14_run0_eq : (box30499_7_gram12_right.bind (run row30499Orientation.signs 8 0x6310318681a5617561a4a15454a2a1b0)) = box30499_7_gram14_run0 := by decide +kernel

private theorem box30499_7_gram14_run : box30499_7_gram12_right.bind (run row30499Orientation.signs 8 0x6310318681a5617561a4a15454a2a1b0) = box30499_7_gram14_run0 :=
  box30499_7_gram14_run0_eq

def box30499_7_gram14 : Tree 12 := .close 8 0x6310318681a5617561a4a15454a2a1b0
private theorem box30499_7_gram14_checked : box30499_7_gram14.checkToFrom row30499Orientation.signs (fun _ => false) box30499_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box30499_7_gram14_run (by decide +kernel)

def box30499_7_gram12 : Tree 12 := .split 88 0x92ba82b542a5b17570a2a082a942547171b0b8a092ba82b542a5b1758063b0a270a2a082a942547171b0b8a092ba63a7a38782b542a5b175806387a286a2b0a270a2a0827562a942547171b0b8a095b765b782b542a5b17580637562547171b0b8a092ba65b763a7a387806387a286a2b0a270a2a082756265b742a682b5a9756475b1757562547171b0b8a0541040ba8063b0a2ba62405150a8a5b765b7b49775b6b7a5b2a5a37565a254a250a2ba52 5 10 (121471100200313) box30499_7_gram13 box30499_7_gram14
private theorem box30499_7_gram12_checked : box30499_7_gram12.checkToFrom row30499Orientation.signs (fun _ => false) box30499_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box30499_7_gram12_run box30499_7_gram12_left_eq box30499_7_gram12_right_eq box30499_7_gram13_checked box30499_7_gram14_checked

def box30499_7_gram6 : Tree 12 := .split 0 0x0 5 10 (108444830244142) box30499_7_gram7 box30499_7_gram12
private theorem box30499_7_gram6_checked : box30499_7_gram6.checkToFrom row30499Orientation.signs (fun _ => false) box30499_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box30499_7_gram6_run box30499_7_gram6_left_eq box30499_7_gram6_right_eq box30499_7_gram7_checked box30499_7_gram12_checked

def box30499_7_gram0 : Tree 12 := .split 8 0x70a2a07265b742a770a6a0828762a062 5 10 (80795210297794) box30499_7_gram1 box30499_7_gram6
private theorem box30499_7_gram0_checked : box30499_7_gram0.checkToFrom row30499Orientation.signs (fun _ => false) box30499_7_start = true :=
  Tree.checkToFrom_split_eq box30499_7_gram0_run box30499_7_gram0_left_eq box30499_7_gram0_right_eq box30499_7_gram1_checked box30499_7_gram6_checked

def box30499_7 : CoherenceTree 12 := .box box30499_7_gram0

theorem box30499_7_checked : box30499_7.withAngles row30499Pattern row30499Orientation.signs row30499Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30499Pattern) (s := row30499Orientation.signs) (cuts := row30499Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box30499_7_gram0)
    box30499_7_start_eq box30499_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
