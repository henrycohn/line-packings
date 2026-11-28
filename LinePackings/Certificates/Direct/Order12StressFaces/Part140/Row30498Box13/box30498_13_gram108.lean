module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box13.Bounds

/-! # Gram checks for row 30498 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30498_13_gram108_run : box30498_13_gram96_right.bind (run row30498Orientation.signs 0 0x0) = box30498_13_gram96_right :=
  run_from_zero row30498Orientation.signs 0 box30498_13_gram96_right

private def box30498_13_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram96_right 0 0 2 10 (-76916731102028) false).map Grid.toRows)
private def box30498_13_gram108_left : Option (Grid 12) := box30498_13_gram108_leftRows.map Grid.ofRows
private theorem box30498_13_gram108_left_eq : splitChild? row30498Orientation.signs box30498_13_gram96_right 0 0 2 10 (-76916731102028) false = box30498_13_gram108_left := by decide +kernel

private def box30498_13_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram96_right 0 0 2 10 (-76916731102028) true).map Grid.toRows)
private def box30498_13_gram108_right : Option (Grid 12) := box30498_13_gram108_rightRows.map Grid.ofRows
private theorem box30498_13_gram108_right_eq : splitChild? row30498Orientation.signs box30498_13_gram96_right 0 0 2 10 (-76916731102028) true = box30498_13_gram108_right := by decide +kernel

private def box30498_13_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram108_left.bind (run row30498Orientation.signs 8 0x5471712070a2a082215082a550a2a072))).map Grid.toRows)
private def box30498_13_gram109_run0 : Option (Grid 12) := box30498_13_gram109_run0Rows.map Grid.ofRows
private theorem box30498_13_gram109_run0_eq : (box30498_13_gram108_left.bind (run row30498Orientation.signs 8 0x5471712070a2a082215082a550a2a072)) = box30498_13_gram109_run0 := by decide +kernel

private theorem box30498_13_gram109_run : box30498_13_gram108_left.bind (run row30498Orientation.signs 8 0x5471712070a2a082215082a550a2a072) = box30498_13_gram109_run0 :=
  box30498_13_gram109_run0_eq

private def box30498_13_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram109_run0 0 0 5 10 (92701416447981) false).map Grid.toRows)
private def box30498_13_gram109_left : Option (Grid 12) := box30498_13_gram109_leftRows.map Grid.ofRows
private theorem box30498_13_gram109_left_eq : splitChild? row30498Orientation.signs box30498_13_gram109_run0 0 0 5 10 (92701416447981) false = box30498_13_gram109_left := by decide +kernel

private def box30498_13_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram109_run0 0 0 5 10 (92701416447981) true).map Grid.toRows)
private def box30498_13_gram109_right : Option (Grid 12) := box30498_13_gram109_rightRows.map Grid.ofRows
private theorem box30498_13_gram109_right_eq : splitChild? row30498Orientation.signs box30498_13_gram109_run0 0 0 5 10 (92701416447981) true = box30498_13_gram109_right := by decide +kernel

private def box30498_13_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram109_left.bind (run row30498Orientation.signs 7 0x547171208073215087a582a550a2))).map Grid.toRows)
private def box30498_13_gram110_run0 : Option (Grid 12) := box30498_13_gram110_run0Rows.map Grid.ofRows
private theorem box30498_13_gram110_run0_eq : (box30498_13_gram109_left.bind (run row30498Orientation.signs 7 0x547171208073215087a582a550a2)) = box30498_13_gram110_run0 := by decide +kernel

private theorem box30498_13_gram110_run : box30498_13_gram109_left.bind (run row30498Orientation.signs 7 0x547171208073215087a582a550a2) = box30498_13_gram110_run0 :=
  box30498_13_gram110_run0_eq

private def box30498_13_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram110_run0 0 0 2 10 (-79651977713123) false).map Grid.toRows)
private def box30498_13_gram110_left : Option (Grid 12) := box30498_13_gram110_leftRows.map Grid.ofRows
private theorem box30498_13_gram110_left_eq : splitChild? row30498Orientation.signs box30498_13_gram110_run0 0 0 2 10 (-79651977713123) false = box30498_13_gram110_left := by decide +kernel

private def box30498_13_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram110_run0 0 0 2 10 (-79651977713123) true).map Grid.toRows)
private def box30498_13_gram110_right : Option (Grid 12) := box30498_13_gram110_rightRows.map Grid.ofRows
private theorem box30498_13_gram110_right_eq : splitChild? row30498Orientation.signs box30498_13_gram110_run0 0 0 2 10 (-79651977713123) true = box30498_13_gram110_right := by decide +kernel

private def box30498_13_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram110_left.bind (run row30498Orientation.signs 32 0xb97595749783748384a29842547184a042a0712043b992a774a592a542a571a540a5b475b375a194a95470a250a2a082547140512150712053a85497a38792b698a584a574a5a97596759175807387a270a250a2a382a08254712150712095b754b732a7b497a38774a582a5b765807387a276a275a265a270a250a2a082))).map Grid.toRows)
private def box30498_13_gram111_run0 : Option (Grid 12) := box30498_13_gram111_run0Rows.map Grid.ofRows
private theorem box30498_13_gram111_run0_eq : (box30498_13_gram110_left.bind (run row30498Orientation.signs 32 0xb97595749783748384a29842547184a042a0712043b992a774a592a542a571a540a5b475b375a194a95470a250a2a082547140512150712053a85497a38792b698a584a574a5a97596759175807387a270a250a2a382a08254712150712095b754b732a7b497a38774a582a5b765807387a276a275a265a270a250a2a082)) = box30498_13_gram111_run0 := by decide +kernel

private def box30498_13_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram111_run0.bind (run row30498Orientation.signs 31 0xb97595749783748384a29842547184a042a0712043b992a774a592a542a571a540a5b475b375a194a95470a250a2a082547140512150712053a85497a387))).map Grid.toRows)
private def box30498_13_gram111_run32 : Option (Grid 12) := box30498_13_gram111_run32Rows.map Grid.ofRows
private theorem box30498_13_gram111_run32_eq : (box30498_13_gram111_run0.bind (run row30498Orientation.signs 31 0xb97595749783748384a29842547184a042a0712043b992a774a592a542a571a540a5b475b375a194a95470a250a2a082547140512150712053a85497a387)) = box30498_13_gram111_run32 := by decide +kernel

private theorem box30498_13_gram111_run : box30498_13_gram110_left.bind (run row30498Orientation.signs 63 0xb97595749783748384a29842547184a042a0712043b992a774a592a542a571a540a5b475b375a194a95470a250a2a082547140512150712053a85497a38792b698a584a574a5a97596759175807387a270a250a2a382a08254712150712095b754b732a7b497a38774a582a5b765807387a276a275a265a270a250a2a082) = box30498_13_gram111_run32 :=
  run_from_eq row30498Orientation.signs 32 31 0xb97595749783748384a29842547184a042a0712043b992a774a592a542a571a540a5b475b375a194a95470a250a2a082547140512150712053a85497a38792b698a584a574a5a97596759175807387a270a250a2a382a08254712150712095b754b732a7b497a38774a582a5b765807387a276a275a265a270a250a2a082 box30498_13_gram111_run0_eq (box30498_13_gram111_run32_eq)

def box30498_13_gram111 : Tree 12 := .close 63 0xb97595749783748384a29842547184a042a0712043b992a774a592a542a571a540a5b475b375a194a95470a250a2a082547140512150712053a85497a38792b698a584a574a5a97596759175807387a270a250a2a382a08254712150712095b754b732a7b497a38774a582a5b765807387a276a275a265a270a250a2a082
private theorem box30498_13_gram111_checked : box30498_13_gram111.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram110_left = true :=
  Tree.checkToFrom_close_eq box30498_13_gram111_run (by decide +kernel)

private def box30498_13_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram110_right.bind (run row30498Orientation.signs 32 0x504154b7b49774a540a5b475978398425471504142a09230712092ba90ba32a7549798a584a574a542a540a5a375a954547140512150712053a85497a38774a5a97587a270a250a2a082ba62b0525471215095b754b7b49774a582a5b765b265807387a276a275a265a270a250a2a082))).map Grid.toRows)
private def box30498_13_gram112_run0 : Option (Grid 12) := box30498_13_gram112_run0Rows.map Grid.ofRows
private theorem box30498_13_gram112_run0_eq : (box30498_13_gram110_right.bind (run row30498Orientation.signs 32 0x504154b7b49774a540a5b475978398425471504142a09230712092ba90ba32a7549798a584a574a542a540a5a375a954547140512150712053a85497a38774a5a97587a270a250a2a082ba62b0525471215095b754b7b49774a582a5b765b265807387a276a275a265a270a250a2a082)) = box30498_13_gram112_run0 := by decide +kernel

private def box30498_13_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram112_run0.bind (run row30498Orientation.signs 24 0x504154b7b49774a540a5b475978398425471504142a09230712092ba90ba32a7549798a584a574a542a540a5a375a954))).map Grid.toRows)
private def box30498_13_gram112_run32 : Option (Grid 12) := box30498_13_gram112_run32Rows.map Grid.ofRows
private theorem box30498_13_gram112_run32_eq : (box30498_13_gram112_run0.bind (run row30498Orientation.signs 24 0x504154b7b49774a540a5b475978398425471504142a09230712092ba90ba32a7549798a584a574a542a540a5a375a954)) = box30498_13_gram112_run32 := by decide +kernel

private theorem box30498_13_gram112_run : box30498_13_gram110_right.bind (run row30498Orientation.signs 56 0x504154b7b49774a540a5b475978398425471504142a09230712092ba90ba32a7549798a584a574a542a540a5a375a954547140512150712053a85497a38774a5a97587a270a250a2a082ba62b0525471215095b754b7b49774a582a5b765b265807387a276a275a265a270a250a2a082) = box30498_13_gram112_run32 :=
  run_from_eq row30498Orientation.signs 32 24 0x504154b7b49774a540a5b475978398425471504142a09230712092ba90ba32a7549798a584a574a542a540a5a375a954547140512150712053a85497a38774a5a97587a270a250a2a082ba62b0525471215095b754b7b49774a582a5b765b265807387a276a275a265a270a250a2a082 box30498_13_gram112_run0_eq (box30498_13_gram112_run32_eq)

def box30498_13_gram112 : Tree 12 := .close 56 0x504154b7b49774a540a5b475978398425471504142a09230712092ba90ba32a7549798a584a574a542a540a5a375a954547140512150712053a85497a38774a5a97587a270a250a2a082ba62b0525471215095b754b7b49774a582a5b765b265807387a276a275a265a270a250a2a082
private theorem box30498_13_gram112_checked : box30498_13_gram112.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram110_right = true :=
  Tree.checkToFrom_close_eq box30498_13_gram112_run (by decide +kernel)

def box30498_13_gram110 : Tree 12 := .split 7 0x547171208073215087a582a550a2 2 10 (-79651977713123) box30498_13_gram111 box30498_13_gram112
private theorem box30498_13_gram110_checked : box30498_13_gram110.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram109_left = true :=
  Tree.checkToFrom_split_eq box30498_13_gram110_run box30498_13_gram110_left_eq box30498_13_gram110_right_eq box30498_13_gram111_checked box30498_13_gram112_checked

private def box30498_13_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram109_right.bind (run row30498Orientation.signs 13 0xa1b071208073b052215087a582a5ba756475b26575a265a250a2))).map Grid.toRows)
private def box30498_13_gram113_run0 : Option (Grid 12) := box30498_13_gram113_run0Rows.map Grid.ofRows
private theorem box30498_13_gram113_run0_eq : (box30498_13_gram109_right.bind (run row30498Orientation.signs 13 0xa1b071208073b052215087a582a5ba756475b26575a265a250a2)) = box30498_13_gram113_run0 := by decide +kernel

private theorem box30498_13_gram113_run : box30498_13_gram109_right.bind (run row30498Orientation.signs 13 0xa1b071208073b052215087a582a5ba756475b26575a265a250a2) = box30498_13_gram113_run0 :=
  box30498_13_gram113_run0_eq

private def box30498_13_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram113_run0 0 0 2 10 (-79651977713123) false).map Grid.toRows)
private def box30498_13_gram113_left : Option (Grid 12) := box30498_13_gram113_leftRows.map Grid.ofRows
private theorem box30498_13_gram113_left_eq : splitChild? row30498Orientation.signs box30498_13_gram113_run0 0 0 2 10 (-79651977713123) false = box30498_13_gram113_left := by decide +kernel

private def box30498_13_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram113_run0 0 0 2 10 (-79651977713123) true).map Grid.toRows)
private def box30498_13_gram113_right : Option (Grid 12) := box30498_13_gram113_rightRows.map Grid.ofRows
private theorem box30498_13_gram113_right_eq : splitChild? row30498Orientation.signs box30498_13_gram113_run0 0 0 2 10 (-79651977713123) true = box30498_13_gram113_right := by decide +kernel

private def box30498_13_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram113_left.bind (run row30498Orientation.signs 32 0xb19797a696b591a571a5b795a195a9759675b1759175a1b491a471949574a9549754978398425471712092ba42ba95b754b792a7b49784a574a542a521a5a185a975b475b175917571949574a9549783984254718120712092ba549784a574a542a571a521a59175a1947194547171b021507120549792b698a5a97596759175a954807387a2b0a270a250a2a082ba62547171b02150712095b754b7b49742a682a521a5a975b475a175b765b265807387a276a275a265a2b0a270a250a2a082ba62))).map Grid.toRows)
private def box30498_13_gram114_run0 : Option (Grid 12) := box30498_13_gram114_run0Rows.map Grid.ofRows
private theorem box30498_13_gram114_run0_eq : (box30498_13_gram113_left.bind (run row30498Orientation.signs 32 0xb19797a696b591a571a5b795a195a9759675b1759175a1b491a471949574a9549754978398425471712092ba42ba95b754b792a7b49784a574a542a521a5a185a975b475b175917571949574a9549783984254718120712092ba549784a574a542a571a521a59175a1947194547171b021507120549792b698a5a97596759175a954807387a2b0a270a250a2a082ba62547171b02150712095b754b7b49742a682a521a5a975b475a175b765b265807387a276a275a265a2b0a270a250a2a082ba62)) = box30498_13_gram114_run0 := by decide +kernel

private def box30498_13_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram114_run0.bind (run row30498Orientation.signs 32 0xb19797a696b591a571a5b795a195a9759675b1759175a1b491a471949574a9549754978398425471712092ba42ba95b754b792a7b49784a574a542a521a5a185a975b475b175917571949574a9549783984254718120712092ba549784a574a542a571a521a59175a1947194547171b021507120549792b698a5a97596759175a954))).map Grid.toRows)
private def box30498_13_gram114_run32 : Option (Grid 12) := box30498_13_gram114_run32Rows.map Grid.ofRows
private theorem box30498_13_gram114_run32_eq : (box30498_13_gram114_run0.bind (run row30498Orientation.signs 32 0xb19797a696b591a571a5b795a195a9759675b1759175a1b491a471949574a9549754978398425471712092ba42ba95b754b792a7b49784a574a542a521a5a185a975b475b175917571949574a9549783984254718120712092ba549784a574a542a571a521a59175a1947194547171b021507120549792b698a5a97596759175a954)) = box30498_13_gram114_run32 := by decide +kernel

private def box30498_13_gram114_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram114_run32.bind (run row30498Orientation.signs 32 0xb19797a696b591a571a5b795a195a9759675b1759175a1b491a471949574a9549754978398425471712092ba42ba95b754b792a7b49784a574a542a521a5a185a975))).map Grid.toRows)
private def box30498_13_gram114_run64 : Option (Grid 12) := box30498_13_gram114_run64Rows.map Grid.ofRows
private theorem box30498_13_gram114_run64_eq : (box30498_13_gram114_run32.bind (run row30498Orientation.signs 32 0xb19797a696b591a571a5b795a195a9759675b1759175a1b491a471949574a9549754978398425471712092ba42ba95b754b792a7b49784a574a542a521a5a185a975)) = box30498_13_gram114_run64 := by decide +kernel

private def box30498_13_gram114_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram114_run64.bind (run row30498Orientation.signs 1 0xb197))).map Grid.toRows)
private def box30498_13_gram114_run96 : Option (Grid 12) := box30498_13_gram114_run96Rows.map Grid.ofRows
private theorem box30498_13_gram114_run96_eq : (box30498_13_gram114_run64.bind (run row30498Orientation.signs 1 0xb197)) = box30498_13_gram114_run96 := by decide +kernel

private theorem box30498_13_gram114_run : box30498_13_gram113_left.bind (run row30498Orientation.signs 97 0xb19797a696b591a571a5b795a195a9759675b1759175a1b491a471949574a9549754978398425471712092ba42ba95b754b792a7b49784a574a542a521a5a185a975b475b175917571949574a9549783984254718120712092ba549784a574a542a571a521a59175a1947194547171b021507120549792b698a5a97596759175a954807387a2b0a270a250a2a082ba62547171b02150712095b754b7b49742a682a521a5a975b475a175b765b265807387a276a275a265a2b0a270a250a2a082ba62) = box30498_13_gram114_run96 :=
  run_from_eq row30498Orientation.signs 32 65 0xb19797a696b591a571a5b795a195a9759675b1759175a1b491a471949574a9549754978398425471712092ba42ba95b754b792a7b49784a574a542a521a5a185a975b475b175917571949574a9549783984254718120712092ba549784a574a542a571a521a59175a1947194547171b021507120549792b698a5a97596759175a954807387a2b0a270a250a2a082ba62547171b02150712095b754b7b49742a682a521a5a975b475a175b765b265807387a276a275a265a2b0a270a250a2a082ba62 box30498_13_gram114_run0_eq (run_from_eq row30498Orientation.signs 32 33 0xb19797a696b591a571a5b795a195a9759675b1759175a1b491a471949574a9549754978398425471712092ba42ba95b754b792a7b49784a574a542a521a5a185a975b475b175917571949574a9549783984254718120712092ba549784a574a542a571a521a59175a1947194547171b021507120549792b698a5a97596759175a954 box30498_13_gram114_run32_eq (run_from_eq row30498Orientation.signs 32 1 0xb19797a696b591a571a5b795a195a9759675b1759175a1b491a471949574a9549754978398425471712092ba42ba95b754b792a7b49784a574a542a521a5a185a975 box30498_13_gram114_run64_eq (box30498_13_gram114_run96_eq)))

def box30498_13_gram114 : Tree 12 := .close 97 0xb19797a696b591a571a5b795a195a9759675b1759175a1b491a471949574a9549754978398425471712092ba42ba95b754b792a7b49784a574a542a521a5a185a975b475b175917571949574a9549783984254718120712092ba549784a574a542a571a521a59175a1947194547171b021507120549792b698a5a97596759175a954807387a2b0a270a250a2a082ba62547171b02150712095b754b7b49742a682a521a5a975b475a175b765b265807387a276a275a265a2b0a270a250a2a082ba62
private theorem box30498_13_gram114_checked : box30498_13_gram114.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram113_left = true :=
  Tree.checkToFrom_close_eq box30498_13_gram114_run (by decide +kernel)

private def box30498_13_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram113_right.bind (run row30498Orientation.signs 32 0x10a4a194a05454714051504140bab497549774a5a975917571949783b0a250a2a082984295b792a7549784a574a542a591757194a954978380739853984254714051a1b0712092ba53a8549784a574a542a521a5b1759175a194a9545471a1b071b0215071205497a38792b6a9759675917587a2b0a270a250a2a082ba622150712095b782a5b765b265807387a276a275a265a270a250a2a082))).map Grid.toRows)
private def box30498_13_gram115_run0 : Option (Grid 12) := box30498_13_gram115_run0Rows.map Grid.ofRows
private theorem box30498_13_gram115_run0_eq : (box30498_13_gram113_right.bind (run row30498Orientation.signs 32 0x10a4a194a05454714051504140bab497549774a5a975917571949783b0a250a2a082984295b792a7549784a574a542a591757194a954978380739853984254714051a1b0712092ba53a8549784a574a542a521a5b1759175a194a9545471a1b071b0215071205497a38792b6a9759675917587a2b0a270a250a2a082ba622150712095b782a5b765b265807387a276a275a265a270a250a2a082)) = box30498_13_gram115_run0 := by decide +kernel

private def box30498_13_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram115_run0.bind (run row30498Orientation.signs 32 0x10a4a194a05454714051504140bab497549774a5a975917571949783b0a250a2a082984295b792a7549784a574a542a591757194a954978380739853984254714051a1b0712092ba53a8549784a574a542a521a5b1759175a194))).map Grid.toRows)
private def box30498_13_gram115_run32 : Option (Grid 12) := box30498_13_gram115_run32Rows.map Grid.ofRows
private theorem box30498_13_gram115_run32_eq : (box30498_13_gram115_run0.bind (run row30498Orientation.signs 32 0x10a4a194a05454714051504140bab497549774a5a975917571949783b0a250a2a082984295b792a7549784a574a542a591757194a954978380739853984254714051a1b0712092ba53a8549784a574a542a521a5b1759175a194)) = box30498_13_gram115_run32 := by decide +kernel

private def box30498_13_gram115_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram115_run32.bind (run row30498Orientation.signs 13 0x10a4a194a05454714051504140bab497549774a5a97591757194))).map Grid.toRows)
private def box30498_13_gram115_run64 : Option (Grid 12) := box30498_13_gram115_run64Rows.map Grid.ofRows
private theorem box30498_13_gram115_run64_eq : (box30498_13_gram115_run32.bind (run row30498Orientation.signs 13 0x10a4a194a05454714051504140bab497549774a5a97591757194)) = box30498_13_gram115_run64 := by decide +kernel

private theorem box30498_13_gram115_run : box30498_13_gram113_right.bind (run row30498Orientation.signs 77 0x10a4a194a05454714051504140bab497549774a5a975917571949783b0a250a2a082984295b792a7549784a574a542a591757194a954978380739853984254714051a1b0712092ba53a8549784a574a542a521a5b1759175a194a9545471a1b071b0215071205497a38792b6a9759675917587a2b0a270a250a2a082ba622150712095b782a5b765b265807387a276a275a265a270a250a2a082) = box30498_13_gram115_run64 :=
  run_from_eq row30498Orientation.signs 32 45 0x10a4a194a05454714051504140bab497549774a5a975917571949783b0a250a2a082984295b792a7549784a574a542a591757194a954978380739853984254714051a1b0712092ba53a8549784a574a542a521a5b1759175a194a9545471a1b071b0215071205497a38792b6a9759675917587a2b0a270a250a2a082ba622150712095b782a5b765b265807387a276a275a265a270a250a2a082 box30498_13_gram115_run0_eq (run_from_eq row30498Orientation.signs 32 13 0x10a4a194a05454714051504140bab497549774a5a975917571949783b0a250a2a082984295b792a7549784a574a542a591757194a954978380739853984254714051a1b0712092ba53a8549784a574a542a521a5b1759175a194 box30498_13_gram115_run32_eq (box30498_13_gram115_run64_eq))

def box30498_13_gram115 : Tree 12 := .close 77 0x10a4a194a05454714051504140bab497549774a5a975917571949783b0a250a2a082984295b792a7549784a574a542a591757194a954978380739853984254714051a1b0712092ba53a8549784a574a542a521a5b1759175a194a9545471a1b071b0215071205497a38792b6a9759675917587a2b0a270a250a2a082ba622150712095b782a5b765b265807387a276a275a265a270a250a2a082
private theorem box30498_13_gram115_checked : box30498_13_gram115.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram113_right = true :=
  Tree.checkToFrom_close_eq box30498_13_gram115_run (by decide +kernel)

def box30498_13_gram113 : Tree 12 := .split 13 0xa1b071208073b052215087a582a5ba756475b26575a265a250a2 2 10 (-79651977713123) box30498_13_gram114 box30498_13_gram115
private theorem box30498_13_gram113_checked : box30498_13_gram113.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram109_right = true :=
  Tree.checkToFrom_split_eq box30498_13_gram113_run box30498_13_gram113_left_eq box30498_13_gram113_right_eq box30498_13_gram114_checked box30498_13_gram115_checked

def box30498_13_gram109 : Tree 12 := .split 8 0x5471712070a2a082215082a550a2a072 5 10 (92701416447981) box30498_13_gram110 box30498_13_gram113
private theorem box30498_13_gram109_checked : box30498_13_gram109.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram108_left = true :=
  Tree.checkToFrom_split_eq box30498_13_gram109_run box30498_13_gram109_left_eq box30498_13_gram109_right_eq box30498_13_gram110_checked box30498_13_gram113_checked

private def box30498_13_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram108_right.bind (run row30498Orientation.signs 3 0x215050a2a072))).map Grid.toRows)
private def box30498_13_gram116_run0 : Option (Grid 12) := box30498_13_gram116_run0Rows.map Grid.ofRows
private theorem box30498_13_gram116_run0_eq : (box30498_13_gram108_right.bind (run row30498Orientation.signs 3 0x215050a2a072)) = box30498_13_gram116_run0 := by decide +kernel

private theorem box30498_13_gram116_run : box30498_13_gram108_right.bind (run row30498Orientation.signs 3 0x215050a2a072) = box30498_13_gram116_run0 :=
  box30498_13_gram116_run0_eq

private def box30498_13_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram116_run0 0 0 5 10 (92701416447981) false).map Grid.toRows)
private def box30498_13_gram116_left : Option (Grid 12) := box30498_13_gram116_leftRows.map Grid.ofRows
private theorem box30498_13_gram116_left_eq : splitChild? row30498Orientation.signs box30498_13_gram116_run0 0 0 5 10 (92701416447981) false = box30498_13_gram116_left := by decide +kernel

private def box30498_13_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram116_run0 0 0 5 10 (92701416447981) true).map Grid.toRows)
private def box30498_13_gram116_right : Option (Grid 12) := box30498_13_gram116_rightRows.map Grid.ofRows
private theorem box30498_13_gram116_right_eq : splitChild? row30498Orientation.signs box30498_13_gram116_run0 0 0 5 10 (92701416447981) true = box30498_13_gram116_right := by decide +kernel

private def box30498_13_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram116_left.bind (run row30498Orientation.signs 10 0x54717120807370a2a082215087a582a575a250a2))).map Grid.toRows)
private def box30498_13_gram117_run0 : Option (Grid 12) := box30498_13_gram117_run0Rows.map Grid.ofRows
private theorem box30498_13_gram117_run0_eq : (box30498_13_gram116_left.bind (run row30498Orientation.signs 10 0x54717120807370a2a082215087a582a575a250a2)) = box30498_13_gram117_run0 := by decide +kernel

private theorem box30498_13_gram117_run : box30498_13_gram116_left.bind (run row30498Orientation.signs 10 0x54717120807370a2a082215087a582a575a250a2) = box30498_13_gram117_run0 :=
  box30498_13_gram117_run0_eq

private def box30498_13_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram117_run0 0 0 2 10 (-74181484490934) false).map Grid.toRows)
private def box30498_13_gram117_left : Option (Grid 12) := box30498_13_gram117_leftRows.map Grid.ofRows
private theorem box30498_13_gram117_left_eq : splitChild? row30498Orientation.signs box30498_13_gram117_run0 0 0 2 10 (-74181484490934) false = box30498_13_gram117_left := by decide +kernel

private def box30498_13_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram117_run0 0 0 2 10 (-74181484490934) true).map Grid.toRows)
private def box30498_13_gram117_right : Option (Grid 12) := box30498_13_gram117_rightRows.map Grid.ofRows
private theorem box30498_13_gram117_right_eq : splitChild? row30498Orientation.signs box30498_13_gram117_run0 0 0 2 10 (-74181484490934) true = box30498_13_gram117_right := by decide +kernel

private def box30498_13_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram117_left.bind (run row30498Orientation.signs 32 0x541040ba50a854b7ba97b49774a5b7957495b475b0a49574a954a05497839842957154714051504142a09230712032a7b497549784a574a592a542a571a540a5a375917591a4a194a9548073985370a250a2a08254714051a1b021509230712090ba53a832a75497a38774a5a975b1759175807387a2b0a270a250a2a082ba6254712150712095b754b7b49774a582a5b765b265807387a276a275a265a270a250a2a082))).map Grid.toRows)
private def box30498_13_gram118_run0 : Option (Grid 12) := box30498_13_gram118_run0Rows.map Grid.ofRows
private theorem box30498_13_gram118_run0_eq : (box30498_13_gram117_left.bind (run row30498Orientation.signs 32 0x541040ba50a854b7ba97b49774a5b7957495b475b0a49574a954a05497839842957154714051504142a09230712032a7b497549784a574a592a542a571a540a5a375917591a4a194a9548073985370a250a2a08254714051a1b021509230712090ba53a832a75497a38774a5a975b1759175807387a2b0a270a250a2a082ba6254712150712095b754b7b49774a582a5b765b265807387a276a275a265a270a250a2a082)) = box30498_13_gram118_run0 := by decide +kernel

private def box30498_13_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram118_run0.bind (run row30498Orientation.signs 32 0x541040ba50a854b7ba97b49774a5b7957495b475b0a49574a954a05497839842957154714051504142a09230712032a7b497549784a574a592a542a571a540a5a375917591a4a194a9548073985370a250a2a08254714051a1b021509230712090ba53a8))).map Grid.toRows)
private def box30498_13_gram118_run32 : Option (Grid 12) := box30498_13_gram118_run32Rows.map Grid.ofRows
private theorem box30498_13_gram118_run32_eq : (box30498_13_gram118_run0.bind (run row30498Orientation.signs 32 0x541040ba50a854b7ba97b49774a5b7957495b475b0a49574a954a05497839842957154714051504142a09230712032a7b497549784a574a592a542a571a540a5a375917591a4a194a9548073985370a250a2a08254714051a1b021509230712090ba53a8)) = box30498_13_gram118_run32 := by decide +kernel

private def box30498_13_gram118_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram118_run32.bind (run row30498Orientation.signs 18 0x541040ba50a854b7ba97b49774a5b7957495b475b0a49574a954a0549783984295715471))).map Grid.toRows)
private def box30498_13_gram118_run64 : Option (Grid 12) := box30498_13_gram118_run64Rows.map Grid.ofRows
private theorem box30498_13_gram118_run64_eq : (box30498_13_gram118_run32.bind (run row30498Orientation.signs 18 0x541040ba50a854b7ba97b49774a5b7957495b475b0a49574a954a0549783984295715471)) = box30498_13_gram118_run64 := by decide +kernel

private theorem box30498_13_gram118_run : box30498_13_gram117_left.bind (run row30498Orientation.signs 82 0x541040ba50a854b7ba97b49774a5b7957495b475b0a49574a954a05497839842957154714051504142a09230712032a7b497549784a574a592a542a571a540a5a375917591a4a194a9548073985370a250a2a08254714051a1b021509230712090ba53a832a75497a38774a5a975b1759175807387a2b0a270a250a2a082ba6254712150712095b754b7b49774a582a5b765b265807387a276a275a265a270a250a2a082) = box30498_13_gram118_run64 :=
  run_from_eq row30498Orientation.signs 32 50 0x541040ba50a854b7ba97b49774a5b7957495b475b0a49574a954a05497839842957154714051504142a09230712032a7b497549784a574a592a542a571a540a5a375917591a4a194a9548073985370a250a2a08254714051a1b021509230712090ba53a832a75497a38774a5a975b1759175807387a2b0a270a250a2a082ba6254712150712095b754b7b49774a582a5b765b265807387a276a275a265a270a250a2a082 box30498_13_gram118_run0_eq (run_from_eq row30498Orientation.signs 32 18 0x541040ba50a854b7ba97b49774a5b7957495b475b0a49574a954a05497839842957154714051504142a09230712032a7b497549784a574a592a542a571a540a5a375917591a4a194a9548073985370a250a2a08254714051a1b021509230712090ba53a8 box30498_13_gram118_run32_eq (box30498_13_gram118_run64_eq))

def box30498_13_gram118 : Tree 12 := .close 82 0x541040ba50a854b7ba97b49774a5b7957495b475b0a49574a954a05497839842957154714051504142a09230712032a7b497549784a574a592a542a571a540a5a375917591a4a194a9548073985370a250a2a08254714051a1b021509230712090ba53a832a75497a38774a5a975b1759175807387a2b0a270a250a2a082ba6254712150712095b754b7b49774a582a5b765b265807387a276a275a265a270a250a2a082
private theorem box30498_13_gram118_checked : box30498_13_gram118.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram117_left = true :=
  Tree.checkToFrom_close_eq box30498_13_gram118_run (by decide +kernel)

private def box30498_13_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram117_right.bind (run row30498Orientation.signs 32 0x759497839873874397a284a254a2a942984284a092a042a043b995b797a584a574a592a542a540a5a975b475b375a95450a2a0825471405171509230712090ba53a895b75497a38774a5a975807387a2b0a270a250a2a082ba62b76254712150712095b754b7b49774a582a5b475b765b265807387a276a275a265a270a250a2a082))).map Grid.toRows)
private def box30498_13_gram119_run0 : Option (Grid 12) := box30498_13_gram119_run0Rows.map Grid.ofRows
private theorem box30498_13_gram119_run0_eq : (box30498_13_gram117_right.bind (run row30498Orientation.signs 32 0x759497839873874397a284a254a2a942984284a092a042a043b995b797a584a574a592a542a540a5a975b475b375a95450a2a0825471405171509230712090ba53a895b75497a38774a5a975807387a2b0a270a250a2a082ba62b76254712150712095b754b7b49774a582a5b475b765b265807387a276a275a265a270a250a2a082)) = box30498_13_gram119_run0 := by decide +kernel

private def box30498_13_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram119_run0.bind (run row30498Orientation.signs 32 0x759497839873874397a284a254a2a942984284a092a042a043b995b797a584a574a592a542a540a5a975b475b375a95450a2a0825471405171509230712090ba53a8))).map Grid.toRows)
private def box30498_13_gram119_run32 : Option (Grid 12) := box30498_13_gram119_run32Rows.map Grid.ofRows
private theorem box30498_13_gram119_run32_eq : (box30498_13_gram119_run0.bind (run row30498Orientation.signs 32 0x759497839873874397a284a254a2a942984284a092a042a043b995b797a584a574a592a542a540a5a975b475b375a95450a2a0825471405171509230712090ba53a8)) = box30498_13_gram119_run32 := by decide +kernel

private def box30498_13_gram119_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram119_run32.bind (run row30498Orientation.signs 1 0x7594))).map Grid.toRows)
private def box30498_13_gram119_run64 : Option (Grid 12) := box30498_13_gram119_run64Rows.map Grid.ofRows
private theorem box30498_13_gram119_run64_eq : (box30498_13_gram119_run32.bind (run row30498Orientation.signs 1 0x7594)) = box30498_13_gram119_run64 := by decide +kernel

private theorem box30498_13_gram119_run : box30498_13_gram117_right.bind (run row30498Orientation.signs 65 0x759497839873874397a284a254a2a942984284a092a042a043b995b797a584a574a592a542a540a5a975b475b375a95450a2a0825471405171509230712090ba53a895b75497a38774a5a975807387a2b0a270a250a2a082ba62b76254712150712095b754b7b49774a582a5b475b765b265807387a276a275a265a270a250a2a082) = box30498_13_gram119_run64 :=
  run_from_eq row30498Orientation.signs 32 33 0x759497839873874397a284a254a2a942984284a092a042a043b995b797a584a574a592a542a540a5a975b475b375a95450a2a0825471405171509230712090ba53a895b75497a38774a5a975807387a2b0a270a250a2a082ba62b76254712150712095b754b7b49774a582a5b475b765b265807387a276a275a265a270a250a2a082 box30498_13_gram119_run0_eq (run_from_eq row30498Orientation.signs 32 1 0x759497839873874397a284a254a2a942984284a092a042a043b995b797a584a574a592a542a540a5a975b475b375a95450a2a0825471405171509230712090ba53a8 box30498_13_gram119_run32_eq (box30498_13_gram119_run64_eq))

def box30498_13_gram119 : Tree 12 := .close 65 0x759497839873874397a284a254a2a942984284a092a042a043b995b797a584a574a592a542a540a5a975b475b375a95450a2a0825471405171509230712090ba53a895b75497a38774a5a975807387a2b0a270a250a2a082ba62b76254712150712095b754b7b49774a582a5b475b765b265807387a276a275a265a270a250a2a082
private theorem box30498_13_gram119_checked : box30498_13_gram119.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram117_right = true :=
  Tree.checkToFrom_close_eq box30498_13_gram119_run (by decide +kernel)

def box30498_13_gram117 : Tree 12 := .split 10 0x54717120807370a2a082215087a582a575a250a2 2 10 (-74181484490934) box30498_13_gram118 box30498_13_gram119
private theorem box30498_13_gram117_checked : box30498_13_gram117.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram116_left = true :=
  Tree.checkToFrom_split_eq box30498_13_gram117_run box30498_13_gram117_left_eq box30498_13_gram117_right_eq box30498_13_gram118_checked box30498_13_gram119_checked

private def box30498_13_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram116_right.bind (run row30498Orientation.signs 11 0x7120a1b08073b0a270a287a582a5ba75b26575a265a2))).map Grid.toRows)
private def box30498_13_gram120_run0 : Option (Grid 12) := box30498_13_gram120_run0Rows.map Grid.ofRows
private theorem box30498_13_gram120_run0_eq : (box30498_13_gram116_right.bind (run row30498Orientation.signs 11 0x7120a1b08073b0a270a287a582a5ba75b26575a265a2)) = box30498_13_gram120_run0 := by decide +kernel

private theorem box30498_13_gram120_run : box30498_13_gram116_right.bind (run row30498Orientation.signs 11 0x7120a1b08073b0a270a287a582a5ba75b26575a265a2) = box30498_13_gram120_run0 :=
  box30498_13_gram120_run0_eq

private def box30498_13_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram120_run0 0 0 2 10 (-74181484490934) false).map Grid.toRows)
private def box30498_13_gram120_left : Option (Grid 12) := box30498_13_gram120_leftRows.map Grid.ofRows
private theorem box30498_13_gram120_left_eq : splitChild? row30498Orientation.signs box30498_13_gram120_run0 0 0 2 10 (-74181484490934) false = box30498_13_gram120_left := by decide +kernel

private def box30498_13_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram120_run0 0 0 2 10 (-74181484490934) true).map Grid.toRows)
private def box30498_13_gram120_right : Option (Grid 12) := box30498_13_gram120_rightRows.map Grid.ofRows
private theorem box30498_13_gram120_right_eq : splitChild? row30498Orientation.signs box30498_13_gram120_run0 0 0 2 10 (-74181484490934) true = box30498_13_gram120_right := by decide +kernel

private def box30498_13_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram120_left.bind (run row30498Orientation.signs 32 0x40214280218042a992a792a581a521a5a975a1b4a194a9549783984254714051712092ba95b792a7b497549784a574a542a5a975b17591759574a9549783984254712150712092ba549784a574a542a5a9548073985370a250a2a08254712150712053a85497a38792b69675807387a270a250a2a082215095b782a5ba75a975b765b265807387a276a275a265a270a250a2a082))).map Grid.toRows)
private def box30498_13_gram121_run0 : Option (Grid 12) := box30498_13_gram121_run0Rows.map Grid.ofRows
private theorem box30498_13_gram121_run0_eq : (box30498_13_gram120_left.bind (run row30498Orientation.signs 32 0x40214280218042a992a792a581a521a5a975a1b4a194a9549783984254714051712092ba95b792a7b497549784a574a542a5a975b17591759574a9549783984254712150712092ba549784a574a542a5a9548073985370a250a2a08254712150712053a85497a38792b69675807387a270a250a2a082215095b782a5ba75a975b765b265807387a276a275a265a270a250a2a082)) = box30498_13_gram121_run0 := by decide +kernel

private def box30498_13_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram121_run0.bind (run row30498Orientation.signs 32 0x40214280218042a992a792a581a521a5a975a1b4a194a9549783984254714051712092ba95b792a7b497549784a574a542a5a975b17591759574a9549783984254712150712092ba549784a574a542a5a9548073))).map Grid.toRows)
private def box30498_13_gram121_run32 : Option (Grid 12) := box30498_13_gram121_run32Rows.map Grid.ofRows
private theorem box30498_13_gram121_run32_eq : (box30498_13_gram121_run0.bind (run row30498Orientation.signs 32 0x40214280218042a992a792a581a521a5a975a1b4a194a9549783984254714051712092ba95b792a7b497549784a574a542a5a975b17591759574a9549783984254712150712092ba549784a574a542a5a9548073)) = box30498_13_gram121_run32 := by decide +kernel

private def box30498_13_gram121_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram121_run32.bind (run row30498Orientation.signs 10 0x40214280218042a992a792a581a521a5a975a1b4))).map Grid.toRows)
private def box30498_13_gram121_run64 : Option (Grid 12) := box30498_13_gram121_run64Rows.map Grid.ofRows
private theorem box30498_13_gram121_run64_eq : (box30498_13_gram121_run32.bind (run row30498Orientation.signs 10 0x40214280218042a992a792a581a521a5a975a1b4)) = box30498_13_gram121_run64 := by decide +kernel

private theorem box30498_13_gram121_run : box30498_13_gram120_left.bind (run row30498Orientation.signs 74 0x40214280218042a992a792a581a521a5a975a1b4a194a9549783984254714051712092ba95b792a7b497549784a574a542a5a975b17591759574a9549783984254712150712092ba549784a574a542a5a9548073985370a250a2a08254712150712053a85497a38792b69675807387a270a250a2a082215095b782a5ba75a975b765b265807387a276a275a265a270a250a2a082) = box30498_13_gram121_run64 :=
  run_from_eq row30498Orientation.signs 32 42 0x40214280218042a992a792a581a521a5a975a1b4a194a9549783984254714051712092ba95b792a7b497549784a574a542a5a975b17591759574a9549783984254712150712092ba549784a574a542a5a9548073985370a250a2a08254712150712053a85497a38792b69675807387a270a250a2a082215095b782a5ba75a975b765b265807387a276a275a265a270a250a2a082 box30498_13_gram121_run0_eq (run_from_eq row30498Orientation.signs 32 10 0x40214280218042a992a792a581a521a5a975a1b4a194a9549783984254714051712092ba95b792a7b497549784a574a542a5a975b17591759574a9549783984254712150712092ba549784a574a542a5a9548073 box30498_13_gram121_run32_eq (box30498_13_gram121_run64_eq))

def box30498_13_gram121 : Tree 12 := .close 74 0x40214280218042a992a792a581a521a5a975a1b4a194a9549783984254714051712092ba95b792a7b497549784a574a542a5a975b17591759574a9549783984254712150712092ba549784a574a542a5a9548073985370a250a2a08254712150712053a85497a38792b69675807387a270a250a2a082215095b782a5ba75a975b765b265807387a276a275a265a270a250a2a082
private theorem box30498_13_gram121_checked : box30498_13_gram121.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram120_left = true :=
  Tree.checkToFrom_close_eq box30498_13_gram121_run (by decide +kernel)

private def box30498_13_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram120_right.bind (run row30498Orientation.signs 32 0x805484738073874384a254714251405150412150712040ba43b954b7b49774a5b475b3757194978370a250a2a08298425471405121509230712092ba90ba53a832a7549798a584a574a542a571a5a375a194a9548073b0a270a250a2a08254712150712053a85497a387a9759175807387a270a250a2a082ba622150712095b782a521a5ba75a175b765b265807387a276a275a265a270a250a2a082))).map Grid.toRows)
private def box30498_13_gram122_run0 : Option (Grid 12) := box30498_13_gram122_run0Rows.map Grid.ofRows
private theorem box30498_13_gram122_run0_eq : (box30498_13_gram120_right.bind (run row30498Orientation.signs 32 0x805484738073874384a254714251405150412150712040ba43b954b7b49774a5b475b3757194978370a250a2a08298425471405121509230712092ba90ba53a832a7549798a584a574a542a571a5a375a194a9548073b0a270a250a2a08254712150712053a85497a387a9759175807387a270a250a2a082ba622150712095b782a521a5ba75a175b765b265807387a276a275a265a270a250a2a082)) = box30498_13_gram122_run0 := by decide +kernel

private def box30498_13_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram122_run0.bind (run row30498Orientation.signs 32 0x805484738073874384a254714251405150412150712040ba43b954b7b49774a5b475b3757194978370a250a2a08298425471405121509230712092ba90ba53a832a7549798a584a574a542a571a5a375a194a9548073b0a270a250a2))).map Grid.toRows)
private def box30498_13_gram122_run32 : Option (Grid 12) := box30498_13_gram122_run32Rows.map Grid.ofRows
private theorem box30498_13_gram122_run32_eq : (box30498_13_gram122_run0.bind (run row30498Orientation.signs 32 0x805484738073874384a254714251405150412150712040ba43b954b7b49774a5b475b3757194978370a250a2a08298425471405121509230712092ba90ba53a832a7549798a584a574a542a571a5a375a194a9548073b0a270a250a2)) = box30498_13_gram122_run32 := by decide +kernel

private def box30498_13_gram122_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram122_run32.bind (run row30498Orientation.signs 14 0x805484738073874384a254714251405150412150712040ba43b954b7))).map Grid.toRows)
private def box30498_13_gram122_run64 : Option (Grid 12) := box30498_13_gram122_run64Rows.map Grid.ofRows
private theorem box30498_13_gram122_run64_eq : (box30498_13_gram122_run32.bind (run row30498Orientation.signs 14 0x805484738073874384a254714251405150412150712040ba43b954b7)) = box30498_13_gram122_run64 := by decide +kernel

private theorem box30498_13_gram122_run : box30498_13_gram120_right.bind (run row30498Orientation.signs 78 0x805484738073874384a254714251405150412150712040ba43b954b7b49774a5b475b3757194978370a250a2a08298425471405121509230712092ba90ba53a832a7549798a584a574a542a571a5a375a194a9548073b0a270a250a2a08254712150712053a85497a387a9759175807387a270a250a2a082ba622150712095b782a521a5ba75a175b765b265807387a276a275a265a270a250a2a082) = box30498_13_gram122_run64 :=
  run_from_eq row30498Orientation.signs 32 46 0x805484738073874384a254714251405150412150712040ba43b954b7b49774a5b475b3757194978370a250a2a08298425471405121509230712092ba90ba53a832a7549798a584a574a542a571a5a375a194a9548073b0a270a250a2a08254712150712053a85497a387a9759175807387a270a250a2a082ba622150712095b782a521a5ba75a175b765b265807387a276a275a265a270a250a2a082 box30498_13_gram122_run0_eq (run_from_eq row30498Orientation.signs 32 14 0x805484738073874384a254714251405150412150712040ba43b954b7b49774a5b475b3757194978370a250a2a08298425471405121509230712092ba90ba53a832a7549798a584a574a542a571a5a375a194a9548073b0a270a250a2 box30498_13_gram122_run32_eq (box30498_13_gram122_run64_eq))

def box30498_13_gram122 : Tree 12 := .close 78 0x805484738073874384a254714251405150412150712040ba43b954b7b49774a5b475b3757194978370a250a2a08298425471405121509230712092ba90ba53a832a7549798a584a574a542a571a5a375a194a9548073b0a270a250a2a08254712150712053a85497a387a9759175807387a270a250a2a082ba622150712095b782a521a5ba75a175b765b265807387a276a275a265a270a250a2a082
private theorem box30498_13_gram122_checked : box30498_13_gram122.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram120_right = true :=
  Tree.checkToFrom_close_eq box30498_13_gram122_run (by decide +kernel)

def box30498_13_gram120 : Tree 12 := .split 11 0x7120a1b08073b0a270a287a582a5ba75b26575a265a2 2 10 (-74181484490934) box30498_13_gram121 box30498_13_gram122
private theorem box30498_13_gram120_checked : box30498_13_gram120.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram116_right = true :=
  Tree.checkToFrom_split_eq box30498_13_gram120_run box30498_13_gram120_left_eq box30498_13_gram120_right_eq box30498_13_gram121_checked box30498_13_gram122_checked

def box30498_13_gram116 : Tree 12 := .split 3 0x215050a2a072 5 10 (92701416447981) box30498_13_gram117 box30498_13_gram120
private theorem box30498_13_gram116_checked : box30498_13_gram116.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram108_right = true :=
  Tree.checkToFrom_split_eq box30498_13_gram116_run box30498_13_gram116_left_eq box30498_13_gram116_right_eq box30498_13_gram117_checked box30498_13_gram120_checked

def box30498_13_gram108 : Tree 12 := .split 0 0x0 2 10 (-76916731102028) box30498_13_gram109 box30498_13_gram116
theorem box30498_13_gram108_checked : box30498_13_gram108.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram96_right = true :=
  Tree.checkToFrom_split_eq box30498_13_gram108_run box30498_13_gram108_left_eq box30498_13_gram108_right_eq box30498_13_gram109_checked box30498_13_gram116_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
