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
private def box30498_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram77_right.bind (run row30498Orientation.signs 4 0x215050a865a775a2))).map Grid.toRows)
private def box30498_13_gram85_run0 : Option (Grid 12) := box30498_13_gram85_run0Rows.map Grid.ofRows
private theorem box30498_13_gram85_run0_eq : (box30498_13_gram77_right.bind (run row30498Orientation.signs 4 0x215050a865a775a2)) = box30498_13_gram85_run0 := by decide +kernel

private theorem box30498_13_gram85_run : box30498_13_gram77_right.bind (run row30498Orientation.signs 4 0x215050a865a775a2) = box30498_13_gram85_run0 :=
  box30498_13_gram85_run0_eq

private def box30498_13_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram85_run0 0 0 2 10 (-87857717546406) false).map Grid.toRows)
private def box30498_13_gram85_left : Option (Grid 12) := box30498_13_gram85_leftRows.map Grid.ofRows
private theorem box30498_13_gram85_left_eq : splitChild? row30498Orientation.signs box30498_13_gram85_run0 0 0 2 10 (-87857717546406) false = box30498_13_gram85_left := by decide +kernel

private def box30498_13_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram85_run0 0 0 2 10 (-87857717546406) true).map Grid.toRows)
private def box30498_13_gram85_right : Option (Grid 12) := box30498_13_gram85_rightRows.map Grid.ofRows
private theorem box30498_13_gram85_right_eq : splitChild? row30498Orientation.signs box30498_13_gram85_run0 0 0 2 10 (-87857717546406) true = box30498_13_gram85_right := by decide +kernel

private def box30498_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram85_left.bind (run row30498Orientation.signs 18 0x712042a66475a0826072547171502150712050a882a576a275a265a270a250a2a082a072))).map Grid.toRows)
private def box30498_13_gram86_run0 : Option (Grid 12) := box30498_13_gram86_run0Rows.map Grid.ofRows
private theorem box30498_13_gram86_run0_eq : (box30498_13_gram85_left.bind (run row30498Orientation.signs 18 0x712042a66475a0826072547171502150712050a882a576a275a265a270a250a2a082a072)) = box30498_13_gram86_run0 := by decide +kernel

private theorem box30498_13_gram86_run : box30498_13_gram85_left.bind (run row30498Orientation.signs 18 0x712042a66475a0826072547171502150712050a882a576a275a265a270a250a2a082a072) = box30498_13_gram86_run0 :=
  box30498_13_gram86_run0_eq

private def box30498_13_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram86_run0 0 0 5 10 (92701416447981) false).map Grid.toRows)
private def box30498_13_gram86_left : Option (Grid 12) := box30498_13_gram86_leftRows.map Grid.ofRows
private theorem box30498_13_gram86_left_eq : splitChild? row30498Orientation.signs box30498_13_gram86_run0 0 0 5 10 (92701416447981) false = box30498_13_gram86_left := by decide +kernel

private def box30498_13_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram86_run0 0 0 5 10 (92701416447981) true).map Grid.toRows)
private def box30498_13_gram86_right : Option (Grid 12) := box30498_13_gram86_rightRows.map Grid.ofRows
private theorem box30498_13_gram86_right_eq : splitChild? row30498Orientation.signs box30498_13_gram86_run0 0 0 5 10 (92701416447981) true = box30498_13_gram86_right := by decide +kernel

private def box30498_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram86_left.bind (run row30498Orientation.signs 32 0xb74171b9b7a9ba97b49774a5a975b17591a4a954978398425471712092ba95b792a7549784a574a542a571a521a5a975a175a1b49574a954978398425471712092ba95b792a7b497549784a542a521a5a975b475b175a175a1947194a954978398425471712092ba92a784a542a521a5a1759175a194a9545471712092ba549721a5a975a1759175a1b071b02150712095b7b17570a250a2a082ba62b762b0522150b7a587a5b2a582a5b26575a265a250a2))).map Grid.toRows)
private def box30498_13_gram87_run0 : Option (Grid 12) := box30498_13_gram87_run0Rows.map Grid.ofRows
private theorem box30498_13_gram87_run0_eq : (box30498_13_gram86_left.bind (run row30498Orientation.signs 32 0xb74171b9b7a9ba97b49774a5a975b17591a4a954978398425471712092ba95b792a7549784a574a542a571a521a5a975a175a1b49574a954978398425471712092ba95b792a7b497549784a542a521a5a975b475b175a175a1947194a954978398425471712092ba92a784a542a521a5a1759175a194a9545471712092ba549721a5a975a1759175a1b071b02150712095b7b17570a250a2a082ba62b762b0522150b7a587a5b2a582a5b26575a265a250a2)) = box30498_13_gram87_run0 := by decide +kernel

private def box30498_13_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram87_run0.bind (run row30498Orientation.signs 32 0xb74171b9b7a9ba97b49774a5a975b17591a4a954978398425471712092ba95b792a7549784a574a542a571a521a5a975a175a1b49574a954978398425471712092ba95b792a7b497549784a542a521a5a975b475b175a175a1947194a954978398425471712092ba92a784a542a521a5a175))).map Grid.toRows)
private def box30498_13_gram87_run32 : Option (Grid 12) := box30498_13_gram87_run32Rows.map Grid.ofRows
private theorem box30498_13_gram87_run32_eq : (box30498_13_gram87_run0.bind (run row30498Orientation.signs 32 0xb74171b9b7a9ba97b49774a5a975b17591a4a954978398425471712092ba95b792a7549784a574a542a571a521a5a975a175a1b49574a954978398425471712092ba95b792a7b497549784a542a521a5a975b475b175a175a1947194a954978398425471712092ba92a784a542a521a5a175)) = box30498_13_gram87_run32 := by decide +kernel

private def box30498_13_gram87_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram87_run32.bind (run row30498Orientation.signs 25 0xb74171b9b7a9ba97b49774a5a975b17591a4a954978398425471712092ba95b792a7549784a574a542a571a521a5a975a175))).map Grid.toRows)
private def box30498_13_gram87_run64 : Option (Grid 12) := box30498_13_gram87_run64Rows.map Grid.ofRows
private theorem box30498_13_gram87_run64_eq : (box30498_13_gram87_run32.bind (run row30498Orientation.signs 25 0xb74171b9b7a9ba97b49774a5a975b17591a4a954978398425471712092ba95b792a7549784a574a542a571a521a5a975a175)) = box30498_13_gram87_run64 := by decide +kernel

private theorem box30498_13_gram87_run : box30498_13_gram86_left.bind (run row30498Orientation.signs 89 0xb74171b9b7a9ba97b49774a5a975b17591a4a954978398425471712092ba95b792a7549784a574a542a571a521a5a975a175a1b49574a954978398425471712092ba95b792a7b497549784a542a521a5a975b475b175a175a1947194a954978398425471712092ba92a784a542a521a5a1759175a194a9545471712092ba549721a5a975a1759175a1b071b02150712095b7b17570a250a2a082ba62b762b0522150b7a587a5b2a582a5b26575a265a250a2) = box30498_13_gram87_run64 :=
  run_from_eq row30498Orientation.signs 32 57 0xb74171b9b7a9ba97b49774a5a975b17591a4a954978398425471712092ba95b792a7549784a574a542a571a521a5a975a175a1b49574a954978398425471712092ba95b792a7b497549784a542a521a5a975b475b175a175a1947194a954978398425471712092ba92a784a542a521a5a1759175a194a9545471712092ba549721a5a975a1759175a1b071b02150712095b7b17570a250a2a082ba62b762b0522150b7a587a5b2a582a5b26575a265a250a2 box30498_13_gram87_run0_eq (run_from_eq row30498Orientation.signs 32 25 0xb74171b9b7a9ba97b49774a5a975b17591a4a954978398425471712092ba95b792a7549784a574a542a571a521a5a975a175a1b49574a954978398425471712092ba95b792a7b497549784a542a521a5a975b475b175a175a1947194a954978398425471712092ba92a784a542a521a5a175 box30498_13_gram87_run32_eq (box30498_13_gram87_run64_eq))

def box30498_13_gram87 : Tree 12 := .close 89 0xb74171b9b7a9ba97b49774a5a975b17591a4a954978398425471712092ba95b792a7549784a574a542a571a521a5a975a175a1b49574a954978398425471712092ba95b792a7b497549784a542a521a5a975b475b175a175a1947194a954978398425471712092ba92a784a542a521a5a1759175a194a9545471712092ba549721a5a975a1759175a1b071b02150712095b7b17570a250a2a082ba62b762b0522150b7a587a5b2a582a5b26575a265a250a2
private theorem box30498_13_gram87_checked : box30498_13_gram87.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram86_left = true :=
  Tree.checkToFrom_close_eq box30498_13_gram87_run (by decide +kernel)

private def box30498_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram86_right.bind (run row30498Orientation.signs 32 0x94b1b4a1a1b0ba40b497b1759175a1b4b0a49174978398424051b041712092ba95b792a7b497549784a574a542a571a521a5a975a1b4a954978398425471ba60215092ba95b792a7b4975497a97571949574a95497839842504192ba95b792a740a684a542a591759574a954978364a29842547171b0712092ba92a784a574a542a521a5b475b175a9545471a1b071b02150712092ba21a5b0525041a1b0ba60215040a6b175b052504164a0712095b740a664a270a2a0826082b76240512150b7a587a5b2a582a542a5a975b26575a265a254a250a2))).map Grid.toRows)
private def box30498_13_gram88_run0 : Option (Grid 12) := box30498_13_gram88_run0Rows.map Grid.ofRows
private theorem box30498_13_gram88_run0_eq : (box30498_13_gram86_right.bind (run row30498Orientation.signs 32 0x94b1b4a1a1b0ba40b497b1759175a1b4b0a49174978398424051b041712092ba95b792a7b497549784a574a542a571a521a5a975a1b4a954978398425471ba60215092ba95b792a7b4975497a97571949574a95497839842504192ba95b792a740a684a542a591759574a954978364a29842547171b0712092ba92a784a574a542a521a5b475b175a9545471a1b071b02150712092ba21a5b0525041a1b0ba60215040a6b175b052504164a0712095b740a664a270a2a0826082b76240512150b7a587a5b2a582a542a5a975b26575a265a254a250a2)) = box30498_13_gram88_run0 := by decide +kernel

private def box30498_13_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram88_run0.bind (run row30498Orientation.signs 32 0x94b1b4a1a1b0ba40b497b1759175a1b4b0a49174978398424051b041712092ba95b792a7b497549784a574a542a571a521a5a975a1b4a954978398425471ba60215092ba95b792a7b4975497a97571949574a95497839842504192ba95b792a740a684a542a591759574a954978364a29842547171b0712092ba92a784a574a542a521a5b475b175a9545471a1b071b02150712092ba))).map Grid.toRows)
private def box30498_13_gram88_run32 : Option (Grid 12) := box30498_13_gram88_run32Rows.map Grid.ofRows
private theorem box30498_13_gram88_run32_eq : (box30498_13_gram88_run0.bind (run row30498Orientation.signs 32 0x94b1b4a1a1b0ba40b497b1759175a1b4b0a49174978398424051b041712092ba95b792a7b497549784a574a542a571a521a5a975a1b4a954978398425471ba60215092ba95b792a7b4975497a97571949574a95497839842504192ba95b792a740a684a542a591759574a954978364a29842547171b0712092ba92a784a574a542a521a5b475b175a9545471a1b071b02150712092ba)) = box30498_13_gram88_run32 := by decide +kernel

private def box30498_13_gram88_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram88_run32.bind (run row30498Orientation.signs 32 0x94b1b4a1a1b0ba40b497b1759175a1b4b0a49174978398424051b041712092ba95b792a7b497549784a574a542a571a521a5a975a1b4a954978398425471ba60215092ba95b792a7b4975497a97571949574a9549783))).map Grid.toRows)
private def box30498_13_gram88_run64 : Option (Grid 12) := box30498_13_gram88_run64Rows.map Grid.ofRows
private theorem box30498_13_gram88_run64_eq : (box30498_13_gram88_run32.bind (run row30498Orientation.signs 32 0x94b1b4a1a1b0ba40b497b1759175a1b4b0a49174978398424051b041712092ba95b792a7b497549784a574a542a571a521a5a975a1b4a954978398425471ba60215092ba95b792a7b4975497a97571949574a9549783)) = box30498_13_gram88_run64 := by decide +kernel

private def box30498_13_gram88_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram88_run64.bind (run row30498Orientation.signs 11 0x94b1b4a1a1b0ba40b497b1759175a1b4b0a491749783))).map Grid.toRows)
private def box30498_13_gram88_run96 : Option (Grid 12) := box30498_13_gram88_run96Rows.map Grid.ofRows
private theorem box30498_13_gram88_run96_eq : (box30498_13_gram88_run64.bind (run row30498Orientation.signs 11 0x94b1b4a1a1b0ba40b497b1759175a1b4b0a491749783)) = box30498_13_gram88_run96 := by decide +kernel

private theorem box30498_13_gram88_run : box30498_13_gram86_right.bind (run row30498Orientation.signs 107 0x94b1b4a1a1b0ba40b497b1759175a1b4b0a49174978398424051b041712092ba95b792a7b497549784a574a542a571a521a5a975a1b4a954978398425471ba60215092ba95b792a7b4975497a97571949574a95497839842504192ba95b792a740a684a542a591759574a954978364a29842547171b0712092ba92a784a574a542a521a5b475b175a9545471a1b071b02150712092ba21a5b0525041a1b0ba60215040a6b175b052504164a0712095b740a664a270a2a0826082b76240512150b7a587a5b2a582a542a5a975b26575a265a254a250a2) = box30498_13_gram88_run96 :=
  run_from_eq row30498Orientation.signs 32 75 0x94b1b4a1a1b0ba40b497b1759175a1b4b0a49174978398424051b041712092ba95b792a7b497549784a574a542a571a521a5a975a1b4a954978398425471ba60215092ba95b792a7b4975497a97571949574a95497839842504192ba95b792a740a684a542a591759574a954978364a29842547171b0712092ba92a784a574a542a521a5b475b175a9545471a1b071b02150712092ba21a5b0525041a1b0ba60215040a6b175b052504164a0712095b740a664a270a2a0826082b76240512150b7a587a5b2a582a542a5a975b26575a265a254a250a2 box30498_13_gram88_run0_eq (run_from_eq row30498Orientation.signs 32 43 0x94b1b4a1a1b0ba40b497b1759175a1b4b0a49174978398424051b041712092ba95b792a7b497549784a574a542a571a521a5a975a1b4a954978398425471ba60215092ba95b792a7b4975497a97571949574a95497839842504192ba95b792a740a684a542a591759574a954978364a29842547171b0712092ba92a784a574a542a521a5b475b175a9545471a1b071b02150712092ba box30498_13_gram88_run32_eq (run_from_eq row30498Orientation.signs 32 11 0x94b1b4a1a1b0ba40b497b1759175a1b4b0a49174978398424051b041712092ba95b792a7b497549784a574a542a571a521a5a975a1b4a954978398425471ba60215092ba95b792a7b4975497a97571949574a9549783 box30498_13_gram88_run64_eq (box30498_13_gram88_run96_eq)))

def box30498_13_gram88 : Tree 12 := .close 107 0x94b1b4a1a1b0ba40b497b1759175a1b4b0a49174978398424051b041712092ba95b792a7b497549784a574a542a571a521a5a975a1b4a954978398425471ba60215092ba95b792a7b4975497a97571949574a95497839842504192ba95b792a740a684a542a591759574a954978364a29842547171b0712092ba92a784a574a542a521a5b475b175a9545471a1b071b02150712092ba21a5b0525041a1b0ba60215040a6b175b052504164a0712095b740a664a270a2a0826082b76240512150b7a587a5b2a582a542a5a975b26575a265a254a250a2
private theorem box30498_13_gram88_checked : box30498_13_gram88.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram86_right = true :=
  Tree.checkToFrom_close_eq box30498_13_gram88_run (by decide +kernel)

def box30498_13_gram86 : Tree 12 := .split 18 0x712042a66475a0826072547171502150712050a882a576a275a265a270a250a2a082a072 5 10 (92701416447981) box30498_13_gram87 box30498_13_gram88
private theorem box30498_13_gram86_checked : box30498_13_gram86.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram85_left = true :=
  Tree.checkToFrom_split_eq box30498_13_gram86_run box30498_13_gram86_left_eq box30498_13_gram86_right_eq box30498_13_gram87_checked box30498_13_gram88_checked

private def box30498_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram85_right.bind (run row30498Orientation.signs 9 0x5471712070a2a082215042a676a250a2a072))).map Grid.toRows)
private def box30498_13_gram89_run0 : Option (Grid 12) := box30498_13_gram89_run0Rows.map Grid.ofRows
private theorem box30498_13_gram89_run0_eq : (box30498_13_gram85_right.bind (run row30498Orientation.signs 9 0x5471712070a2a082215042a676a250a2a072)) = box30498_13_gram89_run0 := by decide +kernel

private theorem box30498_13_gram89_run : box30498_13_gram85_right.bind (run row30498Orientation.signs 9 0x5471712070a2a082215042a676a250a2a072) = box30498_13_gram89_run0 :=
  box30498_13_gram89_run0_eq

private def box30498_13_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram89_run0 0 0 5 10 (92701416447981) false).map Grid.toRows)
private def box30498_13_gram89_left : Option (Grid 12) := box30498_13_gram89_leftRows.map Grid.ofRows
private theorem box30498_13_gram89_left_eq : splitChild? row30498Orientation.signs box30498_13_gram89_run0 0 0 5 10 (92701416447981) false = box30498_13_gram89_left := by decide +kernel

private def box30498_13_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram89_run0 0 0 5 10 (92701416447981) true).map Grid.toRows)
private def box30498_13_gram89_right : Option (Grid 12) := box30498_13_gram89_rightRows.map Grid.ofRows
private theorem box30498_13_gram89_right_eq : splitChild? row30498Orientation.signs box30498_13_gram89_run0 0 0 5 10 (92701416447981) true = box30498_13_gram89_right := by decide +kernel

private def box30498_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram89_left.bind (run row30498Orientation.signs 32 0x42a521a5a1755471712021a5a175a194712021a5a1759175712021a5a175712021a5a175a194712021a5a1759175712021a5a175712021a5a175712021a5a175a1b071205497a9756475215095b770a250a2a082b762b052b7a582a5b26575a265a2))).map Grid.toRows)
private def box30498_13_gram90_run0 : Option (Grid 12) := box30498_13_gram90_run0Rows.map Grid.ofRows
private theorem box30498_13_gram90_run0_eq : (box30498_13_gram89_left.bind (run row30498Orientation.signs 32 0x42a521a5a1755471712021a5a175a194712021a5a1759175712021a5a175712021a5a175a194712021a5a1759175712021a5a175712021a5a175712021a5a175a1b071205497a9756475215095b770a250a2a082b762b052b7a582a5b26575a265a2)) = box30498_13_gram90_run0 := by decide +kernel

private def box30498_13_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram90_run0.bind (run row30498Orientation.signs 17 0x42a521a5a1755471712021a5a175a194712021a5a1759175712021a5a175712021a5))).map Grid.toRows)
private def box30498_13_gram90_run32 : Option (Grid 12) := box30498_13_gram90_run32Rows.map Grid.ofRows
private theorem box30498_13_gram90_run32_eq : (box30498_13_gram90_run0.bind (run row30498Orientation.signs 17 0x42a521a5a1755471712021a5a175a194712021a5a1759175712021a5a175712021a5)) = box30498_13_gram90_run32 := by decide +kernel

private theorem box30498_13_gram90_run : box30498_13_gram89_left.bind (run row30498Orientation.signs 49 0x42a521a5a1755471712021a5a175a194712021a5a1759175712021a5a175712021a5a175a194712021a5a1759175712021a5a175712021a5a175712021a5a175a1b071205497a9756475215095b770a250a2a082b762b052b7a582a5b26575a265a2) = box30498_13_gram90_run32 :=
  run_from_eq row30498Orientation.signs 32 17 0x42a521a5a1755471712021a5a175a194712021a5a1759175712021a5a175712021a5a175a194712021a5a1759175712021a5a175712021a5a175712021a5a175a1b071205497a9756475215095b770a250a2a082b762b052b7a582a5b26575a265a2 box30498_13_gram90_run0_eq (box30498_13_gram90_run32_eq)

private def box30498_13_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram90_run32 0 0 2 10 (-85122470935312) false).map Grid.toRows)
private def box30498_13_gram90_left : Option (Grid 12) := box30498_13_gram90_leftRows.map Grid.ofRows
private theorem box30498_13_gram90_left_eq : splitChild? row30498Orientation.signs box30498_13_gram90_run32 0 0 2 10 (-85122470935312) false = box30498_13_gram90_left := by decide +kernel

private def box30498_13_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram90_run32 0 0 2 10 (-85122470935312) true).map Grid.toRows)
private def box30498_13_gram90_right : Option (Grid 12) := box30498_13_gram90_rightRows.map Grid.ofRows
private theorem box30498_13_gram90_right_eq : splitChild? row30498Orientation.signs box30498_13_gram90_run32 0 0 2 10 (-85122470935312) true = box30498_13_gram90_right := by decide +kernel

private def box30498_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram90_left.bind (run row30498Orientation.signs 32 0xa04242514051218042ba54b7b49774a581a521a5a1b49783807387a2b76298425471712092ba54b7b49792b642a698a584a574a582a542a521a5ba75a9759675b475b175a175b765b265a95476a275a265a270a250a2a082a072))).map Grid.toRows)
private def box30498_13_gram91_run0 : Option (Grid 12) := box30498_13_gram91_run0Rows.map Grid.ofRows
private theorem box30498_13_gram91_run0_eq : (box30498_13_gram90_left.bind (run row30498Orientation.signs 32 0xa04242514051218042ba54b7b49774a581a521a5a1b49783807387a2b76298425471712092ba54b7b49792b642a698a584a574a582a542a521a5ba75a9759675b475b175a175b765b265a95476a275a265a270a250a2a082a072)) = box30498_13_gram91_run0 := by decide +kernel

private def box30498_13_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram91_run0.bind (run row30498Orientation.signs 13 0xa04242514051218042ba54b7b49774a581a521a5a1b497838073))).map Grid.toRows)
private def box30498_13_gram91_run32 : Option (Grid 12) := box30498_13_gram91_run32Rows.map Grid.ofRows
private theorem box30498_13_gram91_run32_eq : (box30498_13_gram91_run0.bind (run row30498Orientation.signs 13 0xa04242514051218042ba54b7b49774a581a521a5a1b497838073)) = box30498_13_gram91_run32 := by decide +kernel

private theorem box30498_13_gram91_run : box30498_13_gram90_left.bind (run row30498Orientation.signs 45 0xa04242514051218042ba54b7b49774a581a521a5a1b49783807387a2b76298425471712092ba54b7b49792b642a698a584a574a582a542a521a5ba75a9759675b475b175a175b765b265a95476a275a265a270a250a2a082a072) = box30498_13_gram91_run32 :=
  run_from_eq row30498Orientation.signs 32 13 0xa04242514051218042ba54b7b49774a581a521a5a1b49783807387a2b76298425471712092ba54b7b49792b642a698a584a574a582a542a521a5ba75a9759675b475b175a175b765b265a95476a275a265a270a250a2a082a072 box30498_13_gram91_run0_eq (box30498_13_gram91_run32_eq)

def box30498_13_gram91 : Tree 12 := .close 45 0xa04242514051218042ba54b7b49774a581a521a5a1b49783807387a2b76298425471712092ba54b7b49792b642a698a584a574a582a542a521a5ba75a9759675b475b175a175b765b265a95476a275a265a270a250a2a082a072
private theorem box30498_13_gram91_checked : box30498_13_gram91.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram90_left = true :=
  Tree.checkToFrom_close_eq box30498_13_gram91_run (by decide +kernel)

private def box30498_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram90_right.bind (run row30498Orientation.signs 32 0x9784987497549783748398738473874398a297a284a2a942547142512180712092ba42ba43b995b754b7b3a792a7b49774a581a571a521a5a975b475b375a375a175a1b4a95497838073985387a2ba62b76298425471712092ba53a895b754b7b497a38792b642a687a574a582a542a521a5ba759675b475b175a175b765b265a95487a276a275a265a284a270a254717120))).map Grid.toRows)
private def box30498_13_gram92_run0 : Option (Grid 12) := box30498_13_gram92_run0Rows.map Grid.ofRows
private theorem box30498_13_gram92_run0_eq : (box30498_13_gram90_right.bind (run row30498Orientation.signs 32 0x9784987497549783748398738473874398a297a284a2a942547142512180712092ba42ba43b995b754b7b3a792a7b49774a581a571a521a5a975b475b375a375a175a1b4a95497838073985387a2ba62b76298425471712092ba53a895b754b7b497a38792b642a687a574a582a542a521a5ba759675b475b175a175b765b265a95487a276a275a265a284a270a254717120)) = box30498_13_gram92_run0 := by decide +kernel

private def box30498_13_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram92_run0.bind (run row30498Orientation.signs 32 0x9784987497549783748398738473874398a297a284a2a942547142512180712092ba42ba43b995b754b7b3a792a7b49774a581a571a521a5a975b475b375a375a175a1b4a95497838073985387a2ba62b762))).map Grid.toRows)
private def box30498_13_gram92_run32 : Option (Grid 12) := box30498_13_gram92_run32Rows.map Grid.ofRows
private theorem box30498_13_gram92_run32_eq : (box30498_13_gram92_run0.bind (run row30498Orientation.signs 32 0x9784987497549783748398738473874398a297a284a2a942547142512180712092ba42ba43b995b754b7b3a792a7b49774a581a571a521a5a975b475b375a375a175a1b4a95497838073985387a2ba62b762)) = box30498_13_gram92_run32 := by decide +kernel

private def box30498_13_gram92_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram92_run32.bind (run row30498Orientation.signs 9 0x9784987497549783748398738473874398a2))).map Grid.toRows)
private def box30498_13_gram92_run64 : Option (Grid 12) := box30498_13_gram92_run64Rows.map Grid.ofRows
private theorem box30498_13_gram92_run64_eq : (box30498_13_gram92_run32.bind (run row30498Orientation.signs 9 0x9784987497549783748398738473874398a2)) = box30498_13_gram92_run64 := by decide +kernel

private theorem box30498_13_gram92_run : box30498_13_gram90_right.bind (run row30498Orientation.signs 73 0x9784987497549783748398738473874398a297a284a2a942547142512180712092ba42ba43b995b754b7b3a792a7b49774a581a571a521a5a975b475b375a375a175a1b4a95497838073985387a2ba62b76298425471712092ba53a895b754b7b497a38792b642a687a574a582a542a521a5ba759675b475b175a175b765b265a95487a276a275a265a284a270a254717120) = box30498_13_gram92_run64 :=
  run_from_eq row30498Orientation.signs 32 41 0x9784987497549783748398738473874398a297a284a2a942547142512180712092ba42ba43b995b754b7b3a792a7b49774a581a571a521a5a975b475b375a375a175a1b4a95497838073985387a2ba62b76298425471712092ba53a895b754b7b497a38792b642a687a574a582a542a521a5ba759675b475b175a175b765b265a95487a276a275a265a284a270a254717120 box30498_13_gram92_run0_eq (run_from_eq row30498Orientation.signs 32 9 0x9784987497549783748398738473874398a297a284a2a942547142512180712092ba42ba43b995b754b7b3a792a7b49774a581a571a521a5a975b475b375a375a175a1b4a95497838073985387a2ba62b762 box30498_13_gram92_run32_eq (box30498_13_gram92_run64_eq))

def box30498_13_gram92 : Tree 12 := .close 73 0x9784987497549783748398738473874398a297a284a2a942547142512180712092ba42ba43b995b754b7b3a792a7b49774a581a571a521a5a975b475b375a375a175a1b4a95497838073985387a2ba62b76298425471712092ba53a895b754b7b497a38792b642a687a574a582a542a521a5ba759675b475b175a175b765b265a95487a276a275a265a284a270a254717120
private theorem box30498_13_gram92_checked : box30498_13_gram92.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram90_right = true :=
  Tree.checkToFrom_close_eq box30498_13_gram92_run (by decide +kernel)

def box30498_13_gram90 : Tree 12 := .split 49 0x42a521a5a1755471712021a5a175a194712021a5a1759175712021a5a175712021a5a175a194712021a5a1759175712021a5a175712021a5a175712021a5a175a1b071205497a9756475215095b770a250a2a082b762b052b7a582a5b26575a265a2 2 10 (-85122470935312) box30498_13_gram91 box30498_13_gram92
private theorem box30498_13_gram90_checked : box30498_13_gram90.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram89_left = true :=
  Tree.checkToFrom_split_eq box30498_13_gram90_run box30498_13_gram90_left_eq box30498_13_gram90_right_eq box30498_13_gram91_checked box30498_13_gram92_checked

private def box30498_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram89_right.bind (run row30498Orientation.signs 12 0xa1b02150b0a270a250a2a082ba6282a5a9756475b26565a2))).map Grid.toRows)
private def box30498_13_gram93_run0 : Option (Grid 12) := box30498_13_gram93_run0Rows.map Grid.ofRows
private theorem box30498_13_gram93_run0_eq : (box30498_13_gram89_right.bind (run row30498Orientation.signs 12 0xa1b02150b0a270a250a2a082ba6282a5a9756475b26565a2)) = box30498_13_gram93_run0 := by decide +kernel

private theorem box30498_13_gram93_run : box30498_13_gram89_right.bind (run row30498Orientation.signs 12 0xa1b02150b0a270a250a2a082ba6282a5a9756475b26565a2) = box30498_13_gram93_run0 :=
  box30498_13_gram93_run0_eq

private def box30498_13_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram93_run0 0 0 2 10 (-85122470935312) false).map Grid.toRows)
private def box30498_13_gram93_left : Option (Grid 12) := box30498_13_gram93_leftRows.map Grid.ofRows
private theorem box30498_13_gram93_left_eq : splitChild? row30498Orientation.signs box30498_13_gram93_run0 0 0 2 10 (-85122470935312) false = box30498_13_gram93_left := by decide +kernel

private def box30498_13_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram93_run0 0 0 2 10 (-85122470935312) true).map Grid.toRows)
private def box30498_13_gram93_right : Option (Grid 12) := box30498_13_gram93_rightRows.map Grid.ofRows
private theorem box30498_13_gram93_right_eq : splitChild? row30498Orientation.signs box30498_13_gram93_run0 0 0 2 10 (-85122470935312) true = box30498_13_gram93_right := by decide +kernel

private def box30498_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram93_left.bind (run row30498Orientation.signs 32 0xb79595749783748384a298425471712092ba43b995b7b3a792a797a584a574a542a571a521a5a975b475a375a175a194a95497839842547171b0712092ba53a85497a38792b698a584a542a521a5a97596759175a95487a254a2b0a270a2a082ba625471a1b071b02150712095b742a682a521a5b175a175b765b265807387a276a275a265a2b0a270a250a2a082a072ba627120))).map Grid.toRows)
private def box30498_13_gram94_run0 : Option (Grid 12) := box30498_13_gram94_run0Rows.map Grid.ofRows
private theorem box30498_13_gram94_run0_eq : (box30498_13_gram93_left.bind (run row30498Orientation.signs 32 0xb79595749783748384a298425471712092ba43b995b7b3a792a797a584a574a542a571a521a5a975b475a375a175a194a95497839842547171b0712092ba53a85497a38792b698a584a542a521a5a97596759175a95487a254a2b0a270a2a082ba625471a1b071b02150712095b742a682a521a5b175a175b765b265807387a276a275a265a2b0a270a250a2a082a072ba627120)) = box30498_13_gram94_run0 := by decide +kernel

private def box30498_13_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram94_run0.bind (run row30498Orientation.signs 32 0xb79595749783748384a298425471712092ba43b995b7b3a792a797a584a574a542a571a521a5a975b475a375a175a194a95497839842547171b0712092ba53a85497a38792b698a584a542a521a5a97596759175))).map Grid.toRows)
private def box30498_13_gram94_run32 : Option (Grid 12) := box30498_13_gram94_run32Rows.map Grid.ofRows
private theorem box30498_13_gram94_run32_eq : (box30498_13_gram94_run0.bind (run row30498Orientation.signs 32 0xb79595749783748384a298425471712092ba43b995b7b3a792a797a584a574a542a571a521a5a975b475a375a175a194a95497839842547171b0712092ba53a85497a38792b698a584a542a521a5a97596759175)) = box30498_13_gram94_run32 := by decide +kernel

private def box30498_13_gram94_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram94_run32.bind (run row30498Orientation.signs 10 0xb79595749783748384a298425471712092ba43b9))).map Grid.toRows)
private def box30498_13_gram94_run64 : Option (Grid 12) := box30498_13_gram94_run64Rows.map Grid.ofRows
private theorem box30498_13_gram94_run64_eq : (box30498_13_gram94_run32.bind (run row30498Orientation.signs 10 0xb79595749783748384a298425471712092ba43b9)) = box30498_13_gram94_run64 := by decide +kernel

private theorem box30498_13_gram94_run : box30498_13_gram93_left.bind (run row30498Orientation.signs 74 0xb79595749783748384a298425471712092ba43b995b7b3a792a797a584a574a542a571a521a5a975b475a375a175a194a95497839842547171b0712092ba53a85497a38792b698a584a542a521a5a97596759175a95487a254a2b0a270a2a082ba625471a1b071b02150712095b742a682a521a5b175a175b765b265807387a276a275a265a2b0a270a250a2a082a072ba627120) = box30498_13_gram94_run64 :=
  run_from_eq row30498Orientation.signs 32 42 0xb79595749783748384a298425471712092ba43b995b7b3a792a797a584a574a542a571a521a5a975b475a375a175a194a95497839842547171b0712092ba53a85497a38792b698a584a542a521a5a97596759175a95487a254a2b0a270a2a082ba625471a1b071b02150712095b742a682a521a5b175a175b765b265807387a276a275a265a2b0a270a250a2a082a072ba627120 box30498_13_gram94_run0_eq (run_from_eq row30498Orientation.signs 32 10 0xb79595749783748384a298425471712092ba43b995b7b3a792a797a584a574a542a571a521a5a975b475a375a175a194a95497839842547171b0712092ba53a85497a38792b698a584a542a521a5a97596759175 box30498_13_gram94_run32_eq (box30498_13_gram94_run64_eq))

def box30498_13_gram94 : Tree 12 := .close 74 0xb79595749783748384a298425471712092ba43b995b7b3a792a797a584a574a542a571a521a5a975b475a375a175a194a95497839842547171b0712092ba53a85497a38792b698a584a542a521a5a97596759175a95487a254a2b0a270a2a082ba625471a1b071b02150712095b742a682a521a5b175a175b765b265807387a276a275a265a2b0a270a250a2a082a072ba627120
private theorem box30498_13_gram94_checked : box30498_13_gram94.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram93_left = true :=
  Tree.checkToFrom_close_eq box30498_13_gram94_run (by decide +kernel)

private def box30498_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram93_right.bind (run row30498Orientation.signs 32 0x504140ba54b7ba97b497a9549783b0a2a082984254714051712092ba92a7549784a574a592a542a571a521a5b475a175a194a95454717120549721a5a975917580732150712095b742a687a582a5a175b765b26576a275a265a270a250a2a072))).map Grid.toRows)
private def box30498_13_gram95_run0 : Option (Grid 12) := box30498_13_gram95_run0Rows.map Grid.ofRows
private theorem box30498_13_gram95_run0_eq : (box30498_13_gram93_right.bind (run row30498Orientation.signs 32 0x504140ba54b7ba97b497a9549783b0a2a082984254714051712092ba92a7549784a574a592a542a571a521a5b475a175a194a95454717120549721a5a975917580732150712095b742a687a582a5a175b765b26576a275a265a270a250a2a072)) = box30498_13_gram95_run0 := by decide +kernel

private def box30498_13_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram95_run0.bind (run row30498Orientation.signs 16 0x504140ba54b7ba97b497a9549783b0a2a082984254714051712092ba92a75497))).map Grid.toRows)
private def box30498_13_gram95_run32 : Option (Grid 12) := box30498_13_gram95_run32Rows.map Grid.ofRows
private theorem box30498_13_gram95_run32_eq : (box30498_13_gram95_run0.bind (run row30498Orientation.signs 16 0x504140ba54b7ba97b497a9549783b0a2a082984254714051712092ba92a75497)) = box30498_13_gram95_run32 := by decide +kernel

private theorem box30498_13_gram95_run : box30498_13_gram93_right.bind (run row30498Orientation.signs 48 0x504140ba54b7ba97b497a9549783b0a2a082984254714051712092ba92a7549784a574a592a542a571a521a5b475a175a194a95454717120549721a5a975917580732150712095b742a687a582a5a175b765b26576a275a265a270a250a2a072) = box30498_13_gram95_run32 :=
  run_from_eq row30498Orientation.signs 32 16 0x504140ba54b7ba97b497a9549783b0a2a082984254714051712092ba92a7549784a574a592a542a571a521a5b475a175a194a95454717120549721a5a975917580732150712095b742a687a582a5a175b765b26576a275a265a270a250a2a072 box30498_13_gram95_run0_eq (box30498_13_gram95_run32_eq)

def box30498_13_gram95 : Tree 12 := .close 48 0x504140ba54b7ba97b497a9549783b0a2a082984254714051712092ba92a7549784a574a592a542a571a521a5b475a175a194a95454717120549721a5a975917580732150712095b742a687a582a5a175b765b26576a275a265a270a250a2a072
private theorem box30498_13_gram95_checked : box30498_13_gram95.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram93_right = true :=
  Tree.checkToFrom_close_eq box30498_13_gram95_run (by decide +kernel)

def box30498_13_gram93 : Tree 12 := .split 12 0xa1b02150b0a270a250a2a082ba6282a5a9756475b26565a2 2 10 (-85122470935312) box30498_13_gram94 box30498_13_gram95
private theorem box30498_13_gram93_checked : box30498_13_gram93.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram89_right = true :=
  Tree.checkToFrom_split_eq box30498_13_gram93_run box30498_13_gram93_left_eq box30498_13_gram93_right_eq box30498_13_gram94_checked box30498_13_gram95_checked

def box30498_13_gram89 : Tree 12 := .split 9 0x5471712070a2a082215042a676a250a2a072 5 10 (92701416447981) box30498_13_gram90 box30498_13_gram93
private theorem box30498_13_gram89_checked : box30498_13_gram89.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram85_right = true :=
  Tree.checkToFrom_split_eq box30498_13_gram89_run box30498_13_gram89_left_eq box30498_13_gram89_right_eq box30498_13_gram90_checked box30498_13_gram93_checked

def box30498_13_gram85 : Tree 12 := .split 4 0x215050a865a775a2 2 10 (-87857717546406) box30498_13_gram86 box30498_13_gram89
theorem box30498_13_gram85_checked : box30498_13_gram85.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram77_right = true :=
  Tree.checkToFrom_split_eq box30498_13_gram85_run box30498_13_gram85_left_eq box30498_13_gram85_right_eq box30498_13_gram86_checked box30498_13_gram89_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
