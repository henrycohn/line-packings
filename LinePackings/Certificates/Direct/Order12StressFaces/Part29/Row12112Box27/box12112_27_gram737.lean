module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

/-! # Gram checks for row 12112 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_27_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram736_left.bind (run row12112Orientation.signs 5 0x50635162653261326032))).map Grid.toRows)
private def box12112_27_gram737_run0 : Option (Grid 12) := box12112_27_gram737_run0Rows.map Grid.ofRows
private theorem box12112_27_gram737_run0_eq : (box12112_27_gram736_left.bind (run row12112Orientation.signs 5 0x50635162653261326032)) = box12112_27_gram737_run0 := by decide +kernel

private theorem box12112_27_gram737_run : box12112_27_gram736_left.bind (run row12112Orientation.signs 5 0x50635162653261326032) = box12112_27_gram737_run0 :=
  box12112_27_gram737_run0_eq

private def box12112_27_gram737_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram737_run0 0 0 2 8 (-141186272924060) false).map Grid.toRows)
private def box12112_27_gram737_left : Option (Grid 12) := box12112_27_gram737_leftRows.map Grid.ofRows
private theorem box12112_27_gram737_left_eq : splitChild? row12112Orientation.signs box12112_27_gram737_run0 0 0 2 8 (-141186272924060) false = box12112_27_gram737_left := by decide +kernel

private def box12112_27_gram737_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram737_run0 0 0 2 8 (-141186272924060) true).map Grid.toRows)
private def box12112_27_gram737_right : Option (Grid 12) := box12112_27_gram737_rightRows.map Grid.ofRows
private theorem box12112_27_gram737_right_eq : splitChild? row12112Orientation.signs box12112_27_gram737_run0 0 0 2 8 (-141186272924060) true = box12112_27_gram737_right := by decide +kernel

private def box12112_27_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram737_left.bind (run row12112Orientation.signs 1 0xb162))).map Grid.toRows)
private def box12112_27_gram738_run0 : Option (Grid 12) := box12112_27_gram738_run0Rows.map Grid.ofRows
private theorem box12112_27_gram738_run0_eq : (box12112_27_gram737_left.bind (run row12112Orientation.signs 1 0xb162)) = box12112_27_gram738_run0 := by decide +kernel

private theorem box12112_27_gram738_run : box12112_27_gram737_left.bind (run row12112Orientation.signs 1 0xb162) = box12112_27_gram738_run0 :=
  box12112_27_gram738_run0_eq

private def box12112_27_gram738_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram738_run0 0 0 2 3 (65374326170382) false).map Grid.toRows)
private def box12112_27_gram738_left : Option (Grid 12) := box12112_27_gram738_leftRows.map Grid.ofRows
private theorem box12112_27_gram738_left_eq : splitChild? row12112Orientation.signs box12112_27_gram738_run0 0 0 2 3 (65374326170382) false = box12112_27_gram738_left := by decide +kernel

private def box12112_27_gram738_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram738_run0 0 0 2 3 (65374326170382) true).map Grid.toRows)
private def box12112_27_gram738_right : Option (Grid 12) := box12112_27_gram738_rightRows.map Grid.ofRows
private theorem box12112_27_gram738_right_eq : splitChild? row12112Orientation.signs box12112_27_gram738_run0 0 0 2 3 (65374326170382) true = box12112_27_gram738_right := by decide +kernel

private def box12112_27_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram738_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b37290714031b263b3727032439172859183b263b3729362927175217285b2637521b38772859183b873b372936292717521b38772837183b263906281528052b832863281325132503292712130))).map Grid.toRows)
private def box12112_27_gram739_run0 : Option (Grid 12) := box12112_27_gram739_run0Rows.map Grid.ofRows
private theorem box12112_27_gram739_run0_eq : (box12112_27_gram738_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b37290714031b263b3727032439172859183b263b3729362927175217285b2637521b38772859183b873b372936292717521b38772837183b263906281528052b832863281325132503292712130)) = box12112_27_gram739_run0 := by decide +kernel

private def box12112_27_gram739_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram739_run0.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b37290714031b263b37270324391))).map Grid.toRows)
private def box12112_27_gram739_run32 : Option (Grid 12) := box12112_27_gram739_run32Rows.map Grid.ofRows
private theorem box12112_27_gram739_run32_eq : (box12112_27_gram739_run0.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b37290714031b263b37270324391)) = box12112_27_gram739_run32 := by decide +kernel

private theorem box12112_27_gram739_run : box12112_27_gram738_left.bind (run row12112Orientation.signs 53 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b37290714031b263b3727032439172859183b263b3729362927175217285b2637521b38772859183b873b372936292717521b38772837183b263906281528052b832863281325132503292712130) = box12112_27_gram739_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b37290714031b263b3727032439172859183b263b3729362927175217285b2637521b38772859183b873b372936292717521b38772837183b263906281528052b832863281325132503292712130 box12112_27_gram739_run0_eq (box12112_27_gram739_run32_eq)

private def box12112_27_gram739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram739_run32 0 0 3 6 (32307654408944) false).map Grid.toRows)
private def box12112_27_gram739_left : Option (Grid 12) := box12112_27_gram739_leftRows.map Grid.ofRows
private theorem box12112_27_gram739_left_eq : splitChild? row12112Orientation.signs box12112_27_gram739_run32 0 0 3 6 (32307654408944) false = box12112_27_gram739_left := by decide +kernel

private def box12112_27_gram739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram739_run32 0 0 3 6 (32307654408944) true).map Grid.toRows)
private def box12112_27_gram739_right : Option (Grid 12) := box12112_27_gram739_rightRows.map Grid.ofRows
private theorem box12112_27_gram739_right_eq : splitChild? row12112Orientation.signs box12112_27_gram739_run32 0 0 3 6 (32307654408944) true = box12112_27_gram739_right := by decide +kernel

private def box12112_27_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram739_left.bind (run row12112Orientation.signs 32 0xb172b142b43243817281428184618231429681969286619464818690849064809086918393629062849190718690928691838673b17293629062863261326032))).map Grid.toRows)
private def box12112_27_gram740_run0 : Option (Grid 12) := box12112_27_gram740_run0Rows.map Grid.ofRows
private theorem box12112_27_gram740_run0_eq : (box12112_27_gram739_left.bind (run row12112Orientation.signs 32 0xb172b142b43243817281428184618231429681969286619464818690849064809086918393629062849190718690928691838673b17293629062863261326032)) = box12112_27_gram740_run0 := by decide +kernel

private theorem box12112_27_gram740_run : box12112_27_gram739_left.bind (run row12112Orientation.signs 32 0xb172b142b43243817281428184618231429681969286619464818690849064809086918393629062849190718690928691838673b17293629062863261326032) = box12112_27_gram740_run0 :=
  box12112_27_gram740_run0_eq

def box12112_27_gram740 : Tree 12 := .close 32 0xb172b142b43243817281428184618231429681969286619464818690849064809086918393629062849190718690928691838673b17293629062863261326032
private theorem box12112_27_gram740_checked : box12112_27_gram740.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram739_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram740_run (by decide +kernel)

private def box12112_27_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram739_right.bind (run row12112Orientation.signs 32 0xb43242b1b461426164514251b241b421432154bab1946194b26342636453b972b372b432b13242514321b98054ba4296b563b263b063b372b432b0324391907164514251643054ba9183b563b263b3729362b432439192719183b263b37293629271928691838673b2637063b37293627632653261326032))).map Grid.toRows)
private def box12112_27_gram741_run0 : Option (Grid 12) := box12112_27_gram741_run0Rows.map Grid.ofRows
private theorem box12112_27_gram741_run0_eq : (box12112_27_gram739_right.bind (run row12112Orientation.signs 32 0xb43242b1b461426164514251b241b421432154bab1946194b26342636453b972b372b432b13242514321b98054ba4296b563b263b063b372b432b0324391907164514251643054ba9183b563b263b3729362b432439192719183b263b37293629271928691838673b2637063b37293627632653261326032)) = box12112_27_gram741_run0 := by decide +kernel

private def box12112_27_gram741_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram741_run0.bind (run row12112Orientation.signs 28 0xb43242b1b461426164514251b241b421432154bab1946194b26342636453b972b372b432b13242514321b98054ba4296b563b263b063b372))).map Grid.toRows)
private def box12112_27_gram741_run32 : Option (Grid 12) := box12112_27_gram741_run32Rows.map Grid.ofRows
private theorem box12112_27_gram741_run32_eq : (box12112_27_gram741_run0.bind (run row12112Orientation.signs 28 0xb43242b1b461426164514251b241b421432154bab1946194b26342636453b972b372b432b13242514321b98054ba4296b563b263b063b372)) = box12112_27_gram741_run32 := by decide +kernel

private theorem box12112_27_gram741_run : box12112_27_gram739_right.bind (run row12112Orientation.signs 60 0xb43242b1b461426164514251b241b421432154bab1946194b26342636453b972b372b432b13242514321b98054ba4296b563b263b063b372b432b0324391907164514251643054ba9183b563b263b3729362b432439192719183b263b37293629271928691838673b2637063b37293627632653261326032) = box12112_27_gram741_run32 :=
  run_from_eq row12112Orientation.signs 32 28 0xb43242b1b461426164514251b241b421432154bab1946194b26342636453b972b372b432b13242514321b98054ba4296b563b263b063b372b432b0324391907164514251643054ba9183b563b263b3729362b432439192719183b263b37293629271928691838673b2637063b37293627632653261326032 box12112_27_gram741_run0_eq (box12112_27_gram741_run32_eq)

def box12112_27_gram741 : Tree 12 := .close 60 0xb43242b1b461426164514251b241b421432154bab1946194b26342636453b972b372b432b13242514321b98054ba4296b563b263b063b372b432b0324391907164514251643054ba9183b563b263b3729362b432439192719183b263b37293629271928691838673b2637063b37293627632653261326032
private theorem box12112_27_gram741_checked : box12112_27_gram741.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram739_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram741_run (by decide +kernel)

def box12112_27_gram739 : Tree 12 := .split 53 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b37290714031b263b3727032439172859183b263b3729362927175217285b2637521b38772859183b873b372936292717521b38772837183b263906281528052b832863281325132503292712130 3 6 (32307654408944) box12112_27_gram740 box12112_27_gram741
private theorem box12112_27_gram739_checked : box12112_27_gram739.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram738_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram739_run box12112_27_gram739_left_eq box12112_27_gram739_right_eq box12112_27_gram740_checked box12112_27_gram741_checked

private def box12112_27_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram738_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram742_run0 : Option (Grid 12) := box12112_27_gram742_run0Rows.map Grid.ofRows
private theorem box12112_27_gram742_run0_eq : (box12112_27_gram738_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram742_run0 := by decide +kernel

private theorem box12112_27_gram742_run : box12112_27_gram738_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram742_run0 :=
  box12112_27_gram742_run0_eq

def box12112_27_gram742 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram742_checked : box12112_27_gram742.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram738_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram742_run (by decide +kernel)

def box12112_27_gram738 : Tree 12 := .split 1 0xb162 2 3 (65374326170382) box12112_27_gram739 box12112_27_gram742
private theorem box12112_27_gram738_checked : box12112_27_gram738.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram737_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram738_run box12112_27_gram738_left_eq box12112_27_gram738_right_eq box12112_27_gram739_checked box12112_27_gram742_checked

private theorem box12112_27_gram743_run : box12112_27_gram737_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram737_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram737_right

private def box12112_27_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram737_right 0 0 2 3 (65374326170382) false).map Grid.toRows)
private def box12112_27_gram743_left : Option (Grid 12) := box12112_27_gram743_leftRows.map Grid.ofRows
private theorem box12112_27_gram743_left_eq : splitChild? row12112Orientation.signs box12112_27_gram737_right 0 0 2 3 (65374326170382) false = box12112_27_gram743_left := by decide +kernel

private def box12112_27_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram737_right 0 0 2 3 (65374326170382) true).map Grid.toRows)
private def box12112_27_gram743_right : Option (Grid 12) := box12112_27_gram743_rightRows.map Grid.ofRows
private theorem box12112_27_gram743_right_eq : splitChild? row12112Orientation.signs box12112_27_gram737_right 0 0 2 3 (65374326170382) true = box12112_27_gram743_right := by decide +kernel

private def box12112_27_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram743_left.bind (run row12112Orientation.signs 10 0x7285752172857521728575217283b16251322130))).map Grid.toRows)
private def box12112_27_gram744_run0 : Option (Grid 12) := box12112_27_gram744_run0Rows.map Grid.ofRows
private theorem box12112_27_gram744_run0_eq : (box12112_27_gram743_left.bind (run row12112Orientation.signs 10 0x7285752172857521728575217283b16251322130)) = box12112_27_gram744_run0 := by decide +kernel

private theorem box12112_27_gram744_run : box12112_27_gram743_left.bind (run row12112Orientation.signs 10 0x7285752172857521728575217283b16251322130) = box12112_27_gram744_run0 :=
  box12112_27_gram744_run0_eq

private def box12112_27_gram744_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram744_run0 0 0 3 6 (32307654408944) false).map Grid.toRows)
private def box12112_27_gram744_left : Option (Grid 12) := box12112_27_gram744_leftRows.map Grid.ofRows
private theorem box12112_27_gram744_left_eq : splitChild? row12112Orientation.signs box12112_27_gram744_run0 0 0 3 6 (32307654408944) false = box12112_27_gram744_left := by decide +kernel

private def box12112_27_gram744_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram744_run0 0 0 3 6 (32307654408944) true).map Grid.toRows)
private def box12112_27_gram744_right : Option (Grid 12) := box12112_27_gram744_rightRows.map Grid.ofRows
private theorem box12112_27_gram744_right_eq : splitChild? row12112Orientation.signs box12112_27_gram744_run0 0 0 3 6 (32307654408944) true = box12112_27_gram744_right := by decide +kernel

private theorem box12112_27_gram745_run : box12112_27_gram744_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram744_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram744_left

private def box12112_27_gram745_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram744_left 0 0 2 8 (-129890654105475) false).map Grid.toRows)
private def box12112_27_gram745_left : Option (Grid 12) := box12112_27_gram745_leftRows.map Grid.ofRows
private theorem box12112_27_gram745_left_eq : splitChild? row12112Orientation.signs box12112_27_gram744_left 0 0 2 8 (-129890654105475) false = box12112_27_gram745_left := by decide +kernel

private def box12112_27_gram745_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram744_left 0 0 2 8 (-129890654105475) true).map Grid.toRows)
private def box12112_27_gram745_right : Option (Grid 12) := box12112_27_gram745_rightRows.map Grid.ofRows
private theorem box12112_27_gram745_right_eq : splitChild? row12112Orientation.signs box12112_27_gram744_left 0 0 2 8 (-129890654105475) true = box12112_27_gram745_right := by decide +kernel

private def box12112_27_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram745_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b3724031b263b3724391b263b372936292717285b263b3727521b263b372713272857521b26371327285918393629271752172838132))).map Grid.toRows)
private def box12112_27_gram746_run0 : Option (Grid 12) := box12112_27_gram746_run0Rows.map Grid.ofRows
private theorem box12112_27_gram746_run0_eq : (box12112_27_gram745_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b3724031b263b3724391b263b372936292717285b263b3727521b263b372713272857521b26371327285918393629271752172838132)) = box12112_27_gram746_run0 := by decide +kernel

private theorem box12112_27_gram746_run : box12112_27_gram745_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b3724031b263b3724391b263b372936292717285b263b3727521b263b372713272857521b26371327285918393629271752172838132) = box12112_27_gram746_run0 :=
  box12112_27_gram746_run0_eq

private def box12112_27_gram746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram746_run0 0 0 2 3 (59183619265019) false).map Grid.toRows)
private def box12112_27_gram746_left : Option (Grid 12) := box12112_27_gram746_leftRows.map Grid.ofRows
private theorem box12112_27_gram746_left_eq : splitChild? row12112Orientation.signs box12112_27_gram746_run0 0 0 2 3 (59183619265019) false = box12112_27_gram746_left := by decide +kernel

private def box12112_27_gram746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram746_run0 0 0 2 3 (59183619265019) true).map Grid.toRows)
private def box12112_27_gram746_right : Option (Grid 12) := box12112_27_gram746_rightRows.map Grid.ofRows
private theorem box12112_27_gram746_right_eq : splitChild? row12112Orientation.signs box12112_27_gram746_run0 0 0 2 3 (59183619265019) true = box12112_27_gram746_right := by decide +kernel

private def box12112_27_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram746_left.bind (run row12112Orientation.signs 26 0xb1a551a4a194b563a982b372a152b132a2b192715461a251b321b1a5a19472839183b563b263b37293626532b132613251322130))).map Grid.toRows)
private def box12112_27_gram747_run0 : Option (Grid 12) := box12112_27_gram747_run0Rows.map Grid.ofRows
private theorem box12112_27_gram747_run0_eq : (box12112_27_gram746_left.bind (run row12112Orientation.signs 26 0xb1a551a4a194b563a982b372a152b132a2b192715461a251b321b1a5a19472839183b563b263b37293626532b132613251322130)) = box12112_27_gram747_run0 := by decide +kernel

private theorem box12112_27_gram747_run : box12112_27_gram746_left.bind (run row12112Orientation.signs 26 0xb1a551a4a194b563a982b372a152b132a2b192715461a251b321b1a5a19472839183b563b263b37293626532b132613251322130) = box12112_27_gram747_run0 :=
  box12112_27_gram747_run0_eq

def box12112_27_gram747 : Tree 12 := .close 26 0xb1a551a4a194b563a982b372a152b132a2b192715461a251b321b1a5a19472839183b563b263b37293626532b132613251322130
private theorem box12112_27_gram747_checked : box12112_27_gram747.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram746_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram747_run (by decide +kernel)

private def box12112_27_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram746_right.bind (run row12112Orientation.signs 32 0xb571b541b5217521b42154ba51ba42a5b1a4a194b563a982b372a152b432b132a2b1439192715461a251b3214210b1a5a194728391837183b563b2634253b372936281526532b13281326132513292712130))).map Grid.toRows)
private def box12112_27_gram748_run0 : Option (Grid 12) := box12112_27_gram748_run0Rows.map Grid.ofRows
private theorem box12112_27_gram748_run0_eq : (box12112_27_gram746_right.bind (run row12112Orientation.signs 32 0xb571b541b5217521b42154ba51ba42a5b1a4a194b563a982b372a152b432b132a2b1439192715461a251b3214210b1a5a194728391837183b563b2634253b372936281526532b13281326132513292712130)) = box12112_27_gram748_run0 := by decide +kernel

private def box12112_27_gram748_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram748_run0.bind (run row12112Orientation.signs 9 0xb571b541b5217521b42154ba51ba42a5b1a4))).map Grid.toRows)
private def box12112_27_gram748_run32 : Option (Grid 12) := box12112_27_gram748_run32Rows.map Grid.ofRows
private theorem box12112_27_gram748_run32_eq : (box12112_27_gram748_run0.bind (run row12112Orientation.signs 9 0xb571b541b5217521b42154ba51ba42a5b1a4)) = box12112_27_gram748_run32 := by decide +kernel

private theorem box12112_27_gram748_run : box12112_27_gram746_right.bind (run row12112Orientation.signs 41 0xb571b541b5217521b42154ba51ba42a5b1a4a194b563a982b372a152b432b132a2b1439192715461a251b3214210b1a5a194728391837183b563b2634253b372936281526532b13281326132513292712130) = box12112_27_gram748_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb571b541b5217521b42154ba51ba42a5b1a4a194b563a982b372a152b432b132a2b1439192715461a251b3214210b1a5a194728391837183b563b2634253b372936281526532b13281326132513292712130 box12112_27_gram748_run0_eq (box12112_27_gram748_run32_eq)

def box12112_27_gram748 : Tree 12 := .close 41 0xb571b541b5217521b42154ba51ba42a5b1a4a194b563a982b372a152b432b132a2b1439192715461a251b3214210b1a5a194728391837183b563b2634253b372936281526532b13281326132513292712130
private theorem box12112_27_gram748_checked : box12112_27_gram748.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram746_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram748_run (by decide +kernel)

def box12112_27_gram746 : Tree 12 := .split 32 0xb263b372b263b372b263b3724031b263b3724391b263b372936292717285b263b3727521b263b372713272857521b26371327285918393629271752172838132 2 3 (59183619265019) box12112_27_gram747 box12112_27_gram748
private theorem box12112_27_gram746_checked : box12112_27_gram746.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram745_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram746_run box12112_27_gram746_left_eq box12112_27_gram746_right_eq box12112_27_gram747_checked box12112_27_gram748_checked

private def box12112_27_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram745_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263815272835382))).map Grid.toRows)
private def box12112_27_gram749_run0 : Option (Grid 12) := box12112_27_gram749_run0Rows.map Grid.ofRows
private theorem box12112_27_gram749_run0_eq : (box12112_27_gram745_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263815272835382)) = box12112_27_gram749_run0 := by decide +kernel

private theorem box12112_27_gram749_run : box12112_27_gram745_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263815272835382) = box12112_27_gram749_run0 :=
  box12112_27_gram749_run0_eq

private def box12112_27_gram749_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram749_run0 0 0 2 3 (59183619265019) false).map Grid.toRows)
private def box12112_27_gram749_left : Option (Grid 12) := box12112_27_gram749_leftRows.map Grid.ofRows
private theorem box12112_27_gram749_left_eq : splitChild? row12112Orientation.signs box12112_27_gram749_run0 0 0 2 3 (59183619265019) false = box12112_27_gram749_left := by decide +kernel

private def box12112_27_gram749_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram749_run0 0 0 2 3 (59183619265019) true).map Grid.toRows)
private def box12112_27_gram749_right : Option (Grid 12) := box12112_27_gram749_rightRows.map Grid.ofRows
private theorem box12112_27_gram749_right_eq : splitChild? row12112Orientation.signs box12112_27_gram749_run0 0 0 2 3 (59183619265019) true = box12112_27_gram749_right := by decide +kernel

private def box12112_27_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram749_left.bind (run row12112Orientation.signs 11 0xb1a5a1949183b563518293626532b132813292712130))).map Grid.toRows)
private def box12112_27_gram750_run0 : Option (Grid 12) := box12112_27_gram750_run0Rows.map Grid.ofRows
private theorem box12112_27_gram750_run0_eq : (box12112_27_gram749_left.bind (run row12112Orientation.signs 11 0xb1a5a1949183b563518293626532b132813292712130)) = box12112_27_gram750_run0 := by decide +kernel

private theorem box12112_27_gram750_run : box12112_27_gram749_left.bind (run row12112Orientation.signs 11 0xb1a5a1949183b563518293626532b132813292712130) = box12112_27_gram750_run0 :=
  box12112_27_gram750_run0_eq

def box12112_27_gram750 : Tree 12 := .close 11 0xb1a5a1949183b563518293626532b132813292712130
private theorem box12112_27_gram750_checked : box12112_27_gram750.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram749_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram750_run (by decide +kernel)

private def box12112_27_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram749_right.bind (run row12112Orientation.signs 12 0xb1a5a1949183b563b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_27_gram751_run0 : Option (Grid 12) := box12112_27_gram751_run0Rows.map Grid.ofRows
private theorem box12112_27_gram751_run0_eq : (box12112_27_gram749_right.bind (run row12112Orientation.signs 12 0xb1a5a1949183b563b37293626532b1328132513292712130)) = box12112_27_gram751_run0 := by decide +kernel

private theorem box12112_27_gram751_run : box12112_27_gram749_right.bind (run row12112Orientation.signs 12 0xb1a5a1949183b563b37293626532b1328132513292712130) = box12112_27_gram751_run0 :=
  box12112_27_gram751_run0_eq

def box12112_27_gram751 : Tree 12 := .close 12 0xb1a5a1949183b563b37293626532b1328132513292712130
private theorem box12112_27_gram751_checked : box12112_27_gram751.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram749_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram751_run (by decide +kernel)

def box12112_27_gram749 : Tree 12 := .split 8 0xb263b372b263b372b263815272835382 2 3 (59183619265019) box12112_27_gram750 box12112_27_gram751
private theorem box12112_27_gram749_checked : box12112_27_gram749.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram745_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram749_run box12112_27_gram749_left_eq box12112_27_gram749_right_eq box12112_27_gram750_checked box12112_27_gram751_checked

def box12112_27_gram745 : Tree 12 := .split 0 0x0 2 8 (-129890654105475) box12112_27_gram746 box12112_27_gram749
private theorem box12112_27_gram745_checked : box12112_27_gram745.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram744_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram745_run box12112_27_gram745_left_eq box12112_27_gram745_right_eq box12112_27_gram746_checked box12112_27_gram749_checked

private theorem box12112_27_gram752_run : box12112_27_gram744_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram744_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram744_right

private def box12112_27_gram752_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram744_right 0 0 2 8 (-129890654105475) false).map Grid.toRows)
private def box12112_27_gram752_left : Option (Grid 12) := box12112_27_gram752_leftRows.map Grid.ofRows
private theorem box12112_27_gram752_left_eq : splitChild? row12112Orientation.signs box12112_27_gram744_right 0 0 2 8 (-129890654105475) false = box12112_27_gram752_left := by decide +kernel

private def box12112_27_gram752_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram744_right 0 0 2 8 (-129890654105475) true).map Grid.toRows)
private def box12112_27_gram752_right : Option (Grid 12) := box12112_27_gram752_rightRows.map Grid.ofRows
private theorem box12112_27_gram752_right_eq : splitChild? row12112Orientation.signs box12112_27_gram744_right 0 0 2 8 (-129890654105475) true = box12112_27_gram752_right := by decide +kernel

private def box12112_27_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram752_left.bind (run row12112Orientation.signs 24 0xb372b263b372b263b3729183b263b3729362b263b372b263b372b263b372728592717521728572837183b26381528132))).map Grid.toRows)
private def box12112_27_gram753_run0 : Option (Grid 12) := box12112_27_gram753_run0Rows.map Grid.ofRows
private theorem box12112_27_gram753_run0_eq : (box12112_27_gram752_left.bind (run row12112Orientation.signs 24 0xb372b263b372b263b3729183b263b3729362b263b372b263b372b263b372728592717521728572837183b26381528132)) = box12112_27_gram753_run0 := by decide +kernel

private theorem box12112_27_gram753_run : box12112_27_gram752_left.bind (run row12112Orientation.signs 24 0xb372b263b372b263b3729183b263b3729362b263b372b263b372b263b372728592717521728572837183b26381528132) = box12112_27_gram753_run0 :=
  box12112_27_gram753_run0_eq

private def box12112_27_gram753_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram753_run0 0 0 2 3 (59183619265019) false).map Grid.toRows)
private def box12112_27_gram753_left : Option (Grid 12) := box12112_27_gram753_leftRows.map Grid.ofRows
private theorem box12112_27_gram753_left_eq : splitChild? row12112Orientation.signs box12112_27_gram753_run0 0 0 2 3 (59183619265019) false = box12112_27_gram753_left := by decide +kernel

private def box12112_27_gram753_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram753_run0 0 0 2 3 (59183619265019) true).map Grid.toRows)
private def box12112_27_gram753_right : Option (Grid 12) := box12112_27_gram753_rightRows.map Grid.ofRows
private theorem box12112_27_gram753_right_eq : splitChild? row12112Orientation.signs box12112_27_gram753_run0 0 0 2 3 (59183619265019) true = box12112_27_gram753_right := by decide +kernel

private def box12112_27_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram753_left.bind (run row12112Orientation.signs 12 0x51bab1a5a1949183b563b37293626532b132813251322130))).map Grid.toRows)
private def box12112_27_gram754_run0 : Option (Grid 12) := box12112_27_gram754_run0Rows.map Grid.ofRows
private theorem box12112_27_gram754_run0_eq : (box12112_27_gram753_left.bind (run row12112Orientation.signs 12 0x51bab1a5a1949183b563b37293626532b132813251322130)) = box12112_27_gram754_run0 := by decide +kernel

private theorem box12112_27_gram754_run : box12112_27_gram753_left.bind (run row12112Orientation.signs 12 0x51bab1a5a1949183b563b37293626532b132813251322130) = box12112_27_gram754_run0 :=
  box12112_27_gram754_run0_eq

def box12112_27_gram754 : Tree 12 := .close 12 0x51bab1a5a1949183b563b37293626532b132813251322130
private theorem box12112_27_gram754_checked : box12112_27_gram754.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram753_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram754_run (by decide +kernel)

private def box12112_27_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram753_right.bind (run row12112Orientation.signs 27 0xb1a4a194a982a152b432b132a2b143919271a251b3214210b1a5a194728391837183b563b263425393626532b1328132513292712130))).map Grid.toRows)
private def box12112_27_gram755_run0 : Option (Grid 12) := box12112_27_gram755_run0Rows.map Grid.ofRows
private theorem box12112_27_gram755_run0_eq : (box12112_27_gram753_right.bind (run row12112Orientation.signs 27 0xb1a4a194a982a152b432b132a2b143919271a251b3214210b1a5a194728391837183b563b263425393626532b1328132513292712130)) = box12112_27_gram755_run0 := by decide +kernel

private theorem box12112_27_gram755_run : box12112_27_gram753_right.bind (run row12112Orientation.signs 27 0xb1a4a194a982a152b432b132a2b143919271a251b3214210b1a5a194728391837183b563b263425393626532b1328132513292712130) = box12112_27_gram755_run0 :=
  box12112_27_gram755_run0_eq

def box12112_27_gram755 : Tree 12 := .close 27 0xb1a4a194a982a152b432b132a2b143919271a251b3214210b1a5a194728391837183b563b263425393626532b1328132513292712130
private theorem box12112_27_gram755_checked : box12112_27_gram755.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram753_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram755_run (by decide +kernel)

def box12112_27_gram753 : Tree 12 := .split 24 0xb372b263b372b263b3729183b263b3729362b263b372b263b372b263b372728592717521728572837183b26381528132 2 3 (59183619265019) box12112_27_gram754 box12112_27_gram755
private theorem box12112_27_gram753_checked : box12112_27_gram753.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram752_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram753_run box12112_27_gram753_left_eq box12112_27_gram753_right_eq box12112_27_gram754_checked box12112_27_gram755_checked

private def box12112_27_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram752_right.bind (run row12112Orientation.signs 10 0x9183b3729362b263b37292717283b26353828152))).map Grid.toRows)
private def box12112_27_gram756_run0 : Option (Grid 12) := box12112_27_gram756_run0Rows.map Grid.ofRows
private theorem box12112_27_gram756_run0_eq : (box12112_27_gram752_right.bind (run row12112Orientation.signs 10 0x9183b3729362b263b37292717283b26353828152)) = box12112_27_gram756_run0 := by decide +kernel

private theorem box12112_27_gram756_run : box12112_27_gram752_right.bind (run row12112Orientation.signs 10 0x9183b3729362b263b37292717283b26353828152) = box12112_27_gram756_run0 :=
  box12112_27_gram756_run0_eq

private def box12112_27_gram756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram756_run0 0 0 2 3 (59183619265019) false).map Grid.toRows)
private def box12112_27_gram756_left : Option (Grid 12) := box12112_27_gram756_leftRows.map Grid.ofRows
private theorem box12112_27_gram756_left_eq : splitChild? row12112Orientation.signs box12112_27_gram756_run0 0 0 2 3 (59183619265019) false = box12112_27_gram756_left := by decide +kernel

private def box12112_27_gram756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram756_run0 0 0 2 3 (59183619265019) true).map Grid.toRows)
private def box12112_27_gram756_right : Option (Grid 12) := box12112_27_gram756_rightRows.map Grid.ofRows
private theorem box12112_27_gram756_right_eq : splitChild? row12112Orientation.signs box12112_27_gram756_run0 0 0 2 3 (59183619265019) true = box12112_27_gram756_right := by decide +kernel

private def box12112_27_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram756_left.bind (run row12112Orientation.signs 11 0xb1a5a194b5635382518291626532b132813261322130))).map Grid.toRows)
private def box12112_27_gram757_run0 : Option (Grid 12) := box12112_27_gram757_run0Rows.map Grid.ofRows
private theorem box12112_27_gram757_run0_eq : (box12112_27_gram756_left.bind (run row12112Orientation.signs 11 0xb1a5a194b5635382518291626532b132813261322130)) = box12112_27_gram757_run0 := by decide +kernel

private theorem box12112_27_gram757_run : box12112_27_gram756_left.bind (run row12112Orientation.signs 11 0xb1a5a194b5635382518291626532b132813261322130) = box12112_27_gram757_run0 :=
  box12112_27_gram757_run0_eq

def box12112_27_gram757 : Tree 12 := .close 11 0xb1a5a194b5635382518291626532b132813261322130
private theorem box12112_27_gram757_checked : box12112_27_gram757.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram756_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram757_run (by decide +kernel)

private def box12112_27_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram756_right.bind (run row12112Orientation.signs 12 0xb1a5a1949183b563538293626532b1328132513292712130))).map Grid.toRows)
private def box12112_27_gram758_run0 : Option (Grid 12) := box12112_27_gram758_run0Rows.map Grid.ofRows
private theorem box12112_27_gram758_run0_eq : (box12112_27_gram756_right.bind (run row12112Orientation.signs 12 0xb1a5a1949183b563538293626532b1328132513292712130)) = box12112_27_gram758_run0 := by decide +kernel

private theorem box12112_27_gram758_run : box12112_27_gram756_right.bind (run row12112Orientation.signs 12 0xb1a5a1949183b563538293626532b1328132513292712130) = box12112_27_gram758_run0 :=
  box12112_27_gram758_run0_eq

def box12112_27_gram758 : Tree 12 := .close 12 0xb1a5a1949183b563538293626532b1328132513292712130
private theorem box12112_27_gram758_checked : box12112_27_gram758.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram756_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram758_run (by decide +kernel)

def box12112_27_gram756 : Tree 12 := .split 10 0x9183b3729362b263b37292717283b26353828152 2 3 (59183619265019) box12112_27_gram757 box12112_27_gram758
private theorem box12112_27_gram756_checked : box12112_27_gram756.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram752_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram756_run box12112_27_gram756_left_eq box12112_27_gram756_right_eq box12112_27_gram757_checked box12112_27_gram758_checked

def box12112_27_gram752 : Tree 12 := .split 0 0x0 2 8 (-129890654105475) box12112_27_gram753 box12112_27_gram756
private theorem box12112_27_gram752_checked : box12112_27_gram752.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram744_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram752_run box12112_27_gram752_left_eq box12112_27_gram752_right_eq box12112_27_gram753_checked box12112_27_gram756_checked

def box12112_27_gram744 : Tree 12 := .split 10 0x7285752172857521728575217283b16251322130 3 6 (32307654408944) box12112_27_gram745 box12112_27_gram752
private theorem box12112_27_gram744_checked : box12112_27_gram744.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram743_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram744_run box12112_27_gram744_left_eq box12112_27_gram744_right_eq box12112_27_gram745_checked box12112_27_gram752_checked

private def box12112_27_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram743_right.bind (run row12112Orientation.signs 6 0x728575217283513292712130))).map Grid.toRows)
private def box12112_27_gram759_run0 : Option (Grid 12) := box12112_27_gram759_run0Rows.map Grid.ofRows
private theorem box12112_27_gram759_run0_eq : (box12112_27_gram743_right.bind (run row12112Orientation.signs 6 0x728575217283513292712130)) = box12112_27_gram759_run0 := by decide +kernel

private theorem box12112_27_gram759_run : box12112_27_gram743_right.bind (run row12112Orientation.signs 6 0x728575217283513292712130) = box12112_27_gram759_run0 :=
  box12112_27_gram759_run0_eq

private def box12112_27_gram759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram759_run0 0 0 3 6 (32307654408944) false).map Grid.toRows)
private def box12112_27_gram759_left : Option (Grid 12) := box12112_27_gram759_leftRows.map Grid.ofRows
private theorem box12112_27_gram759_left_eq : splitChild? row12112Orientation.signs box12112_27_gram759_run0 0 0 3 6 (32307654408944) false = box12112_27_gram759_left := by decide +kernel

private def box12112_27_gram759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram759_run0 0 0 3 6 (32307654408944) true).map Grid.toRows)
private def box12112_27_gram759_right : Option (Grid 12) := box12112_27_gram759_rightRows.map Grid.ofRows
private theorem box12112_27_gram759_right_eq : splitChild? row12112Orientation.signs box12112_27_gram759_run0 0 0 3 6 (32307654408944) true = box12112_27_gram759_right := by decide +kernel

private def box12112_27_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram759_left.bind (run row12112Orientation.signs 8 0x70639362927186739062763261326032))).map Grid.toRows)
private def box12112_27_gram760_run0 : Option (Grid 12) := box12112_27_gram760_run0Rows.map Grid.ofRows
private theorem box12112_27_gram760_run0_eq : (box12112_27_gram759_left.bind (run row12112Orientation.signs 8 0x70639362927186739062763261326032)) = box12112_27_gram760_run0 := by decide +kernel

private theorem box12112_27_gram760_run : box12112_27_gram759_left.bind (run row12112Orientation.signs 8 0x70639362927186739062763261326032) = box12112_27_gram760_run0 :=
  box12112_27_gram760_run0_eq

private def box12112_27_gram760_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram760_run0 0 0 2 8 (-129890654105475) false).map Grid.toRows)
private def box12112_27_gram760_left : Option (Grid 12) := box12112_27_gram760_leftRows.map Grid.ofRows
private theorem box12112_27_gram760_left_eq : splitChild? row12112Orientation.signs box12112_27_gram760_run0 0 0 2 8 (-129890654105475) false = box12112_27_gram760_left := by decide +kernel

private def box12112_27_gram760_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram760_run0 0 0 2 8 (-129890654105475) true).map Grid.toRows)
private def box12112_27_gram760_right : Option (Grid 12) := box12112_27_gram760_rightRows.map Grid.ofRows
private theorem box12112_27_gram760_right_eq : splitChild? row12112Orientation.signs box12112_27_gram760_run0 0 0 2 8 (-129890654105475) true = box12112_27_gram760_right := by decide +kernel

private def box12112_27_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram760_left.bind (run row12112Orientation.signs 14 0x61988196819391838692936292719286728391837183815286328132))).map Grid.toRows)
private def box12112_27_gram761_run0 : Option (Grid 12) := box12112_27_gram761_run0Rows.map Grid.ofRows
private theorem box12112_27_gram761_run0_eq : (box12112_27_gram760_left.bind (run row12112Orientation.signs 14 0x61988196819391838692936292719286728391837183815286328132)) = box12112_27_gram761_run0 := by decide +kernel

private theorem box12112_27_gram761_run : box12112_27_gram760_left.bind (run row12112Orientation.signs 14 0x61988196819391838692936292719286728391837183815286328132) = box12112_27_gram761_run0 :=
  box12112_27_gram761_run0_eq

def box12112_27_gram761 : Tree 12 := .close 14 0x61988196819391838692936292719286728391837183815286328132
private theorem box12112_27_gram761_checked : box12112_27_gram761.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram760_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram761_run (by decide +kernel)

private def box12112_27_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram760_right.bind (run row12112Orientation.signs 31 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b263b37243917285b2639071752172859183718381528132))).map Grid.toRows)
private def box12112_27_gram762_run0 : Option (Grid 12) := box12112_27_gram762_run0Rows.map Grid.ofRows
private theorem box12112_27_gram762_run0_eq : (box12112_27_gram760_right.bind (run row12112Orientation.signs 31 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b263b37243917285b2639071752172859183718381528132)) = box12112_27_gram762_run0 := by decide +kernel

private theorem box12112_27_gram762_run : box12112_27_gram760_right.bind (run row12112Orientation.signs 31 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b263b37243917285b2639071752172859183718381528132) = box12112_27_gram762_run0 :=
  box12112_27_gram762_run0_eq

private def box12112_27_gram762_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram762_run0 0 0 2 3 (71565033075745) false).map Grid.toRows)
private def box12112_27_gram762_left : Option (Grid 12) := box12112_27_gram762_leftRows.map Grid.ofRows
private theorem box12112_27_gram762_left_eq : splitChild? row12112Orientation.signs box12112_27_gram762_run0 0 0 2 3 (71565033075745) false = box12112_27_gram762_left := by decide +kernel

private def box12112_27_gram762_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram762_run0 0 0 2 3 (71565033075745) true).map Grid.toRows)
private def box12112_27_gram762_right : Option (Grid 12) := box12112_27_gram762_rightRows.map Grid.ofRows
private theorem box12112_27_gram762_right_eq : splitChild? row12112Orientation.signs box12112_27_gram762_run0 0 0 2 3 (71565033075745) true = box12112_27_gram762_right := by decide +kernel

private def box12112_27_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram762_left.bind (run row12112Orientation.signs 22 0x6194645154bab563b372b4324321b2634253b37243915461421072839183b263b37293626532613251322130))).map Grid.toRows)
private def box12112_27_gram763_run0 : Option (Grid 12) := box12112_27_gram763_run0Rows.map Grid.ofRows
private theorem box12112_27_gram763_run0_eq : (box12112_27_gram762_left.bind (run row12112Orientation.signs 22 0x6194645154bab563b372b4324321b2634253b37243915461421072839183b263b37293626532613251322130)) = box12112_27_gram763_run0 := by decide +kernel

private theorem box12112_27_gram763_run : box12112_27_gram762_left.bind (run row12112Orientation.signs 22 0x6194645154bab563b372b4324321b2634253b37243915461421072839183b263b37293626532613251322130) = box12112_27_gram763_run0 :=
  box12112_27_gram763_run0_eq

def box12112_27_gram763 : Tree 12 := .close 22 0x6194645154bab563b372b4324321b2634253b37243915461421072839183b263b37293626532613251322130
private theorem box12112_27_gram763_checked : box12112_27_gram763.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram762_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram763_run (by decide +kernel)

private def box12112_27_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram762_right.bind (run row12112Orientation.signs 32 0x8641869064308196908684938193918393629062403143218690928643919271907190318690421072839183718370634253906281528052863281326132603250322130))).map Grid.toRows)
private def box12112_27_gram764_run0 : Option (Grid 12) := box12112_27_gram764_run0Rows.map Grid.ofRows
private theorem box12112_27_gram764_run0_eq : (box12112_27_gram762_right.bind (run row12112Orientation.signs 32 0x8641869064308196908684938193918393629062403143218690928643919271907190318690421072839183718370634253906281528052863281326132603250322130)) = box12112_27_gram764_run0 := by decide +kernel

private def box12112_27_gram764_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram764_run0.bind (run row12112Orientation.signs 2 0x86418690))).map Grid.toRows)
private def box12112_27_gram764_run32 : Option (Grid 12) := box12112_27_gram764_run32Rows.map Grid.ofRows
private theorem box12112_27_gram764_run32_eq : (box12112_27_gram764_run0.bind (run row12112Orientation.signs 2 0x86418690)) = box12112_27_gram764_run32 := by decide +kernel

private theorem box12112_27_gram764_run : box12112_27_gram762_right.bind (run row12112Orientation.signs 34 0x8641869064308196908684938193918393629062403143218690928643919271907190318690421072839183718370634253906281528052863281326132603250322130) = box12112_27_gram764_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x8641869064308196908684938193918393629062403143218690928643919271907190318690421072839183718370634253906281528052863281326132603250322130 box12112_27_gram764_run0_eq (box12112_27_gram764_run32_eq)

def box12112_27_gram764 : Tree 12 := .close 34 0x8641869064308196908684938193918393629062403143218690928643919271907190318690421072839183718370634253906281528052863281326132603250322130
private theorem box12112_27_gram764_checked : box12112_27_gram764.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram762_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram764_run (by decide +kernel)

def box12112_27_gram762 : Tree 12 := .split 31 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b263b37243917285b2639071752172859183718381528132 2 3 (71565033075745) box12112_27_gram763 box12112_27_gram764
private theorem box12112_27_gram762_checked : box12112_27_gram762.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram760_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram762_run box12112_27_gram762_left_eq box12112_27_gram762_right_eq box12112_27_gram763_checked box12112_27_gram764_checked

def box12112_27_gram760 : Tree 12 := .split 8 0x70639362927186739062763261326032 2 8 (-129890654105475) box12112_27_gram761 box12112_27_gram762
private theorem box12112_27_gram760_checked : box12112_27_gram760.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram759_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram760_run box12112_27_gram760_left_eq box12112_27_gram760_right_eq box12112_27_gram761_checked box12112_27_gram762_checked

private def box12112_27_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram759_right.bind (run row12112Orientation.signs 6 0x936292718673763261326032))).map Grid.toRows)
private def box12112_27_gram765_run0 : Option (Grid 12) := box12112_27_gram765_run0Rows.map Grid.ofRows
private theorem box12112_27_gram765_run0_eq : (box12112_27_gram759_right.bind (run row12112Orientation.signs 6 0x936292718673763261326032)) = box12112_27_gram765_run0 := by decide +kernel

private theorem box12112_27_gram765_run : box12112_27_gram759_right.bind (run row12112Orientation.signs 6 0x936292718673763261326032) = box12112_27_gram765_run0 :=
  box12112_27_gram765_run0_eq

private def box12112_27_gram765_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram765_run0 0 0 2 8 (-129890654105475) false).map Grid.toRows)
private def box12112_27_gram765_left : Option (Grid 12) := box12112_27_gram765_leftRows.map Grid.ofRows
private theorem box12112_27_gram765_left_eq : splitChild? row12112Orientation.signs box12112_27_gram765_run0 0 0 2 8 (-129890654105475) false = box12112_27_gram765_left := by decide +kernel

private def box12112_27_gram765_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram765_run0 0 0 2 8 (-129890654105475) true).map Grid.toRows)
private def box12112_27_gram765_right : Option (Grid 12) := box12112_27_gram765_rightRows.map Grid.ofRows
private theorem box12112_27_gram765_right_eq : splitChild? row12112Orientation.signs box12112_27_gram765_run0 0 0 2 8 (-129890654105475) true = box12112_27_gram765_right := by decide +kernel

private def box12112_27_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram765_left.bind (run row12112Orientation.signs 23 0x61946491643091834063936243914031928691838673936276324391927192867285728391837183815286328132))).map Grid.toRows)
private def box12112_27_gram766_run0 : Option (Grid 12) := box12112_27_gram766_run0Rows.map Grid.ofRows
private theorem box12112_27_gram766_run0_eq : (box12112_27_gram765_left.bind (run row12112Orientation.signs 23 0x61946491643091834063936243914031928691838673936276324391927192867285728391837183815286328132)) = box12112_27_gram766_run0 := by decide +kernel

private theorem box12112_27_gram766_run : box12112_27_gram765_left.bind (run row12112Orientation.signs 23 0x61946491643091834063936243914031928691838673936276324391927192867285728391837183815286328132) = box12112_27_gram766_run0 :=
  box12112_27_gram766_run0_eq

def box12112_27_gram766 : Tree 12 := .close 23 0x61946491643091834063936243914031928691838673936276324391927192867285728391837183815286328132
private theorem box12112_27_gram766_checked : box12112_27_gram766.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram765_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram766_run (by decide +kernel)

private def box12112_27_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram765_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b37272857521728591837183b26381528132))).map Grid.toRows)
private def box12112_27_gram767_run0 : Option (Grid 12) := box12112_27_gram767_run0Rows.map Grid.ofRows
private theorem box12112_27_gram767_run0_eq : (box12112_27_gram765_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b37272857521728591837183b26381528132)) = box12112_27_gram767_run0 := by decide +kernel

private theorem box12112_27_gram767_run : box12112_27_gram765_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b37272857521728591837183b26381528132) = box12112_27_gram767_run0 :=
  box12112_27_gram767_run0_eq

private def box12112_27_gram767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram767_run0 0 0 2 3 (71565033075745) false).map Grid.toRows)
private def box12112_27_gram767_left : Option (Grid 12) := box12112_27_gram767_leftRows.map Grid.ofRows
private theorem box12112_27_gram767_left_eq : splitChild? row12112Orientation.signs box12112_27_gram767_run0 0 0 2 3 (71565033075745) false = box12112_27_gram767_left := by decide +kernel

private def box12112_27_gram767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram767_run0 0 0 2 3 (71565033075745) true).map Grid.toRows)
private def box12112_27_gram767_right : Option (Grid 12) := box12112_27_gram767_rightRows.map Grid.ofRows
private theorem box12112_27_gram767_right_eq : splitChild? row12112Orientation.signs box12112_27_gram767_run0 0 0 2 3 (71565033075745) true = box12112_27_gram767_right := by decide +kernel

private def box12112_27_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram767_left.bind (run row12112Orientation.signs 30 0x326442b3b4634263b372436164514351425154bab563b263b372b4324321b2634253b37243915461421072839183b263b37293626532613251322130))).map Grid.toRows)
private def box12112_27_gram768_run0 : Option (Grid 12) := box12112_27_gram768_run0Rows.map Grid.ofRows
private theorem box12112_27_gram768_run0_eq : (box12112_27_gram767_left.bind (run row12112Orientation.signs 30 0x326442b3b4634263b372436164514351425154bab563b263b372b4324321b2634253b37243915461421072839183b263b37293626532613251322130)) = box12112_27_gram768_run0 := by decide +kernel

private theorem box12112_27_gram768_run : box12112_27_gram767_left.bind (run row12112Orientation.signs 30 0x326442b3b4634263b372436164514351425154bab563b263b372b4324321b2634253b37243915461421072839183b263b37293626532613251322130) = box12112_27_gram768_run0 :=
  box12112_27_gram768_run0_eq

def box12112_27_gram768 : Tree 12 := .close 30 0x326442b3b4634263b372436164514351425154bab563b263b372b4324321b2634253b37243915461421072839183b263b37293626532613251322130
private theorem box12112_27_gram768_checked : box12112_27_gram768.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram767_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram768_run (by decide +kernel)

private def box12112_27_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram767_right.bind (run row12112Orientation.signs 26 0x6194645154bab4324251432154bab563b263b372b4324391421072839183b2634253b37293628152653281326132513292712130))).map Grid.toRows)
private def box12112_27_gram769_run0 : Option (Grid 12) := box12112_27_gram769_run0Rows.map Grid.ofRows
private theorem box12112_27_gram769_run0_eq : (box12112_27_gram767_right.bind (run row12112Orientation.signs 26 0x6194645154bab4324251432154bab563b263b372b4324391421072839183b2634253b37293628152653281326132513292712130)) = box12112_27_gram769_run0 := by decide +kernel

private theorem box12112_27_gram769_run : box12112_27_gram767_right.bind (run row12112Orientation.signs 26 0x6194645154bab4324251432154bab563b263b372b4324391421072839183b2634253b37293628152653281326132513292712130) = box12112_27_gram769_run0 :=
  box12112_27_gram769_run0_eq

def box12112_27_gram769 : Tree 12 := .close 26 0x6194645154bab4324251432154bab563b263b372b4324391421072839183b2634253b37293628152653281326132513292712130
private theorem box12112_27_gram769_checked : box12112_27_gram769.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram767_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram769_run (by decide +kernel)

def box12112_27_gram767 : Tree 12 := .split 20 0xb263b372b263b372b263b372b263b372b263b372b263b37272857521728591837183b26381528132 2 3 (71565033075745) box12112_27_gram768 box12112_27_gram769
private theorem box12112_27_gram767_checked : box12112_27_gram767.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram765_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram767_run box12112_27_gram767_left_eq box12112_27_gram767_right_eq box12112_27_gram768_checked box12112_27_gram769_checked

def box12112_27_gram765 : Tree 12 := .split 6 0x936292718673763261326032 2 8 (-129890654105475) box12112_27_gram766 box12112_27_gram767
private theorem box12112_27_gram765_checked : box12112_27_gram765.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram759_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram765_run box12112_27_gram765_left_eq box12112_27_gram765_right_eq box12112_27_gram766_checked box12112_27_gram767_checked

def box12112_27_gram759 : Tree 12 := .split 6 0x728575217283513292712130 3 6 (32307654408944) box12112_27_gram760 box12112_27_gram765
private theorem box12112_27_gram759_checked : box12112_27_gram759.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram743_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram759_run box12112_27_gram759_left_eq box12112_27_gram759_right_eq box12112_27_gram760_checked box12112_27_gram765_checked

def box12112_27_gram743 : Tree 12 := .split 0 0x0 2 3 (65374326170382) box12112_27_gram744 box12112_27_gram759
private theorem box12112_27_gram743_checked : box12112_27_gram743.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram737_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram743_run box12112_27_gram743_left_eq box12112_27_gram743_right_eq box12112_27_gram744_checked box12112_27_gram759_checked

def box12112_27_gram737 : Tree 12 := .split 5 0x50635162653261326032 2 8 (-141186272924060) box12112_27_gram738 box12112_27_gram743
theorem box12112_27_gram737_checked : box12112_27_gram737.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram736_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram737_run box12112_27_gram737_left_eq box12112_27_gram737_right_eq box12112_27_gram738_checked box12112_27_gram743_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
