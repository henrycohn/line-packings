module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box00.Bounds

/-! # Gram checks for row 21995 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram0_right.bind (run row21995Orientation.signs 19 0x7185502121303210738521537532213032107385215375322130321073852153753221303210))).map Grid.toRows)
private def box21995_0_gram32_run0 : Option (Grid 12) := box21995_0_gram32_run0Rows.map Grid.ofRows
private theorem box21995_0_gram32_run0_eq : (box21995_0_gram0_right.bind (run row21995Orientation.signs 19 0x7185502121303210738521537532213032107385215375322130321073852153753221303210)) = box21995_0_gram32_run0 := by decide +kernel

private theorem box21995_0_gram32_run : box21995_0_gram0_right.bind (run row21995Orientation.signs 19 0x7185502121303210738521537532213032107385215375322130321073852153753221303210) = box21995_0_gram32_run0 :=
  box21995_0_gram32_run0_eq

private def box21995_0_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram32_run0 0 0 1 11 (156520458802562) false).map Grid.toRows)
private def box21995_0_gram32_left : Option (Grid 12) := box21995_0_gram32_leftRows.map Grid.ofRows
private theorem box21995_0_gram32_left_eq : splitChild? row21995Orientation.signs box21995_0_gram32_run0 0 0 1 11 (156520458802562) false = box21995_0_gram32_left := by decide +kernel

private def box21995_0_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram32_run0 0 0 1 11 (156520458802562) true).map Grid.toRows)
private def box21995_0_gram32_right : Option (Grid 12) := box21995_0_gram32_rightRows.map Grid.ofRows
private theorem box21995_0_gram32_right_eq : splitChild? row21995Orientation.signs box21995_0_gram32_run0 0 0 1 11 (156520458802562) true = box21995_0_gram32_right := by decide +kernel

private theorem box21995_0_gram33_run : box21995_0_gram32_left.bind (run row21995Orientation.signs 0 0x0) = box21995_0_gram32_left :=
  run_from_zero row21995Orientation.signs 0 box21995_0_gram32_left

private def box21995_0_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram32_left 0 0 0 5 (160921300411226) false).map Grid.toRows)
private def box21995_0_gram33_left : Option (Grid 12) := box21995_0_gram33_leftRows.map Grid.ofRows
private theorem box21995_0_gram33_left_eq : splitChild? row21995Orientation.signs box21995_0_gram32_left 0 0 0 5 (160921300411226) false = box21995_0_gram33_left := by decide +kernel

private def box21995_0_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram32_left 0 0 0 5 (160921300411226) true).map Grid.toRows)
private def box21995_0_gram33_right : Option (Grid 12) := box21995_0_gram33_rightRows.map Grid.ofRows
private theorem box21995_0_gram33_right_eq : splitChild? row21995Orientation.signs box21995_0_gram32_left 0 0 0 5 (160921300411226) true = box21995_0_gram33_right := by decide +kernel

private def box21995_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram33_left.bind (run row21995Orientation.signs 32 0x5420541042104287408774858475825380537532703254b1849174914091423191b0b460946021508130213084105310321084ba74ba97b873857185b75371538053753298b1a8914091b351b051502191b0b490b390b46021508130213053203210738580537532b051502121505310))).map Grid.toRows)
private def box21995_0_gram34_run0 : Option (Grid 12) := box21995_0_gram34_run0Rows.map Grid.ofRows
private theorem box21995_0_gram34_run0_eq : (box21995_0_gram33_left.bind (run row21995Orientation.signs 32 0x5420541042104287408774858475825380537532703254b1849174914091423191b0b460946021508130213084105310321084ba74ba97b873857185b75371538053753298b1a8914091b351b051502191b0b490b390b46021508130213053203210738580537532b051502121505310)) = box21995_0_gram34_run0 := by decide +kernel

private def box21995_0_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram34_run0.bind (run row21995Orientation.signs 24 0x5420541042104287408774858475825380537532703254b1849174914091423191b0b460946021508130213084105310))).map Grid.toRows)
private def box21995_0_gram34_run32 : Option (Grid 12) := box21995_0_gram34_run32Rows.map Grid.ofRows
private theorem box21995_0_gram34_run32_eq : (box21995_0_gram34_run0.bind (run row21995Orientation.signs 24 0x5420541042104287408774858475825380537532703254b1849174914091423191b0b460946021508130213084105310)) = box21995_0_gram34_run32 := by decide +kernel

private theorem box21995_0_gram34_run : box21995_0_gram33_left.bind (run row21995Orientation.signs 56 0x5420541042104287408774858475825380537532703254b1849174914091423191b0b460946021508130213084105310321084ba74ba97b873857185b75371538053753298b1a8914091b351b051502191b0b490b390b46021508130213053203210738580537532b051502121505310) = box21995_0_gram34_run32 :=
  run_from_eq row21995Orientation.signs 32 24 0x5420541042104287408774858475825380537532703254b1849174914091423191b0b460946021508130213084105310321084ba74ba97b873857185b75371538053753298b1a8914091b351b051502191b0b490b390b46021508130213053203210738580537532b051502121505310 box21995_0_gram34_run0_eq (box21995_0_gram34_run32_eq)

def box21995_0_gram34 : Tree 12 := .close 56 0x5420541042104287408774858475825380537532703254b1849174914091423191b0b460946021508130213084105310321084ba74ba97b873857185b75371538053753298b1a8914091b351b051502191b0b490b390b46021508130213053203210738580537532b051502121505310
private theorem box21995_0_gram34_checked : box21995_0_gram34.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram33_left = true :=
  Tree.checkToFrom_close_eq box21995_0_gram34_run (by decide +kernel)

private def box21995_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram33_right.bind (run row21995Orientation.signs 2 0x21535310))).map Grid.toRows)
private def box21995_0_gram35_run0 : Option (Grid 12) := box21995_0_gram35_run0Rows.map Grid.ofRows
private theorem box21995_0_gram35_run0_eq : (box21995_0_gram33_right.bind (run row21995Orientation.signs 2 0x21535310)) = box21995_0_gram35_run0 := by decide +kernel

private theorem box21995_0_gram35_run : box21995_0_gram33_right.bind (run row21995Orientation.signs 2 0x21535310) = box21995_0_gram35_run0 :=
  box21995_0_gram35_run0_eq

private def box21995_0_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram35_run0 0 0 1 11 (132702028681120) false).map Grid.toRows)
private def box21995_0_gram35_left : Option (Grid 12) := box21995_0_gram35_leftRows.map Grid.ofRows
private theorem box21995_0_gram35_left_eq : splitChild? row21995Orientation.signs box21995_0_gram35_run0 0 0 1 11 (132702028681120) false = box21995_0_gram35_left := by decide +kernel

private def box21995_0_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram35_run0 0 0 1 11 (132702028681120) true).map Grid.toRows)
private def box21995_0_gram35_right : Option (Grid 12) := box21995_0_gram35_rightRows.map Grid.ofRows
private theorem box21995_0_gram35_right_eq : splitChild? row21995Orientation.signs box21995_0_gram35_run0 0 0 1 11 (132702028681120) true = box21995_0_gram35_right := by decide +kernel

private def box21995_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram35_left.bind (run row21995Orientation.signs 7 0x7532b6907385753254b1b0513210))).map Grid.toRows)
private def box21995_0_gram36_run0 : Option (Grid 12) := box21995_0_gram36_run0Rows.map Grid.ofRows
private theorem box21995_0_gram36_run0_eq : (box21995_0_gram35_left.bind (run row21995Orientation.signs 7 0x7532b6907385753254b1b0513210)) = box21995_0_gram36_run0 := by decide +kernel

private theorem box21995_0_gram36_run : box21995_0_gram35_left.bind (run row21995Orientation.signs 7 0x7532b6907385753254b1b0513210) = box21995_0_gram36_run0 :=
  box21995_0_gram36_run0_eq

private def box21995_0_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram36_run0 0 0 0 5 (182539309728336) false).map Grid.toRows)
private def box21995_0_gram36_left : Option (Grid 12) := box21995_0_gram36_leftRows.map Grid.ofRows
private theorem box21995_0_gram36_left_eq : splitChild? row21995Orientation.signs box21995_0_gram36_run0 0 0 0 5 (182539309728336) false = box21995_0_gram36_left := by decide +kernel

private def box21995_0_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram36_run0 0 0 0 5 (182539309728336) true).map Grid.toRows)
private def box21995_0_gram36_right : Option (Grid 12) := box21995_0_gram36_rightRows.map Grid.ofRows
private theorem box21995_0_gram36_right_eq : splitChild? row21995Orientation.signs box21995_0_gram36_run0 0 0 0 5 (182539309728336) true = box21995_0_gram36_right := by decide +kernel

private def box21995_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram36_left.bind (run row21995Orientation.signs 21 0x74ba74535471b74174ba73857185b75374537153753254b1b490b460321073857532b351b05121505310))).map Grid.toRows)
private def box21995_0_gram37_run0 : Option (Grid 12) := box21995_0_gram37_run0Rows.map Grid.ofRows
private theorem box21995_0_gram37_run0_eq : (box21995_0_gram36_left.bind (run row21995Orientation.signs 21 0x74ba74535471b74174ba73857185b75374537153753254b1b490b460321073857532b351b05121505310)) = box21995_0_gram37_run0 := by decide +kernel

private theorem box21995_0_gram37_run : box21995_0_gram36_left.bind (run row21995Orientation.signs 21 0x74ba74535471b74174ba73857185b75374537153753254b1b490b460321073857532b351b05121505310) = box21995_0_gram37_run0 :=
  box21995_0_gram37_run0_eq

def box21995_0_gram37 : Tree 12 := .close 21 0x74ba74535471b74174ba73857185b75374537153753254b1b490b460321073857532b351b05121505310
private theorem box21995_0_gram37_checked : box21995_0_gram37.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram36_left = true :=
  Tree.checkToFrom_close_eq box21995_0_gram37_run (by decide +kernel)

private def box21995_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram36_right.bind (run row21995Orientation.signs 32 0x8475845384b254814231847543758453745384b27532543142314375543174ba73854375b75382537532543174ba73854375b753753254317385437575325431321074ba73854375b75321537532543174ba73854375b75375325431321074ba73854375b75321537532321074ba7385b7532153753232107385b25321537532b460321073852153b351b251b051215095105310))).map Grid.toRows)
private def box21995_0_gram38_run0 : Option (Grid 12) := box21995_0_gram38_run0Rows.map Grid.ofRows
private theorem box21995_0_gram38_run0_eq : (box21995_0_gram36_right.bind (run row21995Orientation.signs 32 0x8475845384b254814231847543758453745384b27532543142314375543174ba73854375b75382537532543174ba73854375b753753254317385437575325431321074ba73854375b75321537532543174ba73854375b75375325431321074ba73854375b75321537532321074ba7385b7532153753232107385b25321537532b460321073852153b351b251b051215095105310)) = box21995_0_gram38_run0 := by decide +kernel

private def box21995_0_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram38_run0.bind (run row21995Orientation.signs 32 0x8475845384b254814231847543758453745384b27532543142314375543174ba73854375b75382537532543174ba73854375b753753254317385437575325431321074ba73854375b75321537532543174ba7385))).map Grid.toRows)
private def box21995_0_gram38_run32 : Option (Grid 12) := box21995_0_gram38_run32Rows.map Grid.ofRows
private theorem box21995_0_gram38_run32_eq : (box21995_0_gram38_run0.bind (run row21995Orientation.signs 32 0x8475845384b254814231847543758453745384b27532543142314375543174ba73854375b75382537532543174ba73854375b753753254317385437575325431321074ba73854375b75321537532543174ba7385)) = box21995_0_gram38_run32 := by decide +kernel

private def box21995_0_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram38_run32.bind (run row21995Orientation.signs 10 0x8475845384b254814231847543758453745384b2))).map Grid.toRows)
private def box21995_0_gram38_run64 : Option (Grid 12) := box21995_0_gram38_run64Rows.map Grid.ofRows
private theorem box21995_0_gram38_run64_eq : (box21995_0_gram38_run32.bind (run row21995Orientation.signs 10 0x8475845384b254814231847543758453745384b2)) = box21995_0_gram38_run64 := by decide +kernel

private theorem box21995_0_gram38_run : box21995_0_gram36_right.bind (run row21995Orientation.signs 74 0x8475845384b254814231847543758453745384b27532543142314375543174ba73854375b75382537532543174ba73854375b753753254317385437575325431321074ba73854375b75321537532543174ba73854375b75375325431321074ba73854375b75321537532321074ba7385b7532153753232107385b25321537532b460321073852153b351b251b051215095105310) = box21995_0_gram38_run64 :=
  run_from_eq row21995Orientation.signs 32 42 0x8475845384b254814231847543758453745384b27532543142314375543174ba73854375b75382537532543174ba73854375b753753254317385437575325431321074ba73854375b75321537532543174ba73854375b75375325431321074ba73854375b75321537532321074ba7385b7532153753232107385b25321537532b460321073852153b351b251b051215095105310 box21995_0_gram38_run0_eq (run_from_eq row21995Orientation.signs 32 10 0x8475845384b254814231847543758453745384b27532543142314375543174ba73854375b75382537532543174ba73854375b753753254317385437575325431321074ba73854375b75321537532543174ba7385 box21995_0_gram38_run32_eq (box21995_0_gram38_run64_eq))

private def box21995_0_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram38_run64 0 0 1 11 (120792813620399) false).map Grid.toRows)
private def box21995_0_gram38_left : Option (Grid 12) := box21995_0_gram38_leftRows.map Grid.ofRows
private theorem box21995_0_gram38_left_eq : splitChild? row21995Orientation.signs box21995_0_gram38_run64 0 0 1 11 (120792813620399) false = box21995_0_gram38_left := by decide +kernel

private def box21995_0_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram38_run64 0 0 1 11 (120792813620399) true).map Grid.toRows)
private def box21995_0_gram38_right : Option (Grid 12) := box21995_0_gram38_rightRows.map Grid.ofRows
private theorem box21995_0_gram38_right_eq : splitChild? row21995Orientation.signs box21995_0_gram38_run64 0 0 1 11 (120792813620399) true = box21995_0_gram38_right := by decide +kernel

private def box21995_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram38_left.bind (run row21995Orientation.signs 27 0xa19771b5b7a4a1947194918497549783958374b1849194815481b451984191b0b49074ba71858475b7a4b75374535481b451b351b051))).map Grid.toRows)
private def box21995_0_gram39_run0 : Option (Grid 12) := box21995_0_gram39_run0Rows.map Grid.ofRows
private theorem box21995_0_gram39_run0_eq : (box21995_0_gram38_left.bind (run row21995Orientation.signs 27 0xa19771b5b7a4a1947194918497549783958374b1849194815481b451984191b0b49074ba71858475b7a4b75374535481b451b351b051)) = box21995_0_gram39_run0 := by decide +kernel

private theorem box21995_0_gram39_run : box21995_0_gram38_left.bind (run row21995Orientation.signs 27 0xa19771b5b7a4a1947194918497549783958374b1849194815481b451984191b0b49074ba71858475b7a4b75374535481b451b351b051) = box21995_0_gram39_run0 :=
  box21995_0_gram39_run0_eq

def box21995_0_gram39 : Tree 12 := .close 27 0xa19771b5b7a4a1947194918497549783958374b1849194815481b451984191b0b49074ba71858475b7a4b75374535481b451b351b051
private theorem box21995_0_gram39_checked : box21995_0_gram39.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram38_left = true :=
  Tree.checkToFrom_close_eq box21995_0_gram39_run (by decide +kernel)

private def box21995_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram38_right.bind (run row21995Orientation.signs 19 0x71baa1877185b7a4a19471949184a8549783b7537453a5b1849194815481b451b35191b09840))).map Grid.toRows)
private def box21995_0_gram40_run0 : Option (Grid 12) := box21995_0_gram40_run0Rows.map Grid.ofRows
private theorem box21995_0_gram40_run0_eq : (box21995_0_gram38_right.bind (run row21995Orientation.signs 19 0x71baa1877185b7a4a19471949184a8549783b7537453a5b1849194815481b451b35191b09840)) = box21995_0_gram40_run0 := by decide +kernel

private theorem box21995_0_gram40_run : box21995_0_gram38_right.bind (run row21995Orientation.signs 19 0x71baa1877185b7a4a19471949184a8549783b7537453a5b1849194815481b451b35191b09840) = box21995_0_gram40_run0 :=
  box21995_0_gram40_run0_eq

def box21995_0_gram40 : Tree 12 := .close 19 0x71baa1877185b7a4a19471949184a8549783b7537453a5b1849194815481b451b35191b09840
private theorem box21995_0_gram40_checked : box21995_0_gram40.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram38_right = true :=
  Tree.checkToFrom_close_eq box21995_0_gram40_run (by decide +kernel)

def box21995_0_gram38 : Tree 12 := .split 74 0x8475845384b254814231847543758453745384b27532543142314375543174ba73854375b75382537532543174ba73854375b753753254317385437575325431321074ba73854375b75321537532543174ba73854375b75375325431321074ba73854375b75321537532321074ba7385b7532153753232107385b25321537532b460321073852153b351b251b051215095105310 1 11 (120792813620399) box21995_0_gram39 box21995_0_gram40
private theorem box21995_0_gram38_checked : box21995_0_gram38.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram36_right = true :=
  Tree.checkToFrom_split_eq box21995_0_gram38_run box21995_0_gram38_left_eq box21995_0_gram38_right_eq box21995_0_gram39_checked box21995_0_gram40_checked

def box21995_0_gram36 : Tree 12 := .split 7 0x7532b6907385753254b1b0513210 0 5 (182539309728336) box21995_0_gram37 box21995_0_gram38
private theorem box21995_0_gram36_checked : box21995_0_gram36.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram35_left = true :=
  Tree.checkToFrom_split_eq box21995_0_gram36_run box21995_0_gram36_left_eq box21995_0_gram36_right_eq box21995_0_gram37_checked box21995_0_gram38_checked

private def box21995_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram35_right.bind (run row21995Orientation.signs 32 0x9741946074ba97b8b7a4719498b3b753749140919781b341b490946074ba437571a474914091b490946074baa1b997b87185b7537532409191b0b4907385753298b154b1b351b051))).map Grid.toRows)
private def box21995_0_gram41_run0 : Option (Grid 12) := box21995_0_gram41_run0Rows.map Grid.ofRows
private theorem box21995_0_gram41_run0_eq : (box21995_0_gram35_right.bind (run row21995Orientation.signs 32 0x9741946074ba97b8b7a4719498b3b753749140919781b341b490946074ba437571a474914091b490946074baa1b997b87185b7537532409191b0b4907385753298b154b1b351b051)) = box21995_0_gram41_run0 := by decide +kernel

private def box21995_0_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram41_run0.bind (run row21995Orientation.signs 4 0x9741946074ba97b8))).map Grid.toRows)
private def box21995_0_gram41_run32 : Option (Grid 12) := box21995_0_gram41_run32Rows.map Grid.ofRows
private theorem box21995_0_gram41_run32_eq : (box21995_0_gram41_run0.bind (run row21995Orientation.signs 4 0x9741946074ba97b8)) = box21995_0_gram41_run32 := by decide +kernel

private theorem box21995_0_gram41_run : box21995_0_gram35_right.bind (run row21995Orientation.signs 36 0x9741946074ba97b8b7a4719498b3b753749140919781b341b490946074ba437571a474914091b490946074baa1b997b87185b7537532409191b0b4907385753298b154b1b351b051) = box21995_0_gram41_run32 :=
  run_from_eq row21995Orientation.signs 32 4 0x9741946074ba97b8b7a4719498b3b753749140919781b341b490946074ba437571a474914091b490946074baa1b997b87185b7537532409191b0b4907385753298b154b1b351b051 box21995_0_gram41_run0_eq (box21995_0_gram41_run32_eq)

def box21995_0_gram41 : Tree 12 := .close 36 0x9741946074ba97b8b7a4719498b3b753749140919781b341b490946074ba437571a474914091b490946074baa1b997b87185b7537532409191b0b4907385753298b154b1b351b051
private theorem box21995_0_gram41_checked : box21995_0_gram41.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram35_right = true :=
  Tree.checkToFrom_close_eq box21995_0_gram41_run (by decide +kernel)

def box21995_0_gram35 : Tree 12 := .split 2 0x21535310 1 11 (132702028681120) box21995_0_gram36 box21995_0_gram41
private theorem box21995_0_gram35_checked : box21995_0_gram35.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram33_right = true :=
  Tree.checkToFrom_split_eq box21995_0_gram35_run box21995_0_gram35_left_eq box21995_0_gram35_right_eq box21995_0_gram36_checked box21995_0_gram41_checked

def box21995_0_gram33 : Tree 12 := .split 0 0x0 0 5 (160921300411226) box21995_0_gram34 box21995_0_gram35
private theorem box21995_0_gram33_checked : box21995_0_gram33.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram32_left = true :=
  Tree.checkToFrom_split_eq box21995_0_gram33_run box21995_0_gram33_left_eq box21995_0_gram33_right_eq box21995_0_gram34_checked box21995_0_gram35_checked

private def box21995_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram32_right.bind (run row21995Orientation.signs 9 0x974174ba97b891b59583b75398b1b451b351))).map Grid.toRows)
private def box21995_0_gram42_run0 : Option (Grid 12) := box21995_0_gram42_run0Rows.map Grid.ofRows
private theorem box21995_0_gram42_run0_eq : (box21995_0_gram32_right.bind (run row21995Orientation.signs 9 0x974174ba97b891b59583b75398b1b451b351)) = box21995_0_gram42_run0 := by decide +kernel

private theorem box21995_0_gram42_run : box21995_0_gram32_right.bind (run row21995Orientation.signs 9 0x974174ba97b891b59583b75398b1b451b351) = box21995_0_gram42_run0 :=
  box21995_0_gram42_run0_eq

def box21995_0_gram42 : Tree 12 := .close 9 0x974174ba97b891b59583b75398b1b451b351
private theorem box21995_0_gram42_checked : box21995_0_gram42.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram32_right = true :=
  Tree.checkToFrom_close_eq box21995_0_gram42_run (by decide +kernel)

def box21995_0_gram32 : Tree 12 := .split 19 0x7185502121303210738521537532213032107385215375322130321073852153753221303210 1 11 (156520458802562) box21995_0_gram33 box21995_0_gram42
theorem box21995_0_gram32_checked : box21995_0_gram32.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box21995_0_gram32_run box21995_0_gram32_left_eq box21995_0_gram32_right_eq box21995_0_gram33_checked box21995_0_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
