module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.Bounds

/-! # Gram checks for row 19941 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_17_gram192_run : box19941_17_gram191_left.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram191_left :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram191_left

private def box19941_17_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram191_left 0 0 1 11 (91901038730146) false).map Grid.toRows)
private def box19941_17_gram192_left : Option (Grid 12) := box19941_17_gram192_leftRows.map Grid.ofRows
private theorem box19941_17_gram192_left_eq : splitChild? row19941Orientation.signs box19941_17_gram191_left 0 0 1 11 (91901038730146) false = box19941_17_gram192_left := by decide +kernel

private def box19941_17_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram191_left 0 0 1 11 (91901038730146) true).map Grid.toRows)
private def box19941_17_gram192_right : Option (Grid 12) := box19941_17_gram192_rightRows.map Grid.ofRows
private theorem box19941_17_gram192_right_eq : splitChild? row19941Orientation.signs box19941_17_gram191_left 0 0 1 11 (91901038730146) true = box19941_17_gram192_right := by decide +kernel

private def box19941_17_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram192_left.bind (run row19941Orientation.signs 1 0xb251))).map Grid.toRows)
private def box19941_17_gram193_run0 : Option (Grid 12) := box19941_17_gram193_run0Rows.map Grid.ofRows
private theorem box19941_17_gram193_run0_eq : (box19941_17_gram192_left.bind (run row19941Orientation.signs 1 0xb251)) = box19941_17_gram193_run0 := by decide +kernel

private theorem box19941_17_gram193_run : box19941_17_gram192_left.bind (run row19941Orientation.signs 1 0xb251) = box19941_17_gram193_run0 :=
  box19941_17_gram193_run0_eq

private def box19941_17_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram193_run0 0 0 3 11 (-91901038730147) false).map Grid.toRows)
private def box19941_17_gram193_left : Option (Grid 12) := box19941_17_gram193_leftRows.map Grid.ofRows
private theorem box19941_17_gram193_left_eq : splitChild? row19941Orientation.signs box19941_17_gram193_run0 0 0 3 11 (-91901038730147) false = box19941_17_gram193_left := by decide +kernel

private def box19941_17_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram193_run0 0 0 3 11 (-91901038730147) true).map Grid.toRows)
private def box19941_17_gram193_right : Option (Grid 12) := box19941_17_gram193_rightRows.map Grid.ofRows
private theorem box19941_17_gram193_right_eq : splitChild? row19941Orientation.signs box19941_17_gram193_run0 0 0 3 11 (-91901038730147) true = box19941_17_gram193_right := by decide +kernel

private theorem box19941_17_gram194_run : box19941_17_gram193_left.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram193_left :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram193_left

private def box19941_17_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram193_left 0 0 4 11 (45816331701842) false).map Grid.toRows)
private def box19941_17_gram194_left : Option (Grid 12) := box19941_17_gram194_leftRows.map Grid.ofRows
private theorem box19941_17_gram194_left_eq : splitChild? row19941Orientation.signs box19941_17_gram193_left 0 0 4 11 (45816331701842) false = box19941_17_gram194_left := by decide +kernel

private def box19941_17_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram193_left 0 0 4 11 (45816331701842) true).map Grid.toRows)
private def box19941_17_gram194_right : Option (Grid 12) := box19941_17_gram194_rightRows.map Grid.ofRows
private theorem box19941_17_gram194_right_eq : splitChild? row19941Orientation.signs box19941_17_gram193_left 0 0 4 11 (45816331701842) true = box19941_17_gram194_right := by decide +kernel

private def box19941_17_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram194_left.bind (run row19941Orientation.signs 1 0x43ba))).map Grid.toRows)
private def box19941_17_gram195_run0 : Option (Grid 12) := box19941_17_gram195_run0Rows.map Grid.ofRows
private theorem box19941_17_gram195_run0_eq : (box19941_17_gram194_left.bind (run row19941Orientation.signs 1 0x43ba)) = box19941_17_gram195_run0 := by decide +kernel

private theorem box19941_17_gram195_run : box19941_17_gram194_left.bind (run row19941Orientation.signs 1 0x43ba) = box19941_17_gram195_run0 :=
  box19941_17_gram195_run0_eq

private def box19941_17_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram195_run0 0 0 1 11 (80379861973070) false).map Grid.toRows)
private def box19941_17_gram195_left : Option (Grid 12) := box19941_17_gram195_leftRows.map Grid.ofRows
private theorem box19941_17_gram195_left_eq : splitChild? row19941Orientation.signs box19941_17_gram195_run0 0 0 1 11 (80379861973070) false = box19941_17_gram195_left := by decide +kernel

private def box19941_17_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram195_run0 0 0 1 11 (80379861973070) true).map Grid.toRows)
private def box19941_17_gram195_right : Option (Grid 12) := box19941_17_gram195_rightRows.map Grid.ofRows
private theorem box19941_17_gram195_right_eq : splitChild? row19941Orientation.signs box19941_17_gram195_run0 0 0 1 11 (80379861973070) true = box19941_17_gram195_right := by decide +kernel

private def box19941_17_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram195_left.bind (run row19941Orientation.signs 11 0x10b3b05353b150b1b351534154b3b04354b143b1b051))).map Grid.toRows)
private def box19941_17_gram196_run0 : Option (Grid 12) := box19941_17_gram196_run0Rows.map Grid.ofRows
private theorem box19941_17_gram196_run0_eq : (box19941_17_gram195_left.bind (run row19941Orientation.signs 11 0x10b3b05353b150b1b351534154b3b04354b143b1b051)) = box19941_17_gram196_run0 := by decide +kernel

private theorem box19941_17_gram196_run : box19941_17_gram195_left.bind (run row19941Orientation.signs 11 0x10b3b05353b150b1b351534154b3b04354b143b1b051) = box19941_17_gram196_run0 :=
  box19941_17_gram196_run0_eq

def box19941_17_gram196 : Tree 12 := .close 11 0x10b3b05353b150b1b351534154b3b04354b143b1b051
private theorem box19941_17_gram196_checked : box19941_17_gram196.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram195_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram196_run (by decide +kernel)

private def box19941_17_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram195_right.bind (run row19941Orientation.signs 15 0x605270b4b07370b4b7a3a341b0415041743140314351a5b4a1b454b1b051))).map Grid.toRows)
private def box19941_17_gram197_run0 : Option (Grid 12) := box19941_17_gram197_run0Rows.map Grid.ofRows
private theorem box19941_17_gram197_run0_eq : (box19941_17_gram195_right.bind (run row19941Orientation.signs 15 0x605270b4b07370b4b7a3a341b0415041743140314351a5b4a1b454b1b051)) = box19941_17_gram197_run0 := by decide +kernel

private theorem box19941_17_gram197_run : box19941_17_gram195_right.bind (run row19941Orientation.signs 15 0x605270b4b07370b4b7a3a341b0415041743140314351a5b4a1b454b1b051) = box19941_17_gram197_run0 :=
  box19941_17_gram197_run0_eq

private def box19941_17_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram197_run0 0 0 3 11 (-103422215487223) false).map Grid.toRows)
private def box19941_17_gram197_left : Option (Grid 12) := box19941_17_gram197_leftRows.map Grid.ofRows
private theorem box19941_17_gram197_left_eq : splitChild? row19941Orientation.signs box19941_17_gram197_run0 0 0 3 11 (-103422215487223) false = box19941_17_gram197_left := by decide +kernel

private def box19941_17_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram197_run0 0 0 3 11 (-103422215487223) true).map Grid.toRows)
private def box19941_17_gram197_right : Option (Grid 12) := box19941_17_gram197_rightRows.map Grid.ofRows
private theorem box19941_17_gram197_right_eq : splitChild? row19941Orientation.signs box19941_17_gram197_run0 0 0 3 11 (-103422215487223) true = box19941_17_gram197_right := by decide +kernel

private def box19941_17_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram197_left.bind (run row19941Orientation.signs 32 0xb063b05260525042653242b150b1403163b043b0b2404296b26592659564b054b6a3b0a3a063b653a653956250626052653264b063b0b630637560b4b65464b0b680b6a786946052653250b184b064b0b730a630b6a76375a0b3b0738073a6536532a05195414031632075ba43ba918487b3a5b3a1b381b370b3b0736052653250b184b0b7306320))).map Grid.toRows)
private def box19941_17_gram198_run0 : Option (Grid 12) := box19941_17_gram198_run0Rows.map Grid.ofRows
private theorem box19941_17_gram198_run0_eq : (box19941_17_gram197_left.bind (run row19941Orientation.signs 32 0xb063b05260525042653242b150b1403163b043b0b2404296b26592659564b054b6a3b0a3a063b653a653956250626052653264b063b0b630637560b4b65464b0b680b6a786946052653250b184b064b0b730a630b6a76375a0b3b0738073a6536532a05195414031632075ba43ba918487b3a5b3a1b381b370b3b0736052653250b184b0b7306320)) = box19941_17_gram198_run0 := by decide +kernel

private def box19941_17_gram198_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram198_run0.bind (run row19941Orientation.signs 32 0xb063b05260525042653242b150b1403163b043b0b2404296b26592659564b054b6a3b0a3a063b653a653956250626052653264b063b0b630637560b4b65464b0b680b6a786946052))).map Grid.toRows)
private def box19941_17_gram198_run32 : Option (Grid 12) := box19941_17_gram198_run32Rows.map Grid.ofRows
private theorem box19941_17_gram198_run32_eq : (box19941_17_gram198_run0.bind (run row19941Orientation.signs 32 0xb063b05260525042653242b150b1403163b043b0b2404296b26592659564b054b6a3b0a3a063b653a653956250626052653264b063b0b630637560b4b65464b0b680b6a786946052)) = box19941_17_gram198_run32 := by decide +kernel

private def box19941_17_gram198_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram198_run32.bind (run row19941Orientation.signs 4 0xb063b05260525042))).map Grid.toRows)
private def box19941_17_gram198_run64 : Option (Grid 12) := box19941_17_gram198_run64Rows.map Grid.ofRows
private theorem box19941_17_gram198_run64_eq : (box19941_17_gram198_run32.bind (run row19941Orientation.signs 4 0xb063b05260525042)) = box19941_17_gram198_run64 := by decide +kernel

private theorem box19941_17_gram198_run : box19941_17_gram197_left.bind (run row19941Orientation.signs 68 0xb063b05260525042653242b150b1403163b043b0b2404296b26592659564b054b6a3b0a3a063b653a653956250626052653264b063b0b630637560b4b65464b0b680b6a786946052653250b184b064b0b730a630b6a76375a0b3b0738073a6536532a05195414031632075ba43ba918487b3a5b3a1b381b370b3b0736052653250b184b0b7306320) = box19941_17_gram198_run64 :=
  run_from_eq row19941Orientation.signs 32 36 0xb063b05260525042653242b150b1403163b043b0b2404296b26592659564b054b6a3b0a3a063b653a653956250626052653264b063b0b630637560b4b65464b0b680b6a786946052653250b184b064b0b730a630b6a76375a0b3b0738073a6536532a05195414031632075ba43ba918487b3a5b3a1b381b370b3b0736052653250b184b0b7306320 box19941_17_gram198_run0_eq (run_from_eq row19941Orientation.signs 32 4 0xb063b05260525042653242b150b1403163b043b0b2404296b26592659564b054b6a3b0a3a063b653a653956250626052653264b063b0b630637560b4b65464b0b680b6a786946052 box19941_17_gram198_run32_eq (box19941_17_gram198_run64_eq))

def box19941_17_gram198 : Tree 12 := .close 68 0xb063b05260525042653242b150b1403163b043b0b2404296b26592659564b054b6a3b0a3a063b653a653956250626052653264b063b0b630637560b4b65464b0b680b6a786946052653250b184b064b0b730a630b6a76375a0b3b0738073a6536532a05195414031632075ba43ba918487b3a5b3a1b381b370b3b0736052653250b184b0b7306320
private theorem box19941_17_gram198_checked : box19941_17_gram198.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram197_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram198_run (by decide +kernel)

private def box19941_17_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram197_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_17_gram199_run0 : Option (Grid 12) := box19941_17_gram199_run0Rows.map Grid.ofRows
private theorem box19941_17_gram199_run0_eq : (box19941_17_gram197_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_17_gram199_run0 := by decide +kernel

private theorem box19941_17_gram199_run : box19941_17_gram197_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_17_gram199_run0 :=
  box19941_17_gram199_run0_eq

def box19941_17_gram199 : Tree 12 := .close 1 0xb031
private theorem box19941_17_gram199_checked : box19941_17_gram199.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram197_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram199_run (by decide +kernel)

def box19941_17_gram197 : Tree 12 := .split 15 0x605270b4b07370b4b7a3a341b0415041743140314351a5b4a1b454b1b051 3 11 (-103422215487223) box19941_17_gram198 box19941_17_gram199
private theorem box19941_17_gram197_checked : box19941_17_gram197.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram195_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram197_run box19941_17_gram197_left_eq box19941_17_gram197_right_eq box19941_17_gram198_checked box19941_17_gram199_checked

def box19941_17_gram195 : Tree 12 := .split 1 0x43ba 1 11 (80379861973070) box19941_17_gram196 box19941_17_gram197
private theorem box19941_17_gram195_checked : box19941_17_gram195.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram194_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram195_run box19941_17_gram195_left_eq box19941_17_gram195_right_eq box19941_17_gram196_checked box19941_17_gram197_checked

private def box19941_17_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram194_right.bind (run row19941Orientation.signs 2 0x435154b1))).map Grid.toRows)
private def box19941_17_gram200_run0 : Option (Grid 12) := box19941_17_gram200_run0Rows.map Grid.ofRows
private theorem box19941_17_gram200_run0_eq : (box19941_17_gram194_right.bind (run row19941Orientation.signs 2 0x435154b1)) = box19941_17_gram200_run0 := by decide +kernel

private theorem box19941_17_gram200_run : box19941_17_gram194_right.bind (run row19941Orientation.signs 2 0x435154b1) = box19941_17_gram200_run0 :=
  box19941_17_gram200_run0_eq

private def box19941_17_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram200_run0 0 0 1 11 (80379861973070) false).map Grid.toRows)
private def box19941_17_gram200_left : Option (Grid 12) := box19941_17_gram200_leftRows.map Grid.ofRows
private theorem box19941_17_gram200_left_eq : splitChild? row19941Orientation.signs box19941_17_gram200_run0 0 0 1 11 (80379861973070) false = box19941_17_gram200_left := by decide +kernel

private def box19941_17_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram200_run0 0 0 1 11 (80379861973070) true).map Grid.toRows)
private def box19941_17_gram200_right : Option (Grid 12) := box19941_17_gram200_rightRows.map Grid.ofRows
private theorem box19941_17_gram200_right_eq : splitChild? row19941Orientation.signs box19941_17_gram200_run0 0 0 1 11 (80379861973070) true = box19941_17_gram200_right := by decide +kernel

private def box19941_17_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram200_left.bind (run row19941Orientation.signs 7 0x75baa5b14351b731a1b454b1b341))).map Grid.toRows)
private def box19941_17_gram201_run0 : Option (Grid 12) := box19941_17_gram201_run0Rows.map Grid.ofRows
private theorem box19941_17_gram201_run0_eq : (box19941_17_gram200_left.bind (run row19941Orientation.signs 7 0x75baa5b14351b731a1b454b1b341)) = box19941_17_gram201_run0 := by decide +kernel

private theorem box19941_17_gram201_run : box19941_17_gram200_left.bind (run row19941Orientation.signs 7 0x75baa5b14351b731a1b454b1b341) = box19941_17_gram201_run0 :=
  box19941_17_gram201_run0_eq

private def box19941_17_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram201_run0 0 0 4 11 (57337508458918) false).map Grid.toRows)
private def box19941_17_gram201_left : Option (Grid 12) := box19941_17_gram201_leftRows.map Grid.ofRows
private theorem box19941_17_gram201_left_eq : splitChild? row19941Orientation.signs box19941_17_gram201_run0 0 0 4 11 (57337508458918) false = box19941_17_gram201_left := by decide +kernel

private def box19941_17_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram201_run0 0 0 4 11 (57337508458918) true).map Grid.toRows)
private def box19941_17_gram201_right : Option (Grid 12) := box19941_17_gram201_rightRows.map Grid.ofRows
private theorem box19941_17_gram201_right_eq : splitChild? row19941Orientation.signs box19941_17_gram201_run0 0 0 4 11 (57337508458918) true = box19941_17_gram201_right := by decide +kernel

private def box19941_17_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram201_left.bind (run row19941Orientation.signs 15 0x10b550b4b154b05454b343b1b03143bab0737051b34175ba43ba43b5a5b4))).map Grid.toRows)
private def box19941_17_gram202_run0 : Option (Grid 12) := box19941_17_gram202_run0Rows.map Grid.ofRows
private theorem box19941_17_gram202_run0_eq : (box19941_17_gram201_left.bind (run row19941Orientation.signs 15 0x10b550b4b154b05454b343b1b03143bab0737051b34175ba43ba43b5a5b4)) = box19941_17_gram202_run0 := by decide +kernel

private theorem box19941_17_gram202_run : box19941_17_gram201_left.bind (run row19941Orientation.signs 15 0x10b550b4b154b05454b343b1b03143bab0737051b34175ba43ba43b5a5b4) = box19941_17_gram202_run0 :=
  box19941_17_gram202_run0_eq

def box19941_17_gram202 : Tree 12 := .close 15 0x10b550b4b154b05454b343b1b03143bab0737051b34175ba43ba43b5a5b4
private theorem box19941_17_gram202_checked : box19941_17_gram202.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram201_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram202_run (by decide +kernel)

private def box19941_17_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram201_right.bind (run row19941Orientation.signs 20 0x10b550b4b154b05454b343b1b03143bab0a3a073a3b1a051b34143baa3b5a5b4a3b4a1b454b17051))).map Grid.toRows)
private def box19941_17_gram203_run0 : Option (Grid 12) := box19941_17_gram203_run0Rows.map Grid.ofRows
private theorem box19941_17_gram203_run0_eq : (box19941_17_gram201_right.bind (run row19941Orientation.signs 20 0x10b550b4b154b05454b343b1b03143bab0a3a073a3b1a051b34143baa3b5a5b4a3b4a1b454b17051)) = box19941_17_gram203_run0 := by decide +kernel

private theorem box19941_17_gram203_run : box19941_17_gram201_right.bind (run row19941Orientation.signs 20 0x10b550b4b154b05454b343b1b03143bab0a3a073a3b1a051b34143baa3b5a5b4a3b4a1b454b17051) = box19941_17_gram203_run0 :=
  box19941_17_gram203_run0_eq

def box19941_17_gram203 : Tree 12 := .close 20 0x10b550b4b154b05454b343b1b03143bab0a3a073a3b1a051b34143baa3b5a5b4a3b4a1b454b17051
private theorem box19941_17_gram203_checked : box19941_17_gram203.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram201_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram203_run (by decide +kernel)

def box19941_17_gram201 : Tree 12 := .split 7 0x75baa5b14351b731a1b454b1b341 4 11 (57337508458918) box19941_17_gram202 box19941_17_gram203
private theorem box19941_17_gram201_checked : box19941_17_gram201.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram200_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram201_run box19941_17_gram201_left_eq box19941_17_gram201_right_eq box19941_17_gram202_checked box19941_17_gram203_checked

private def box19941_17_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram200_right.bind (run row19941Orientation.signs 32 0x70b4b07370b140b1b73074ba71ba70b4b073b73074ba70b4b07340b1b73074ba70b4b073b73074ba70b4b0737051b73075ba74bab754b073705175ba74bab75475ba74bab754a34175ba74bab754a5b37453a5b14351a34175baa5b4a1b454b1b051b731))).map Grid.toRows)
private def box19941_17_gram204_run0 : Option (Grid 12) := box19941_17_gram204_run0Rows.map Grid.ofRows
private theorem box19941_17_gram204_run0_eq : (box19941_17_gram200_right.bind (run row19941Orientation.signs 32 0x70b4b07370b140b1b73074ba71ba70b4b073b73074ba70b4b07340b1b73074ba70b4b073b73074ba70b4b0737051b73075ba74bab754b073705175ba74bab75475ba74bab754a34175ba74bab754a5b37453a5b14351a34175baa5b4a1b454b1b051b731)) = box19941_17_gram204_run0 := by decide +kernel

private def box19941_17_gram204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram204_run0.bind (run row19941Orientation.signs 18 0x70b4b07370b140b1b73074ba71ba70b4b073b73074ba70b4b07340b1b73074ba70b4b073))).map Grid.toRows)
private def box19941_17_gram204_run32 : Option (Grid 12) := box19941_17_gram204_run32Rows.map Grid.ofRows
private theorem box19941_17_gram204_run32_eq : (box19941_17_gram204_run0.bind (run row19941Orientation.signs 18 0x70b4b07370b140b1b73074ba71ba70b4b073b73074ba70b4b07340b1b73074ba70b4b073)) = box19941_17_gram204_run32 := by decide +kernel

private theorem box19941_17_gram204_run : box19941_17_gram200_right.bind (run row19941Orientation.signs 50 0x70b4b07370b140b1b73074ba71ba70b4b073b73074ba70b4b07340b1b73074ba70b4b073b73074ba70b4b0737051b73075ba74bab754b073705175ba74bab75475ba74bab754a34175ba74bab754a5b37453a5b14351a34175baa5b4a1b454b1b051b731) = box19941_17_gram204_run32 :=
  run_from_eq row19941Orientation.signs 32 18 0x70b4b07370b140b1b73074ba71ba70b4b073b73074ba70b4b07340b1b73074ba70b4b073b73074ba70b4b0737051b73075ba74bab754b073705175ba74bab75475ba74bab754a34175ba74bab754a5b37453a5b14351a34175baa5b4a1b454b1b051b731 box19941_17_gram204_run0_eq (box19941_17_gram204_run32_eq)

private def box19941_17_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram204_run32 0 0 3 11 (-103422215487223) false).map Grid.toRows)
private def box19941_17_gram204_left : Option (Grid 12) := box19941_17_gram204_leftRows.map Grid.ofRows
private theorem box19941_17_gram204_left_eq : splitChild? row19941Orientation.signs box19941_17_gram204_run32 0 0 3 11 (-103422215487223) false = box19941_17_gram204_left := by decide +kernel

private def box19941_17_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram204_run32 0 0 3 11 (-103422215487223) true).map Grid.toRows)
private def box19941_17_gram204_right : Option (Grid 12) := box19941_17_gram204_rightRows.map Grid.ofRows
private theorem box19941_17_gram204_right_eq : splitChild? row19941Orientation.signs box19941_17_gram204_run32 0 0 3 11 (-103422215487223) true = box19941_17_gram204_right := by decide +kernel

private def box19941_17_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram204_left.bind (run row19941Orientation.signs 32 0x869464b0b680869464b0b680869464b0b680869464b0b680869464b0b680b6a78694a653653284b064b06320b6a78073a65360526532b6716320612087b36052653250b140b1b7306320a5b381b370b3b073605250b1))).map Grid.toRows)
private def box19941_17_gram205_run0 : Option (Grid 12) := box19941_17_gram205_run0Rows.map Grid.ofRows
private theorem box19941_17_gram205_run0_eq : (box19941_17_gram204_left.bind (run row19941Orientation.signs 32 0x869464b0b680869464b0b680869464b0b680869464b0b680869464b0b680b6a78694a653653284b064b06320b6a78073a65360526532b6716320612087b36052653250b140b1b7306320a5b381b370b3b073605250b1)) = box19941_17_gram205_run0 := by decide +kernel

private def box19941_17_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram205_run0.bind (run row19941Orientation.signs 11 0x869464b0b680869464b0b680869464b0b680869464b0))).map Grid.toRows)
private def box19941_17_gram205_run32 : Option (Grid 12) := box19941_17_gram205_run32Rows.map Grid.ofRows
private theorem box19941_17_gram205_run32_eq : (box19941_17_gram205_run0.bind (run row19941Orientation.signs 11 0x869464b0b680869464b0b680869464b0b680869464b0)) = box19941_17_gram205_run32 := by decide +kernel

private theorem box19941_17_gram205_run : box19941_17_gram204_left.bind (run row19941Orientation.signs 43 0x869464b0b680869464b0b680869464b0b680869464b0b680869464b0b680b6a78694a653653284b064b06320b6a78073a65360526532b6716320612087b36052653250b140b1b7306320a5b381b370b3b073605250b1) = box19941_17_gram205_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0x869464b0b680869464b0b680869464b0b680869464b0b680869464b0b680b6a78694a653653284b064b06320b6a78073a65360526532b6716320612087b36052653250b140b1b7306320a5b381b370b3b073605250b1 box19941_17_gram205_run0_eq (box19941_17_gram205_run32_eq)

private def box19941_17_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram205_run32 0 0 4 11 (57337508458918) false).map Grid.toRows)
private def box19941_17_gram205_left : Option (Grid 12) := box19941_17_gram205_leftRows.map Grid.ofRows
private theorem box19941_17_gram205_left_eq : splitChild? row19941Orientation.signs box19941_17_gram205_run32 0 0 4 11 (57337508458918) false = box19941_17_gram205_left := by decide +kernel

private def box19941_17_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram205_run32 0 0 4 11 (57337508458918) true).map Grid.toRows)
private def box19941_17_gram205_right : Option (Grid 12) := box19941_17_gram205_rightRows.map Grid.ofRows
private theorem box19941_17_gram205_right_eq : splitChild? row19941Orientation.signs box19941_17_gram205_run32 0 0 4 11 (57337508458918) true = box19941_17_gram205_right := by decide +kernel

private def box19941_17_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram205_left.bind (run row19941Orientation.signs 32 0x809480b3b06390626052653250b140b1b6a1b05184b063b09265906561b460b49564b054b6a3b063a653506261526052653295719541a34164b063b0b630a1b460b49184b65454b184b064b0b680))).map Grid.toRows)
private def box19941_17_gram206_run0 : Option (Grid 12) := box19941_17_gram206_run0Rows.map Grid.ofRows
private theorem box19941_17_gram206_run0_eq : (box19941_17_gram205_left.bind (run row19941Orientation.signs 32 0x809480b3b06390626052653250b140b1b6a1b05184b063b09265906561b460b49564b054b6a3b063a653506261526052653295719541a34164b063b0b630a1b460b49184b65454b184b064b0b680)) = box19941_17_gram206_run0 := by decide +kernel

private def box19941_17_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram206_run0.bind (run row19941Orientation.signs 7 0x809480b3b06390626052653250b1))).map Grid.toRows)
private def box19941_17_gram206_run32 : Option (Grid 12) := box19941_17_gram206_run32Rows.map Grid.ofRows
private theorem box19941_17_gram206_run32_eq : (box19941_17_gram206_run0.bind (run row19941Orientation.signs 7 0x809480b3b06390626052653250b1)) = box19941_17_gram206_run32 := by decide +kernel

private theorem box19941_17_gram206_run : box19941_17_gram205_left.bind (run row19941Orientation.signs 39 0x809480b3b06390626052653250b140b1b6a1b05184b063b09265906561b460b49564b054b6a3b063a653506261526052653295719541a34164b063b0b630a1b460b49184b65454b184b064b0b680) = box19941_17_gram206_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x809480b3b06390626052653250b140b1b6a1b05184b063b09265906561b460b49564b054b6a3b063a653506261526052653295719541a34164b063b0b630a1b460b49184b65454b184b064b0b680 box19941_17_gram206_run0_eq (box19941_17_gram206_run32_eq)

def box19941_17_gram206 : Tree 12 := .close 39 0x809480b3b06390626052653250b140b1b6a1b05184b063b09265906561b460b49564b054b6a3b063a653506261526052653295719541a34164b063b0b630a1b460b49184b65454b184b064b0b680
private theorem box19941_17_gram206_checked : box19941_17_gram206.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram205_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram206_run (by decide +kernel)

private def box19941_17_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram205_right.bind (run row19941Orientation.signs 32 0xb1a661a5a165a6b461b4b654a563a6536152653264b1b6a1a34163b061b0b630b6a7637561b460b4b754a6b175b1b6a1b680612075ba74ba71baa5b4a1b461b460b4869454b140b184b0))).map Grid.toRows)
private def box19941_17_gram207_run0 : Option (Grid 12) := box19941_17_gram207_run0Rows.map Grid.ofRows
private theorem box19941_17_gram207_run0_eq : (box19941_17_gram205_right.bind (run row19941Orientation.signs 32 0xb1a661a5a165a6b461b4b654a563a6536152653264b1b6a1a34163b061b0b630b6a7637561b460b4b754a6b175b1b6a1b680612075ba74ba71baa5b4a1b461b460b4869454b140b184b0)) = box19941_17_gram207_run0 := by decide +kernel

private def box19941_17_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram207_run0.bind (run row19941Orientation.signs 5 0xb1a661a5a165a6b461b4))).map Grid.toRows)
private def box19941_17_gram207_run32 : Option (Grid 12) := box19941_17_gram207_run32Rows.map Grid.ofRows
private theorem box19941_17_gram207_run32_eq : (box19941_17_gram207_run0.bind (run row19941Orientation.signs 5 0xb1a661a5a165a6b461b4)) = box19941_17_gram207_run32 := by decide +kernel

private theorem box19941_17_gram207_run : box19941_17_gram205_right.bind (run row19941Orientation.signs 37 0xb1a661a5a165a6b461b4b654a563a6536152653264b1b6a1a34163b061b0b630b6a7637561b460b4b754a6b175b1b6a1b680612075ba74ba71baa5b4a1b461b460b4869454b140b184b0) = box19941_17_gram207_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0xb1a661a5a165a6b461b4b654a563a6536152653264b1b6a1a34163b061b0b630b6a7637561b460b4b754a6b175b1b6a1b680612075ba74ba71baa5b4a1b461b460b4869454b140b184b0 box19941_17_gram207_run0_eq (box19941_17_gram207_run32_eq)

def box19941_17_gram207 : Tree 12 := .close 37 0xb1a661a5a165a6b461b4b654a563a6536152653264b1b6a1a34163b061b0b630b6a7637561b460b4b754a6b175b1b6a1b680612075ba74ba71baa5b4a1b461b460b4869454b140b184b0
private theorem box19941_17_gram207_checked : box19941_17_gram207.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram205_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram207_run (by decide +kernel)

def box19941_17_gram205 : Tree 12 := .split 43 0x869464b0b680869464b0b680869464b0b680869464b0b680869464b0b680b6a78694a653653284b064b06320b6a78073a65360526532b6716320612087b36052653250b140b1b7306320a5b381b370b3b073605250b1 4 11 (57337508458918) box19941_17_gram206 box19941_17_gram207
private theorem box19941_17_gram205_checked : box19941_17_gram205.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram204_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram205_run box19941_17_gram205_left_eq box19941_17_gram205_right_eq box19941_17_gram206_checked box19941_17_gram207_checked

private def box19941_17_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram204_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_17_gram208_run0 : Option (Grid 12) := box19941_17_gram208_run0Rows.map Grid.ofRows
private theorem box19941_17_gram208_run0_eq : (box19941_17_gram204_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_17_gram208_run0 := by decide +kernel

private theorem box19941_17_gram208_run : box19941_17_gram204_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_17_gram208_run0 :=
  box19941_17_gram208_run0_eq

def box19941_17_gram208 : Tree 12 := .close 1 0xb031
private theorem box19941_17_gram208_checked : box19941_17_gram208.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram204_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram208_run (by decide +kernel)

def box19941_17_gram204 : Tree 12 := .split 50 0x70b4b07370b140b1b73074ba71ba70b4b073b73074ba70b4b07340b1b73074ba70b4b073b73074ba70b4b0737051b73075ba74bab754b073705175ba74bab75475ba74bab754a34175ba74bab754a5b37453a5b14351a34175baa5b4a1b454b1b051b731 3 11 (-103422215487223) box19941_17_gram205 box19941_17_gram208
private theorem box19941_17_gram204_checked : box19941_17_gram204.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram200_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram204_run box19941_17_gram204_left_eq box19941_17_gram204_right_eq box19941_17_gram205_checked box19941_17_gram208_checked

def box19941_17_gram200 : Tree 12 := .split 2 0x435154b1 1 11 (80379861973070) box19941_17_gram201 box19941_17_gram204
private theorem box19941_17_gram200_checked : box19941_17_gram200.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram194_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram200_run box19941_17_gram200_left_eq box19941_17_gram200_right_eq box19941_17_gram201_checked box19941_17_gram204_checked

def box19941_17_gram194 : Tree 12 := .split 0 0x0 4 11 (45816331701842) box19941_17_gram195 box19941_17_gram200
private theorem box19941_17_gram194_checked : box19941_17_gram194.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram193_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram194_run box19941_17_gram194_left_eq box19941_17_gram194_right_eq box19941_17_gram195_checked box19941_17_gram200_checked

private def box19941_17_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram193_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b231))).map Grid.toRows)
private def box19941_17_gram209_run0 : Option (Grid 12) := box19941_17_gram209_run0Rows.map Grid.ofRows
private theorem box19941_17_gram209_run0_eq : (box19941_17_gram193_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b231)) = box19941_17_gram209_run0 := by decide +kernel

private theorem box19941_17_gram209_run : box19941_17_gram193_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b231) = box19941_17_gram209_run0 :=
  box19941_17_gram209_run0_eq

def box19941_17_gram209 : Tree 12 := .close 4 0x21b3b25353b1b231
private theorem box19941_17_gram209_checked : box19941_17_gram209.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram193_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram209_run (by decide +kernel)

def box19941_17_gram193 : Tree 12 := .split 1 0xb251 3 11 (-91901038730147) box19941_17_gram194 box19941_17_gram209
private theorem box19941_17_gram193_checked : box19941_17_gram193.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram192_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram193_run box19941_17_gram193_left_eq box19941_17_gram193_right_eq box19941_17_gram194_checked box19941_17_gram209_checked

private def box19941_17_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram192_right.bind (run row19941Orientation.signs 8 0xa3414351a2b5a1b4b25354b1b251b051))).map Grid.toRows)
private def box19941_17_gram210_run0 : Option (Grid 12) := box19941_17_gram210_run0Rows.map Grid.ofRows
private theorem box19941_17_gram210_run0_eq : (box19941_17_gram192_right.bind (run row19941Orientation.signs 8 0xa3414351a2b5a1b4b25354b1b251b051)) = box19941_17_gram210_run0 := by decide +kernel

private theorem box19941_17_gram210_run : box19941_17_gram192_right.bind (run row19941Orientation.signs 8 0xa3414351a2b5a1b4b25354b1b251b051) = box19941_17_gram210_run0 :=
  box19941_17_gram210_run0_eq

private def box19941_17_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram210_run0 0 0 3 11 (-91901038730147) false).map Grid.toRows)
private def box19941_17_gram210_left : Option (Grid 12) := box19941_17_gram210_leftRows.map Grid.ofRows
private theorem box19941_17_gram210_left_eq : splitChild? row19941Orientation.signs box19941_17_gram210_run0 0 0 3 11 (-91901038730147) false = box19941_17_gram210_left := by decide +kernel

private def box19941_17_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram210_run0 0 0 3 11 (-91901038730147) true).map Grid.toRows)
private def box19941_17_gram210_right : Option (Grid 12) := box19941_17_gram210_rightRows.map Grid.ofRows
private theorem box19941_17_gram210_right_eq : splitChild? row19941Orientation.signs box19941_17_gram210_run0 0 0 3 11 (-91901038730147) true = box19941_17_gram210_right := by decide +kernel

private def box19941_17_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram210_left.bind (run row19941Orientation.signs 2 0x81b3b731))).map Grid.toRows)
private def box19941_17_gram211_run0 : Option (Grid 12) := box19941_17_gram211_run0Rows.map Grid.ofRows
private theorem box19941_17_gram211_run0_eq : (box19941_17_gram210_left.bind (run row19941Orientation.signs 2 0x81b3b731)) = box19941_17_gram211_run0 := by decide +kernel

private theorem box19941_17_gram211_run : box19941_17_gram210_left.bind (run row19941Orientation.signs 2 0x81b3b731) = box19941_17_gram211_run0 :=
  box19941_17_gram211_run0_eq

private def box19941_17_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram211_run0 0 0 4 11 (45816331701842) false).map Grid.toRows)
private def box19941_17_gram211_left : Option (Grid 12) := box19941_17_gram211_leftRows.map Grid.ofRows
private theorem box19941_17_gram211_left_eq : splitChild? row19941Orientation.signs box19941_17_gram211_run0 0 0 4 11 (45816331701842) false = box19941_17_gram211_left := by decide +kernel

private def box19941_17_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram211_run0 0 0 4 11 (45816331701842) true).map Grid.toRows)
private def box19941_17_gram211_right : Option (Grid 12) := box19941_17_gram211_rightRows.map Grid.ofRows
private theorem box19941_17_gram211_right_eq : splitChild? row19941Orientation.signs box19941_17_gram211_run0 0 0 4 11 (45816331701842) true = box19941_17_gram211_right := by decide +kernel

private def box19941_17_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram211_left.bind (run row19941Orientation.signs 32 0xb6719541612060b4605284b0b6a750b49184a6326320b7a3a25360526532a671a341b0415041403184b063206120a2b3a24360524351a341b0415041a5314231403143baa1b454b1))).map Grid.toRows)
private def box19941_17_gram212_run0 : Option (Grid 12) := box19941_17_gram212_run0Rows.map Grid.ofRows
private theorem box19941_17_gram212_run0_eq : (box19941_17_gram211_left.bind (run row19941Orientation.signs 32 0xb6719541612060b4605284b0b6a750b49184a6326320b7a3a25360526532a671a341b0415041403184b063206120a2b3a24360524351a341b0415041a5314231403143baa1b454b1)) = box19941_17_gram212_run0 := by decide +kernel

private def box19941_17_gram212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram212_run0.bind (run row19941Orientation.signs 4 0xb6719541612060b4))).map Grid.toRows)
private def box19941_17_gram212_run32 : Option (Grid 12) := box19941_17_gram212_run32Rows.map Grid.ofRows
private theorem box19941_17_gram212_run32_eq : (box19941_17_gram212_run0.bind (run row19941Orientation.signs 4 0xb6719541612060b4)) = box19941_17_gram212_run32 := by decide +kernel

private theorem box19941_17_gram212_run : box19941_17_gram211_left.bind (run row19941Orientation.signs 36 0xb6719541612060b4605284b0b6a750b49184a6326320b7a3a25360526532a671a341b0415041403184b063206120a2b3a24360524351a341b0415041a5314231403143baa1b454b1) = box19941_17_gram212_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0xb6719541612060b4605284b0b6a750b49184a6326320b7a3a25360526532a671a341b0415041403184b063206120a2b3a24360524351a341b0415041a5314231403143baa1b454b1 box19941_17_gram212_run0_eq (box19941_17_gram212_run32_eq)

private def box19941_17_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram212_run32 0 0 1 11 (103422215487222) false).map Grid.toRows)
private def box19941_17_gram212_left : Option (Grid 12) := box19941_17_gram212_leftRows.map Grid.ofRows
private theorem box19941_17_gram212_left_eq : splitChild? row19941Orientation.signs box19941_17_gram212_run32 0 0 1 11 (103422215487222) false = box19941_17_gram212_left := by decide +kernel

private def box19941_17_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram212_run32 0 0 1 11 (103422215487222) true).map Grid.toRows)
private def box19941_17_gram212_right : Option (Grid 12) := box19941_17_gram212_rightRows.map Grid.ofRows
private theorem box19941_17_gram212_right_eq : splitChild? row19941Orientation.signs box19941_17_gram212_run32 0 0 1 11 (103422215487222) true = box19941_17_gram212_right := by decide +kernel

private def box19941_17_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram212_left.bind (run row19941Orientation.signs 26 0x429642b592659564b2a3a26365329571a34164b063b0b63060b4b65495436532435164b0b68063208694605254b150b1b05164b0))).map Grid.toRows)
private def box19941_17_gram213_run0 : Option (Grid 12) := box19941_17_gram213_run0Rows.map Grid.ofRows
private theorem box19941_17_gram213_run0_eq : (box19941_17_gram212_left.bind (run row19941Orientation.signs 26 0x429642b592659564b2a3a26365329571a34164b063b0b63060b4b65495436532435164b0b68063208694605254b150b1b05164b0)) = box19941_17_gram213_run0 := by decide +kernel

private theorem box19941_17_gram213_run : box19941_17_gram212_left.bind (run row19941Orientation.signs 26 0x429642b592659564b2a3a26365329571a34164b063b0b63060b4b65495436532435164b0b68063208694605254b150b1b05164b0) = box19941_17_gram213_run0 :=
  box19941_17_gram213_run0_eq

def box19941_17_gram213 : Tree 12 := .close 26 0x429642b592659564b2a3a26365329571a34164b063b0b63060b4b65495436532435164b0b68063208694605254b150b1b05164b0
private theorem box19941_17_gram213_checked : box19941_17_gram213.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram212_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram213_run (by decide +kernel)

private def box19941_17_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram212_right.bind (run row19941Orientation.signs 31 0x206560b450b4b6a365a3b0a3a063a653506260526532a341534164b063b0b630b620a1b4a0b460b4a5b3a0436052a5b154b143b150b1b671b051b041b731))).map Grid.toRows)
private def box19941_17_gram214_run0 : Option (Grid 12) := box19941_17_gram214_run0Rows.map Grid.ofRows
private theorem box19941_17_gram214_run0_eq : (box19941_17_gram212_right.bind (run row19941Orientation.signs 31 0x206560b450b4b6a365a3b0a3a063a653506260526532a341534164b063b0b630b620a1b4a0b460b4a5b3a0436052a5b154b143b150b1b671b051b041b731)) = box19941_17_gram214_run0 := by decide +kernel

private theorem box19941_17_gram214_run : box19941_17_gram212_right.bind (run row19941Orientation.signs 31 0x206560b450b4b6a365a3b0a3a063a653506260526532a341534164b063b0b630b620a1b4a0b460b4a5b3a0436052a5b154b143b150b1b671b051b041b731) = box19941_17_gram214_run0 :=
  box19941_17_gram214_run0_eq

def box19941_17_gram214 : Tree 12 := .close 31 0x206560b450b4b6a365a3b0a3a063a653506260526532a341534164b063b0b630b620a1b4a0b460b4a5b3a0436052a5b154b143b150b1b671b051b041b731
private theorem box19941_17_gram214_checked : box19941_17_gram214.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram212_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram214_run (by decide +kernel)

def box19941_17_gram212 : Tree 12 := .split 36 0xb6719541612060b4605284b0b6a750b49184a6326320b7a3a25360526532a671a341b0415041403184b063206120a2b3a24360524351a341b0415041a5314231403143baa1b454b1 1 11 (103422215487222) box19941_17_gram213 box19941_17_gram214
private theorem box19941_17_gram212_checked : box19941_17_gram212.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram211_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram212_run box19941_17_gram212_left_eq box19941_17_gram212_right_eq box19941_17_gram213_checked box19941_17_gram214_checked

private def box19941_17_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram211_right.bind (run row19941Orientation.signs 5 0xb07370b4403174ba43ba))).map Grid.toRows)
private def box19941_17_gram215_run0 : Option (Grid 12) := box19941_17_gram215_run0Rows.map Grid.ofRows
private theorem box19941_17_gram215_run0_eq : (box19941_17_gram211_right.bind (run row19941Orientation.signs 5 0xb07370b4403174ba43ba)) = box19941_17_gram215_run0 := by decide +kernel

private theorem box19941_17_gram215_run : box19941_17_gram211_right.bind (run row19941Orientation.signs 5 0xb07370b4403174ba43ba) = box19941_17_gram215_run0 :=
  box19941_17_gram215_run0_eq

private def box19941_17_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram215_run0 0 0 1 11 (103422215487222) false).map Grid.toRows)
private def box19941_17_gram215_left : Option (Grid 12) := box19941_17_gram215_leftRows.map Grid.ofRows
private theorem box19941_17_gram215_left_eq : splitChild? row19941Orientation.signs box19941_17_gram215_run0 0 0 1 11 (103422215487222) false = box19941_17_gram215_left := by decide +kernel

private def box19941_17_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram215_run0 0 0 1 11 (103422215487222) true).map Grid.toRows)
private def box19941_17_gram215_right : Option (Grid 12) := box19941_17_gram215_rightRows.map Grid.ofRows
private theorem box19941_17_gram215_right_eq : splitChild? row19941Orientation.signs box19941_17_gram215_run0 0 0 1 11 (103422215487222) true = box19941_17_gram215_right := by decide +kernel

private def box19941_17_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram215_left.bind (run row19941Orientation.signs 25 0x70b4b0736052653274bab730632070b4b073605250b1a341b73074ba70b4b0734351b73074baa5b4a1b470b454b1b051b731))).map Grid.toRows)
private def box19941_17_gram216_run0 : Option (Grid 12) := box19941_17_gram216_run0Rows.map Grid.ofRows
private theorem box19941_17_gram216_run0_eq : (box19941_17_gram215_left.bind (run row19941Orientation.signs 25 0x70b4b0736052653274bab730632070b4b073605250b1a341b73074ba70b4b0734351b73074baa5b4a1b470b454b1b051b731)) = box19941_17_gram216_run0 := by decide +kernel

private theorem box19941_17_gram216_run : box19941_17_gram215_left.bind (run row19941Orientation.signs 25 0x70b4b0736052653274bab730632070b4b073605250b1a341b73074ba70b4b0734351b73074baa5b4a1b470b454b1b051b731) = box19941_17_gram216_run0 :=
  box19941_17_gram216_run0_eq

private def box19941_17_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram216_run0 0 0 3 11 (-103422215487223) false).map Grid.toRows)
private def box19941_17_gram216_left : Option (Grid 12) := box19941_17_gram216_leftRows.map Grid.ofRows
private theorem box19941_17_gram216_left_eq : splitChild? row19941Orientation.signs box19941_17_gram216_run0 0 0 3 11 (-103422215487223) false = box19941_17_gram216_left := by decide +kernel

private def box19941_17_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram216_run0 0 0 3 11 (-103422215487223) true).map Grid.toRows)
private def box19941_17_gram216_right : Option (Grid 12) := box19941_17_gram216_rightRows.map Grid.ofRows
private theorem box19941_17_gram216_right_eq : splitChild? row19941Orientation.signs box19941_17_gram216_run0 0 0 3 11 (-103422215487223) true = box19941_17_gram216_right := by decide +kernel

private def box19941_17_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram216_left.bind (run row19941Orientation.signs 32 0x605265b150b1603163b061baa1b561b5b654b6a3a563b063a653653264b063b0b63060b4b65464b0b680869464b0b680869464b0b680b6a78694a6536052653284b064b06320b6a78073a653605250b1b6714031612043ba87b3a5b370b3b073b731))).map Grid.toRows)
private def box19941_17_gram217_run0 : Option (Grid 12) := box19941_17_gram217_run0Rows.map Grid.ofRows
private theorem box19941_17_gram217_run0_eq : (box19941_17_gram216_left.bind (run row19941Orientation.signs 32 0x605265b150b1603163b061baa1b561b5b654b6a3a563b063a653653264b063b0b63060b4b65464b0b680869464b0b680869464b0b680b6a78694a6536052653284b064b06320b6a78073a653605250b1b6714031612043ba87b3a5b370b3b073b731)) = box19941_17_gram217_run0 := by decide +kernel

private def box19941_17_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram217_run0.bind (run row19941Orientation.signs 17 0x605265b150b1603163b061baa1b561b5b654b6a3a563b063a653653264b063b0b630))).map Grid.toRows)
private def box19941_17_gram217_run32 : Option (Grid 12) := box19941_17_gram217_run32Rows.map Grid.ofRows
private theorem box19941_17_gram217_run32_eq : (box19941_17_gram217_run0.bind (run row19941Orientation.signs 17 0x605265b150b1603163b061baa1b561b5b654b6a3a563b063a653653264b063b0b630)) = box19941_17_gram217_run32 := by decide +kernel

private theorem box19941_17_gram217_run : box19941_17_gram216_left.bind (run row19941Orientation.signs 49 0x605265b150b1603163b061baa1b561b5b654b6a3a563b063a653653264b063b0b63060b4b65464b0b680869464b0b680869464b0b680b6a78694a6536052653284b064b06320b6a78073a653605250b1b6714031612043ba87b3a5b370b3b073b731) = box19941_17_gram217_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0x605265b150b1603163b061baa1b561b5b654b6a3a563b063a653653264b063b0b63060b4b65464b0b680869464b0b680869464b0b680b6a78694a6536052653284b064b06320b6a78073a653605250b1b6714031612043ba87b3a5b370b3b073b731 box19941_17_gram217_run0_eq (box19941_17_gram217_run32_eq)

def box19941_17_gram217 : Tree 12 := .close 49 0x605265b150b1603163b061baa1b561b5b654b6a3a563b063a653653264b063b0b63060b4b65464b0b680869464b0b680869464b0b680b6a78694a6536052653284b064b06320b6a78073a653605250b1b6714031612043ba87b3a5b370b3b073b731
private theorem box19941_17_gram217_checked : box19941_17_gram217.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram216_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram217_run (by decide +kernel)

private def box19941_17_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram216_right.bind (run row19941Orientation.signs 22 0xa36263b063203210b6a721b5a2b3a653b253536260526532603250b1b73021306320321021b5a5b3b073b253))).map Grid.toRows)
private def box19941_17_gram218_run0 : Option (Grid 12) := box19941_17_gram218_run0Rows.map Grid.ofRows
private theorem box19941_17_gram218_run0_eq : (box19941_17_gram216_right.bind (run row19941Orientation.signs 22 0xa36263b063203210b6a721b5a2b3a653b253536260526532603250b1b73021306320321021b5a5b3b073b253)) = box19941_17_gram218_run0 := by decide +kernel

private theorem box19941_17_gram218_run : box19941_17_gram216_right.bind (run row19941Orientation.signs 22 0xa36263b063203210b6a721b5a2b3a653b253536260526532603250b1b73021306320321021b5a5b3b073b253) = box19941_17_gram218_run0 :=
  box19941_17_gram218_run0_eq

def box19941_17_gram218 : Tree 12 := .close 22 0xa36263b063203210b6a721b5a2b3a653b253536260526532603250b1b73021306320321021b5a5b3b073b253
private theorem box19941_17_gram218_checked : box19941_17_gram218.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram216_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram218_run (by decide +kernel)

def box19941_17_gram216 : Tree 12 := .split 25 0x70b4b0736052653274bab730632070b4b073605250b1a341b73074ba70b4b0734351b73074baa5b4a1b470b454b1b051b731 3 11 (-103422215487223) box19941_17_gram217 box19941_17_gram218
private theorem box19941_17_gram216_checked : box19941_17_gram216.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram215_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram216_run box19941_17_gram216_left_eq box19941_17_gram216_right_eq box19941_17_gram217_checked box19941_17_gram218_checked

private def box19941_17_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram215_right.bind (run row19941Orientation.signs 17 0x6052a653653250b1a3416320b0736052708143515041a5b4a1b487b381b354b1b051))).map Grid.toRows)
private def box19941_17_gram219_run0 : Option (Grid 12) := box19941_17_gram219_run0Rows.map Grid.ofRows
private theorem box19941_17_gram219_run0_eq : (box19941_17_gram215_right.bind (run row19941Orientation.signs 17 0x6052a653653250b1a3416320b0736052708143515041a5b4a1b487b381b354b1b051)) = box19941_17_gram219_run0 := by decide +kernel

private theorem box19941_17_gram219_run : box19941_17_gram215_right.bind (run row19941Orientation.signs 17 0x6052a653653250b1a3416320b0736052708143515041a5b4a1b487b381b354b1b051) = box19941_17_gram219_run0 :=
  box19941_17_gram219_run0_eq

private def box19941_17_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram219_run0 0 0 3 11 (-103422215487223) false).map Grid.toRows)
private def box19941_17_gram219_left : Option (Grid 12) := box19941_17_gram219_leftRows.map Grid.ofRows
private theorem box19941_17_gram219_left_eq : splitChild? row19941Orientation.signs box19941_17_gram219_run0 0 0 3 11 (-103422215487223) false = box19941_17_gram219_left := by decide +kernel

private def box19941_17_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram219_run0 0 0 3 11 (-103422215487223) true).map Grid.toRows)
private def box19941_17_gram219_right : Option (Grid 12) := box19941_17_gram219_rightRows.map Grid.ofRows
private theorem box19941_17_gram219_right_eq : splitChild? row19941Orientation.signs box19941_17_gram219_run0 0 0 3 11 (-103422215487223) true = box19941_17_gram219_right := by decide +kernel

private def box19941_17_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram219_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_17_gram220_run0 : Option (Grid 12) := box19941_17_gram220_run0Rows.map Grid.ofRows
private theorem box19941_17_gram220_run0_eq : (box19941_17_gram219_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_17_gram220_run0 := by decide +kernel

private theorem box19941_17_gram220_run : box19941_17_gram219_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_17_gram220_run0 :=
  box19941_17_gram220_run0_eq

def box19941_17_gram220 : Tree 12 := .close 1 0xb031
private theorem box19941_17_gram220_checked : box19941_17_gram220.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram219_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram220_run (by decide +kernel)

private def box19941_17_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram219_right.bind (run row19941Orientation.signs 29 0xa073a043a36263b0a2b360b3b6323210b6a7a632213063203210a27672536052a63250b1b730213063203210a27621b5a2b372b370b3b073b253))).map Grid.toRows)
private def box19941_17_gram221_run0 : Option (Grid 12) := box19941_17_gram221_run0Rows.map Grid.ofRows
private theorem box19941_17_gram221_run0_eq : (box19941_17_gram219_right.bind (run row19941Orientation.signs 29 0xa073a043a36263b0a2b360b3b6323210b6a7a632213063203210a27672536052a63250b1b730213063203210a27621b5a2b372b370b3b073b253)) = box19941_17_gram221_run0 := by decide +kernel

private theorem box19941_17_gram221_run : box19941_17_gram219_right.bind (run row19941Orientation.signs 29 0xa073a043a36263b0a2b360b3b6323210b6a7a632213063203210a27672536052a63250b1b730213063203210a27621b5a2b372b370b3b073b253) = box19941_17_gram221_run0 :=
  box19941_17_gram221_run0_eq

def box19941_17_gram221 : Tree 12 := .close 29 0xa073a043a36263b0a2b360b3b6323210b6a7a632213063203210a27672536052a63250b1b730213063203210a27621b5a2b372b370b3b073b253
private theorem box19941_17_gram221_checked : box19941_17_gram221.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram219_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram221_run (by decide +kernel)

def box19941_17_gram219 : Tree 12 := .split 17 0x6052a653653250b1a3416320b0736052708143515041a5b4a1b487b381b354b1b051 3 11 (-103422215487223) box19941_17_gram220 box19941_17_gram221
private theorem box19941_17_gram219_checked : box19941_17_gram219.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram215_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram219_run box19941_17_gram219_left_eq box19941_17_gram219_right_eq box19941_17_gram220_checked box19941_17_gram221_checked

def box19941_17_gram215 : Tree 12 := .split 5 0xb07370b4403174ba43ba 1 11 (103422215487222) box19941_17_gram216 box19941_17_gram219
private theorem box19941_17_gram215_checked : box19941_17_gram215.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram211_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram215_run box19941_17_gram215_left_eq box19941_17_gram215_right_eq box19941_17_gram216_checked box19941_17_gram219_checked

def box19941_17_gram211 : Tree 12 := .split 2 0x81b3b731 4 11 (45816331701842) box19941_17_gram212 box19941_17_gram215
private theorem box19941_17_gram211_checked : box19941_17_gram211.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram210_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram211_run box19941_17_gram211_left_eq box19941_17_gram211_right_eq box19941_17_gram212_checked box19941_17_gram215_checked

private def box19941_17_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram210_right.bind (run row19941Orientation.signs 26 0x327663a5a5b4a5b372b3a653b25353626532a3516320321021b5a5b3b25353626052a5326532502121306320321021b5a2b3b253))).map Grid.toRows)
private def box19941_17_gram222_run0 : Option (Grid 12) := box19941_17_gram222_run0Rows.map Grid.ofRows
private theorem box19941_17_gram222_run0_eq : (box19941_17_gram210_right.bind (run row19941Orientation.signs 26 0x327663a5a5b4a5b372b3a653b25353626532a3516320321021b5a5b3b25353626052a5326532502121306320321021b5a2b3b253)) = box19941_17_gram222_run0 := by decide +kernel

private theorem box19941_17_gram222_run : box19941_17_gram210_right.bind (run row19941Orientation.signs 26 0x327663a5a5b4a5b372b3a653b25353626532a3516320321021b5a5b3b25353626052a5326532502121306320321021b5a2b3b253) = box19941_17_gram222_run0 :=
  box19941_17_gram222_run0_eq

def box19941_17_gram222 : Tree 12 := .close 26 0x327663a5a5b4a5b372b3a653b25353626532a3516320321021b5a5b3b25353626052a5326532502121306320321021b5a2b3b253
private theorem box19941_17_gram222_checked : box19941_17_gram222.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram210_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram222_run (by decide +kernel)

def box19941_17_gram210 : Tree 12 := .split 8 0xa3414351a2b5a1b4b25354b1b251b051 3 11 (-91901038730147) box19941_17_gram211 box19941_17_gram222
private theorem box19941_17_gram210_checked : box19941_17_gram210.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram192_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram210_run box19941_17_gram210_left_eq box19941_17_gram210_right_eq box19941_17_gram211_checked box19941_17_gram222_checked

def box19941_17_gram192 : Tree 12 := .split 0 0x0 1 11 (91901038730146) box19941_17_gram193 box19941_17_gram210
theorem box19941_17_gram192_checked : box19941_17_gram192.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram191_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram192_run box19941_17_gram192_left_eq box19941_17_gram192_right_eq box19941_17_gram193_checked box19941_17_gram210_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
