module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17457 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17457_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17457Pattern row17457Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box17457_8_start : Option (Grid 12) := box17457_8_startRows.map Grid.ofRows
private theorem box17457_8_start_eq : (some (angleStart row17457Pattern row17457Cuts (206743370393976, 207112806300908))) = box17457_8_start := by decide +kernel

private def box17457_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_8_start.bind (run row17457Orientation.signs 2 0x21303280))).map Grid.toRows)
private def box17457_8_gram0_run0 : Option (Grid 12) := box17457_8_gram0_run0Rows.map Grid.ofRows
private theorem box17457_8_gram0_run0_eq : (box17457_8_start.bind (run row17457Orientation.signs 2 0x21303280)) = box17457_8_gram0_run0 := by decide +kernel

private theorem box17457_8_gram0_run : box17457_8_start.bind (run row17457Orientation.signs 2 0x21303280) = box17457_8_gram0_run0 :=
  box17457_8_gram0_run0_eq

private def box17457_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_8_gram0_run0 0 0 3 5 (-113653457127535) false).map Grid.toRows)
private def box17457_8_gram0_left : Option (Grid 12) := box17457_8_gram0_leftRows.map Grid.ofRows
private theorem box17457_8_gram0_left_eq : splitChild? row17457Orientation.signs box17457_8_gram0_run0 0 0 3 5 (-113653457127535) false = box17457_8_gram0_left := by decide +kernel

private def box17457_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_8_gram0_run0 0 0 3 5 (-113653457127535) true).map Grid.toRows)
private def box17457_8_gram0_right : Option (Grid 12) := box17457_8_gram0_rightRows.map Grid.ofRows
private theorem box17457_8_gram0_right_eq : splitChild? row17457Orientation.signs box17457_8_gram0_run0 0 0 3 5 (-113653457127535) true = box17457_8_gram0_right := by decide +kernel

private def box17457_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_8_gram0_left.bind (run row17457Orientation.signs 26 0x21b992b6b296b98592839853b58153b8b6a7b543914376425132b32121303210b9a4ba42b64242b1b2412130321021b492644253))).map Grid.toRows)
private def box17457_8_gram1_run0 : Option (Grid 12) := box17457_8_gram1_run0Rows.map Grid.ofRows
private theorem box17457_8_gram1_run0_eq : (box17457_8_gram0_left.bind (run row17457Orientation.signs 26 0x21b992b6b296b98592839853b58153b8b6a7b543914376425132b32121303210b9a4ba42b64242b1b2412130321021b492644253)) = box17457_8_gram1_run0 := by decide +kernel

private theorem box17457_8_gram1_run : box17457_8_gram0_left.bind (run row17457Orientation.signs 26 0x21b992b6b296b98592839853b58153b8b6a7b543914376425132b32121303210b9a4ba42b64242b1b2412130321021b492644253) = box17457_8_gram1_run0 :=
  box17457_8_gram1_run0_eq

def box17457_8_gram1 : Tree 12 := .close 26 0x21b992b6b296b98592839853b58153b8b6a7b543914376425132b32121303210b9a4ba42b64242b1b2412130321021b492644253
private theorem box17457_8_gram1_checked : box17457_8_gram1.checkToFrom row17457Orientation.signs (fun _ => false) box17457_8_gram0_left = true :=
  Tree.checkToFrom_close_eq box17457_8_gram1_run (by decide +kernel)

private theorem box17457_8_gram2_run : box17457_8_gram0_right.bind (run row17457Orientation.signs 0 0x0) = box17457_8_gram0_right :=
  run_from_zero row17457Orientation.signs 0 box17457_8_gram0_right

private def box17457_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_8_gram0_right 0 0 0 5 (112613482439871) false).map Grid.toRows)
private def box17457_8_gram2_left : Option (Grid 12) := box17457_8_gram2_leftRows.map Grid.ofRows
private theorem box17457_8_gram2_left_eq : splitChild? row17457Orientation.signs box17457_8_gram0_right 0 0 0 5 (112613482439871) false = box17457_8_gram2_left := by decide +kernel

private def box17457_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_8_gram0_right 0 0 0 5 (112613482439871) true).map Grid.toRows)
private def box17457_8_gram2_right : Option (Grid 12) := box17457_8_gram2_rightRows.map Grid.ofRows
private theorem box17457_8_gram2_right_eq : splitChild? row17457Orientation.signs box17457_8_gram0_right 0 0 0 5 (112613482439871) true = box17457_8_gram2_right := by decide +kernel

private theorem box17457_8_gram3_run : box17457_8_gram2_left.bind (run row17457Orientation.signs 0 0x0) = box17457_8_gram2_left :=
  run_from_zero row17457Orientation.signs 0 box17457_8_gram2_left

private def box17457_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_8_gram2_left 0 0 3 5 (-67942245762814) false).map Grid.toRows)
private def box17457_8_gram3_left : Option (Grid 12) := box17457_8_gram3_leftRows.map Grid.ofRows
private theorem box17457_8_gram3_left_eq : splitChild? row17457Orientation.signs box17457_8_gram2_left 0 0 3 5 (-67942245762814) false = box17457_8_gram3_left := by decide +kernel

private def box17457_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_8_gram2_left 0 0 3 5 (-67942245762814) true).map Grid.toRows)
private def box17457_8_gram3_right : Option (Grid 12) := box17457_8_gram3_rightRows.map Grid.ofRows
private theorem box17457_8_gram3_right_eq : splitChild? row17457Orientation.signs box17457_8_gram2_left 0 0 3 5 (-67942245762814) true = box17457_8_gram3_right := by decide +kernel

private def box17457_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_8_gram3_left.bind (run row17457Orientation.signs 4 0xba7598534253b543))).map Grid.toRows)
private def box17457_8_gram4_run0 : Option (Grid 12) := box17457_8_gram4_run0Rows.map Grid.ofRows
private theorem box17457_8_gram4_run0_eq : (box17457_8_gram3_left.bind (run row17457Orientation.signs 4 0xba7598534253b543)) = box17457_8_gram4_run0 := by decide +kernel

private theorem box17457_8_gram4_run : box17457_8_gram3_left.bind (run row17457Orientation.signs 4 0xba7598534253b543) = box17457_8_gram4_run0 :=
  box17457_8_gram4_run0_eq

private def box17457_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_8_gram4_run0 0 0 0 5 (69583861018896) false).map Grid.toRows)
private def box17457_8_gram4_left : Option (Grid 12) := box17457_8_gram4_leftRows.map Grid.ofRows
private theorem box17457_8_gram4_left_eq : splitChild? row17457Orientation.signs box17457_8_gram4_run0 0 0 0 5 (69583861018896) false = box17457_8_gram4_left := by decide +kernel

private def box17457_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_8_gram4_run0 0 0 0 5 (69583861018896) true).map Grid.toRows)
private def box17457_8_gram4_right : Option (Grid 12) := box17457_8_gram4_rightRows.map Grid.ofRows
private theorem box17457_8_gram4_right_eq : splitChild? row17457Orientation.signs box17457_8_gram4_run0 0 0 0 5 (69583861018896) true = box17457_8_gram4_right := by decide +kernel

private def box17457_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_8_gram4_left.bind (run row17457Orientation.signs 22 0x876287b186b1b681b671715061506130513076207520b6a78695829592657062506270526052659076506520))).map Grid.toRows)
private def box17457_8_gram5_run0 : Option (Grid 12) := box17457_8_gram5_run0Rows.map Grid.ofRows
private theorem box17457_8_gram5_run0_eq : (box17457_8_gram4_left.bind (run row17457Orientation.signs 22 0x876287b186b1b681b671715061506130513076207520b6a78695829592657062506270526052659076506520)) = box17457_8_gram5_run0 := by decide +kernel

private theorem box17457_8_gram5_run : box17457_8_gram4_left.bind (run row17457Orientation.signs 22 0x876287b186b1b681b671715061506130513076207520b6a78695829592657062506270526052659076506520) = box17457_8_gram5_run0 :=
  box17457_8_gram5_run0_eq

def box17457_8_gram5 : Tree 12 := .close 22 0x876287b186b1b681b671715061506130513076207520b6a78695829592657062506270526052659076506520
private theorem box17457_8_gram5_checked : box17457_8_gram5.checkToFrom row17457Orientation.signs (fun _ => false) box17457_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box17457_8_gram5_run (by decide +kernel)

private theorem box17457_8_gram6_run : box17457_8_gram4_right.bind (run row17457Orientation.signs 0 0x0) = box17457_8_gram4_right :=
  run_from_zero row17457Orientation.signs 0 box17457_8_gram4_right

private def box17457_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_8_gram4_right 0 0 3 5 (-90797851445175) false).map Grid.toRows)
private def box17457_8_gram6_left : Option (Grid 12) := box17457_8_gram6_leftRows.map Grid.ofRows
private theorem box17457_8_gram6_left_eq : splitChild? row17457Orientation.signs box17457_8_gram4_right 0 0 3 5 (-90797851445175) false = box17457_8_gram6_left := by decide +kernel

private def box17457_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_8_gram4_right 0 0 3 5 (-90797851445175) true).map Grid.toRows)
private def box17457_8_gram6_right : Option (Grid 12) := box17457_8_gram6_rightRows.map Grid.ofRows
private theorem box17457_8_gram6_right_eq : splitChild? row17457Orientation.signs box17457_8_gram4_right 0 0 3 5 (-90797851445175) true = box17457_8_gram6_right := by decide +kernel

private def box17457_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_8_gram6_left.bind (run row17457Orientation.signs 17 0x403191438091431061949143ba4240314310b9859853425380534053b54340314350))).map Grid.toRows)
private def box17457_8_gram7_run0 : Option (Grid 12) := box17457_8_gram7_run0Rows.map Grid.ofRows
private theorem box17457_8_gram7_run0_eq : (box17457_8_gram6_left.bind (run row17457Orientation.signs 17 0x403191438091431061949143ba4240314310b9859853425380534053b54340314350)) = box17457_8_gram7_run0 := by decide +kernel

private theorem box17457_8_gram7_run : box17457_8_gram6_left.bind (run row17457Orientation.signs 17 0x403191438091431061949143ba4240314310b9859853425380534053b54340314350) = box17457_8_gram7_run0 :=
  box17457_8_gram7_run0_eq

private def box17457_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_8_gram7_run0 0 0 0 5 (91098671729383) false).map Grid.toRows)
private def box17457_8_gram7_left : Option (Grid 12) := box17457_8_gram7_leftRows.map Grid.ofRows
private theorem box17457_8_gram7_left_eq : splitChild? row17457Orientation.signs box17457_8_gram7_run0 0 0 0 5 (91098671729383) false = box17457_8_gram7_left := by decide +kernel

private def box17457_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_8_gram7_run0 0 0 0 5 (91098671729383) true).map Grid.toRows)
private def box17457_8_gram7_right : Option (Grid 12) := box17457_8_gram7_rightRows.map Grid.ofRows
private theorem box17457_8_gram7_right_eq : splitChild? row17457Orientation.signs box17457_8_gram7_run0 0 0 0 5 (91098671729383) true = box17457_8_gram7_right := by decide +kernel

private def box17457_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_8_gram7_left.bind (run row17457Orientation.signs 12 0xb6a776508695b05470526052b6428091b981659042506520))).map Grid.toRows)
private def box17457_8_gram8_run0 : Option (Grid 12) := box17457_8_gram8_run0Rows.map Grid.ofRows
private theorem box17457_8_gram8_run0_eq : (box17457_8_gram7_left.bind (run row17457Orientation.signs 12 0xb6a776508695b05470526052b6428091b981659042506520)) = box17457_8_gram8_run0 := by decide +kernel

private theorem box17457_8_gram8_run : box17457_8_gram7_left.bind (run row17457Orientation.signs 12 0xb6a776508695b05470526052b6428091b981659042506520) = box17457_8_gram8_run0 :=
  box17457_8_gram8_run0_eq

private def box17457_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_8_gram8_run0 0 0 3 5 (-102225654286355) false).map Grid.toRows)
private def box17457_8_gram8_left : Option (Grid 12) := box17457_8_gram8_leftRows.map Grid.ofRows
private theorem box17457_8_gram8_left_eq : splitChild? row17457Orientation.signs box17457_8_gram8_run0 0 0 3 5 (-102225654286355) false = box17457_8_gram8_left := by decide +kernel

private def box17457_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_8_gram8_run0 0 0 3 5 (-102225654286355) true).map Grid.toRows)
private def box17457_8_gram8_right : Option (Grid 12) := box17457_8_gram8_rightRows.map Grid.ofRows
private theorem box17457_8_gram8_right_eq : splitChild? row17457Orientation.signs box17457_8_gram8_run0 0 0 3 5 (-102225654286355) true = box17457_8_gram8_right := by decide +kernel

private def box17457_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_8_gram8_left.bind (run row17457Orientation.signs 8 0x80b6b0868695b054985380534053b091))).map Grid.toRows)
private def box17457_8_gram9_run0 : Option (Grid 12) := box17457_8_gram9_run0Rows.map Grid.ofRows
private theorem box17457_8_gram9_run0_eq : (box17457_8_gram8_left.bind (run row17457Orientation.signs 8 0x80b6b0868695b054985380534053b091)) = box17457_8_gram9_run0 := by decide +kernel

private theorem box17457_8_gram9_run : box17457_8_gram8_left.bind (run row17457Orientation.signs 8 0x80b6b0868695b054985380534053b091) = box17457_8_gram9_run0 :=
  box17457_8_gram9_run0_eq

def box17457_8_gram9 : Tree 12 := .close 8 0x80b6b0868695b054985380534053b091
private theorem box17457_8_gram9_checked : box17457_8_gram9.checkToFrom row17457Orientation.signs (fun _ => false) box17457_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box17457_8_gram9_run (by decide +kernel)

private def box17457_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_8_gram8_right.bind (run row17457Orientation.signs 18 0x869586b1b6816590b68081308620652061b88695b0949083985380536182615021505130))).map Grid.toRows)
private def box17457_8_gram10_run0 : Option (Grid 12) := box17457_8_gram10_run0Rows.map Grid.ofRows
private theorem box17457_8_gram10_run0_eq : (box17457_8_gram8_right.bind (run row17457Orientation.signs 18 0x869586b1b6816590b68081308620652061b88695b0949083985380536182615021505130)) = box17457_8_gram10_run0 := by decide +kernel

private theorem box17457_8_gram10_run : box17457_8_gram8_right.bind (run row17457Orientation.signs 18 0x869586b1b6816590b68081308620652061b88695b0949083985380536182615021505130) = box17457_8_gram10_run0 :=
  box17457_8_gram10_run0_eq

def box17457_8_gram10 : Tree 12 := .close 18 0x869586b1b6816590b68081308620652061b88695b0949083985380536182615021505130
private theorem box17457_8_gram10_checked : box17457_8_gram10.checkToFrom row17457Orientation.signs (fun _ => false) box17457_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box17457_8_gram10_run (by decide +kernel)

def box17457_8_gram8 : Tree 12 := .split 12 0xb6a776508695b05470526052b6428091b981659042506520 3 5 (-102225654286355) box17457_8_gram9 box17457_8_gram10
private theorem box17457_8_gram8_checked : box17457_8_gram8.checkToFrom row17457Orientation.signs (fun _ => false) box17457_8_gram7_left = true :=
  Tree.checkToFrom_split_eq box17457_8_gram8_run box17457_8_gram8_left_eq box17457_8_gram8_right_eq box17457_8_gram9_checked box17457_8_gram10_checked

private def box17457_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_8_gram7_right.bind (run row17457Orientation.signs 32 0xa096a985a875a8b4849390438762ba51a041403186b08690b68076504310b6a7869582959485a154b05484939283845380534053b6427642863284328091b5819281b54132414031659091804350425021505130))).map Grid.toRows)
private def box17457_8_gram11_run0 : Option (Grid 12) := box17457_8_gram11_run0Rows.map Grid.ofRows
private theorem box17457_8_gram11_run0_eq : (box17457_8_gram7_right.bind (run row17457Orientation.signs 32 0xa096a985a875a8b4849390438762ba51a041403186b08690b68076504310b6a7869582959485a154b05484939283845380534053b6427642863284328091b5819281b54132414031659091804350425021505130)) = box17457_8_gram11_run0 := by decide +kernel

private def box17457_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_8_gram11_run0.bind (run row17457Orientation.signs 10 0xa096a985a875a8b4849390438762ba51a0414031))).map Grid.toRows)
private def box17457_8_gram11_run32 : Option (Grid 12) := box17457_8_gram11_run32Rows.map Grid.ofRows
private theorem box17457_8_gram11_run32_eq : (box17457_8_gram11_run0.bind (run row17457Orientation.signs 10 0xa096a985a875a8b4849390438762ba51a0414031)) = box17457_8_gram11_run32 := by decide +kernel

private theorem box17457_8_gram11_run : box17457_8_gram7_right.bind (run row17457Orientation.signs 42 0xa096a985a875a8b4849390438762ba51a041403186b08690b68076504310b6a7869582959485a154b05484939283845380534053b6427642863284328091b5819281b54132414031659091804350425021505130) = box17457_8_gram11_run32 :=
  run_from_eq row17457Orientation.signs 32 10 0xa096a985a875a8b4849390438762ba51a041403186b08690b68076504310b6a7869582959485a154b05484939283845380534053b6427642863284328091b5819281b54132414031659091804350425021505130 box17457_8_gram11_run0_eq (box17457_8_gram11_run32_eq)

def box17457_8_gram11 : Tree 12 := .close 42 0xa096a985a875a8b4849390438762ba51a041403186b08690b68076504310b6a7869582959485a154b05484939283845380534053b6427642863284328091b5819281b54132414031659091804350425021505130
private theorem box17457_8_gram11_checked : box17457_8_gram11.checkToFrom row17457Orientation.signs (fun _ => false) box17457_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box17457_8_gram11_run (by decide +kernel)

def box17457_8_gram7 : Tree 12 := .split 17 0x403191438091431061949143ba4240314310b9859853425380534053b54340314350 0 5 (91098671729383) box17457_8_gram8 box17457_8_gram11
private theorem box17457_8_gram7_checked : box17457_8_gram7.checkToFrom row17457Orientation.signs (fun _ => false) box17457_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box17457_8_gram7_run box17457_8_gram7_left_eq box17457_8_gram7_right_eq box17457_8_gram8_checked box17457_8_gram11_checked

private def box17457_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_8_gram6_right.bind (run row17457Orientation.signs 1 0x9853))).map Grid.toRows)
private def box17457_8_gram12_run0 : Option (Grid 12) := box17457_8_gram12_run0Rows.map Grid.ofRows
private theorem box17457_8_gram12_run0_eq : (box17457_8_gram6_right.bind (run row17457Orientation.signs 1 0x9853)) = box17457_8_gram12_run0 := by decide +kernel

private theorem box17457_8_gram12_run : box17457_8_gram6_right.bind (run row17457Orientation.signs 1 0x9853) = box17457_8_gram12_run0 :=
  box17457_8_gram12_run0_eq

private def box17457_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_8_gram12_run0 0 0 0 5 (91098671729383) false).map Grid.toRows)
private def box17457_8_gram12_left : Option (Grid 12) := box17457_8_gram12_leftRows.map Grid.ofRows
private theorem box17457_8_gram12_left_eq : splitChild? row17457Orientation.signs box17457_8_gram12_run0 0 0 0 5 (91098671729383) false = box17457_8_gram12_left := by decide +kernel

private def box17457_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_8_gram12_run0 0 0 0 5 (91098671729383) true).map Grid.toRows)
private def box17457_8_gram12_right : Option (Grid 12) := box17457_8_gram12_rightRows.map Grid.ofRows
private theorem box17457_8_gram12_right_eq : splitChild? row17457Orientation.signs box17457_8_gram12_run0 0 0 0 5 (91098671729383) true = box17457_8_gram12_right := by decide +kernel

private def box17457_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_8_gram12_left.bind (run row17457Orientation.signs 32 0xa97697a5a9859785a5b4ba94ba74b983b583756287b1b571b321715021305120321074a971b876a8a8b7b9a7b387b287a976a8958795b98597857385ba7476827382867297627562743287b1a960a860a950765042507150213073205120321086958295a875a075a09487627562706240314321402192607650925042502130652032108695926570656052803240316590435021306520321090534031435021505130))).map Grid.toRows)
private def box17457_8_gram13_run0 : Option (Grid 12) := box17457_8_gram13_run0Rows.map Grid.ofRows
private theorem box17457_8_gram13_run0_eq : (box17457_8_gram12_left.bind (run row17457Orientation.signs 32 0xa97697a5a9859785a5b4ba94ba74b983b583756287b1b571b321715021305120321074a971b876a8a8b7b9a7b387b287a976a8958795b98597857385ba7476827382867297627562743287b1a960a860a950765042507150213073205120321086958295a875a075a09487627562706240314321402192607650925042502130652032108695926570656052803240316590435021306520321090534031435021505130)) = box17457_8_gram13_run0 := by decide +kernel

private def box17457_8_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_8_gram13_run0.bind (run row17457Orientation.signs 32 0xa97697a5a9859785a5b4ba94ba74b983b583756287b1b571b321715021305120321074a971b876a8a8b7b9a7b387b287a976a8958795b98597857385ba7476827382867297627562743287b1a960a860a950765042507150213073205120321086958295))).map Grid.toRows)
private def box17457_8_gram13_run32 : Option (Grid 12) := box17457_8_gram13_run32Rows.map Grid.ofRows
private theorem box17457_8_gram13_run32_eq : (box17457_8_gram13_run0.bind (run row17457Orientation.signs 32 0xa97697a5a9859785a5b4ba94ba74b983b583756287b1b571b321715021305120321074a971b876a8a8b7b9a7b387b287a976a8958795b98597857385ba7476827382867297627562743287b1a960a860a950765042507150213073205120321086958295)) = box17457_8_gram13_run32 := by decide +kernel

private def box17457_8_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_8_gram13_run32.bind (run row17457Orientation.signs 18 0xa97697a5a9859785a5b4ba94ba74b983b583756287b1b571b321715021305120321074a9))).map Grid.toRows)
private def box17457_8_gram13_run64 : Option (Grid 12) := box17457_8_gram13_run64Rows.map Grid.ofRows
private theorem box17457_8_gram13_run64_eq : (box17457_8_gram13_run32.bind (run row17457Orientation.signs 18 0xa97697a5a9859785a5b4ba94ba74b983b583756287b1b571b321715021305120321074a9)) = box17457_8_gram13_run64 := by decide +kernel

private theorem box17457_8_gram13_run : box17457_8_gram12_left.bind (run row17457Orientation.signs 82 0xa97697a5a9859785a5b4ba94ba74b983b583756287b1b571b321715021305120321074a971b876a8a8b7b9a7b387b287a976a8958795b98597857385ba7476827382867297627562743287b1a960a860a950765042507150213073205120321086958295a875a075a09487627562706240314321402192607650925042502130652032108695926570656052803240316590435021306520321090534031435021505130) = box17457_8_gram13_run64 :=
  run_from_eq row17457Orientation.signs 32 50 0xa97697a5a9859785a5b4ba94ba74b983b583756287b1b571b321715021305120321074a971b876a8a8b7b9a7b387b287a976a8958795b98597857385ba7476827382867297627562743287b1a960a860a950765042507150213073205120321086958295a875a075a09487627562706240314321402192607650925042502130652032108695926570656052803240316590435021306520321090534031435021505130 box17457_8_gram13_run0_eq (run_from_eq row17457Orientation.signs 32 18 0xa97697a5a9859785a5b4ba94ba74b983b583756287b1b571b321715021305120321074a971b876a8a8b7b9a7b387b287a976a8958795b98597857385ba7476827382867297627562743287b1a960a860a950765042507150213073205120321086958295 box17457_8_gram13_run32_eq (box17457_8_gram13_run64_eq))

def box17457_8_gram13 : Tree 12 := .close 82 0xa97697a5a9859785a5b4ba94ba74b983b583756287b1b571b321715021305120321074a971b876a8a8b7b9a7b387b287a976a8958795b98597857385ba7476827382867297627562743287b1a960a860a950765042507150213073205120321086958295a875a075a09487627562706240314321402192607650925042502130652032108695926570656052803240316590435021306520321090534031435021505130
private theorem box17457_8_gram13_checked : box17457_8_gram13.checkToFrom row17457Orientation.signs (fun _ => false) box17457_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box17457_8_gram13_run (by decide +kernel)

private def box17457_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_8_gram12_right.bind (run row17457Orientation.signs 7 0x40314310a1544052403165905130))).map Grid.toRows)
private def box17457_8_gram14_run0 : Option (Grid 12) := box17457_8_gram14_run0Rows.map Grid.ofRows
private theorem box17457_8_gram14_run0_eq : (box17457_8_gram12_right.bind (run row17457Orientation.signs 7 0x40314310a1544052403165905130)) = box17457_8_gram14_run0 := by decide +kernel

private theorem box17457_8_gram14_run : box17457_8_gram12_right.bind (run row17457Orientation.signs 7 0x40314310a1544052403165905130) = box17457_8_gram14_run0 :=
  box17457_8_gram14_run0_eq

private def box17457_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_8_gram14_run0 0 0 3 5 (-79370048603995) false).map Grid.toRows)
private def box17457_8_gram14_left : Option (Grid 12) := box17457_8_gram14_leftRows.map Grid.ofRows
private theorem box17457_8_gram14_left_eq : splitChild? row17457Orientation.signs box17457_8_gram14_run0 0 0 3 5 (-79370048603995) false = box17457_8_gram14_left := by decide +kernel

private def box17457_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_8_gram14_run0 0 0 3 5 (-79370048603995) true).map Grid.toRows)
private def box17457_8_gram14_right : Option (Grid 12) := box17457_8_gram14_rightRows.map Grid.ofRows
private theorem box17457_8_gram14_right_eq : splitChild? row17457Orientation.signs box17457_8_gram14_run0 0 0 3 5 (-79370048603995) true = box17457_8_gram14_right := by decide +kernel

private def box17457_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_8_gram14_left.bind (run row17457Orientation.signs 32 0xa096a9b4b9a4a094ba90a960a975b094a0539043a3829762b091b9814031765032404310a2968295b985a9859485a875a8b48193845392539143a04140319180425032404310ba428091928140318490425021504310a354a154b05498534253805340539143403143505130))).map Grid.toRows)
private def box17457_8_gram15_run0 : Option (Grid 12) := box17457_8_gram15_run0Rows.map Grid.ofRows
private theorem box17457_8_gram15_run0_eq : (box17457_8_gram14_left.bind (run row17457Orientation.signs 32 0xa096a9b4b9a4a094ba90a960a975b094a0539043a3829762b091b9814031765032404310a2968295b985a9859485a875a8b48193845392539143a04140319180425032404310ba428091928140318490425021504310a354a154b05498534253805340539143403143505130)) = box17457_8_gram15_run0 := by decide +kernel

private def box17457_8_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_8_gram15_run0.bind (run row17457Orientation.signs 22 0xa096a9b4b9a4a094ba90a960a975b094a0539043a3829762b091b9814031765032404310a2968295b985a985))).map Grid.toRows)
private def box17457_8_gram15_run32 : Option (Grid 12) := box17457_8_gram15_run32Rows.map Grid.ofRows
private theorem box17457_8_gram15_run32_eq : (box17457_8_gram15_run0.bind (run row17457Orientation.signs 22 0xa096a9b4b9a4a094ba90a960a975b094a0539043a3829762b091b9814031765032404310a2968295b985a985)) = box17457_8_gram15_run32 := by decide +kernel

private theorem box17457_8_gram15_run : box17457_8_gram14_left.bind (run row17457Orientation.signs 54 0xa096a9b4b9a4a094ba90a960a975b094a0539043a3829762b091b9814031765032404310a2968295b985a9859485a875a8b48193845392539143a04140319180425032404310ba428091928140318490425021504310a354a154b05498534253805340539143403143505130) = box17457_8_gram15_run32 :=
  run_from_eq row17457Orientation.signs 32 22 0xa096a9b4b9a4a094ba90a960a975b094a0539043a3829762b091b9814031765032404310a2968295b985a9859485a875a8b48193845392539143a04140319180425032404310ba428091928140318490425021504310a354a154b05498534253805340539143403143505130 box17457_8_gram15_run0_eq (box17457_8_gram15_run32_eq)

def box17457_8_gram15 : Tree 12 := .close 54 0xa096a9b4b9a4a094ba90a960a975b094a0539043a3829762b091b9814031765032404310a2968295b985a9859485a875a8b48193845392539143a04140319180425032404310ba428091928140318490425021504310a354a154b05498534253805340539143403143505130
private theorem box17457_8_gram15_checked : box17457_8_gram15.checkToFrom row17457Orientation.signs (fun _ => false) box17457_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box17457_8_gram15_run (by decide +kernel)

private def box17457_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_8_gram14_right.bind (run row17457Orientation.signs 21 0xb287876286907650926540316590619091804310321086958095b9859853905380534031215051304310))).map Grid.toRows)
private def box17457_8_gram16_run0 : Option (Grid 12) := box17457_8_gram16_run0Rows.map Grid.ofRows
private theorem box17457_8_gram16_run0_eq : (box17457_8_gram14_right.bind (run row17457Orientation.signs 21 0xb287876286907650926540316590619091804310321086958095b9859853905380534031215051304310)) = box17457_8_gram16_run0 := by decide +kernel

private theorem box17457_8_gram16_run : box17457_8_gram14_right.bind (run row17457Orientation.signs 21 0xb287876286907650926540316590619091804310321086958095b9859853905380534031215051304310) = box17457_8_gram16_run0 :=
  box17457_8_gram16_run0_eq

private def box17457_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_8_gram16_run0 0 0 0 5 (101856077084627) false).map Grid.toRows)
private def box17457_8_gram16_left : Option (Grid 12) := box17457_8_gram16_leftRows.map Grid.ofRows
private theorem box17457_8_gram16_left_eq : splitChild? row17457Orientation.signs box17457_8_gram16_run0 0 0 0 5 (101856077084627) false = box17457_8_gram16_left := by decide +kernel

private def box17457_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_8_gram16_run0 0 0 0 5 (101856077084627) true).map Grid.toRows)
private def box17457_8_gram16_right : Option (Grid 12) := box17457_8_gram16_rightRows.map Grid.ofRows
private theorem box17457_8_gram16_right_eq : splitChild? row17457Orientation.signs box17457_8_gram16_run0 0 0 0 5 (101856077084627) true = box17457_8_gram16_right := by decide +kernel

private def box17457_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_8_gram16_left.bind (run row17457Orientation.signs 32 0x876287b186b1b691b981b97186909180975071506150813065207120b6a782957065925390538053914387b297626052b6424321659076509250425032505130))).map Grid.toRows)
private def box17457_8_gram17_run0 : Option (Grid 12) := box17457_8_gram17_run0Rows.map Grid.ofRows
private theorem box17457_8_gram17_run0_eq : (box17457_8_gram16_left.bind (run row17457Orientation.signs 32 0x876287b186b1b691b981b97186909180975071506150813065207120b6a782957065925390538053914387b297626052b6424321659076509250425032505130)) = box17457_8_gram17_run0 := by decide +kernel

private theorem box17457_8_gram17_run : box17457_8_gram16_left.bind (run row17457Orientation.signs 32 0x876287b186b1b691b981b97186909180975071506150813065207120b6a782957065925390538053914387b297626052b6424321659076509250425032505130) = box17457_8_gram17_run0 :=
  box17457_8_gram17_run0_eq

def box17457_8_gram17 : Tree 12 := .close 32 0x876287b186b1b691b981b97186909180975071506150813065207120b6a782957065925390538053914387b297626052b6424321659076509250425032505130
private theorem box17457_8_gram17_checked : box17457_8_gram17.checkToFrom row17457Orientation.signs (fun _ => false) box17457_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box17457_8_gram17_run (by decide +kernel)

private def box17457_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_8_gram16_right.bind (run row17457Orientation.signs 29 0x94a6a9b4b9a4ba91b98164909180a9609485a975a094a15484539053805340539143976284328132a051a0414031432192504250325021505130))).map Grid.toRows)
private def box17457_8_gram18_run0 : Option (Grid 12) := box17457_8_gram18_run0Rows.map Grid.ofRows
private theorem box17457_8_gram18_run0_eq : (box17457_8_gram16_right.bind (run row17457Orientation.signs 29 0x94a6a9b4b9a4ba91b98164909180a9609485a975a094a15484539053805340539143976284328132a051a0414031432192504250325021505130)) = box17457_8_gram18_run0 := by decide +kernel

private theorem box17457_8_gram18_run : box17457_8_gram16_right.bind (run row17457Orientation.signs 29 0x94a6a9b4b9a4ba91b98164909180a9609485a975a094a15484539053805340539143976284328132a051a0414031432192504250325021505130) = box17457_8_gram18_run0 :=
  box17457_8_gram18_run0_eq

def box17457_8_gram18 : Tree 12 := .close 29 0x94a6a9b4b9a4ba91b98164909180a9609485a975a094a15484539053805340539143976284328132a051a0414031432192504250325021505130
private theorem box17457_8_gram18_checked : box17457_8_gram18.checkToFrom row17457Orientation.signs (fun _ => false) box17457_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box17457_8_gram18_run (by decide +kernel)

def box17457_8_gram16 : Tree 12 := .split 21 0xb287876286907650926540316590619091804310321086958095b9859853905380534031215051304310 0 5 (101856077084627) box17457_8_gram17 box17457_8_gram18
private theorem box17457_8_gram16_checked : box17457_8_gram16.checkToFrom row17457Orientation.signs (fun _ => false) box17457_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box17457_8_gram16_run box17457_8_gram16_left_eq box17457_8_gram16_right_eq box17457_8_gram17_checked box17457_8_gram18_checked

def box17457_8_gram14 : Tree 12 := .split 7 0x40314310a1544052403165905130 3 5 (-79370048603995) box17457_8_gram15 box17457_8_gram16
private theorem box17457_8_gram14_checked : box17457_8_gram14.checkToFrom row17457Orientation.signs (fun _ => false) box17457_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box17457_8_gram14_run box17457_8_gram14_left_eq box17457_8_gram14_right_eq box17457_8_gram15_checked box17457_8_gram16_checked

def box17457_8_gram12 : Tree 12 := .split 1 0x9853 0 5 (91098671729383) box17457_8_gram13 box17457_8_gram14
private theorem box17457_8_gram12_checked : box17457_8_gram12.checkToFrom row17457Orientation.signs (fun _ => false) box17457_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box17457_8_gram12_run box17457_8_gram12_left_eq box17457_8_gram12_right_eq box17457_8_gram13_checked box17457_8_gram14_checked

def box17457_8_gram6 : Tree 12 := .split 0 0x0 3 5 (-90797851445175) box17457_8_gram7 box17457_8_gram12
private theorem box17457_8_gram6_checked : box17457_8_gram6.checkToFrom row17457Orientation.signs (fun _ => false) box17457_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box17457_8_gram6_run box17457_8_gram6_left_eq box17457_8_gram6_right_eq box17457_8_gram7_checked box17457_8_gram12_checked

def box17457_8_gram4 : Tree 12 := .split 4 0xba7598534253b543 0 5 (69583861018896) box17457_8_gram5 box17457_8_gram6
private theorem box17457_8_gram4_checked : box17457_8_gram4.checkToFrom row17457Orientation.signs (fun _ => false) box17457_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box17457_8_gram4_run box17457_8_gram4_left_eq box17457_8_gram4_right_eq box17457_8_gram5_checked box17457_8_gram6_checked

private def box17457_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_8_gram3_right.bind (run row17457Orientation.signs 8 0x53989853539898535398985353989853))).map Grid.toRows)
private def box17457_8_gram19_run0 : Option (Grid 12) := box17457_8_gram19_run0Rows.map Grid.ofRows
private theorem box17457_8_gram19_run0_eq : (box17457_8_gram3_right.bind (run row17457Orientation.signs 8 0x53989853539898535398985353989853)) = box17457_8_gram19_run0 := by decide +kernel

private theorem box17457_8_gram19_run : box17457_8_gram3_right.bind (run row17457Orientation.signs 8 0x53989853539898535398985353989853) = box17457_8_gram19_run0 :=
  box17457_8_gram19_run0_eq

def box17457_8_gram19 : Tree 12 := .close 8 0x53989853539898535398985353989853
private theorem box17457_8_gram19_checked : box17457_8_gram19.checkToFrom row17457Orientation.signs (fun _ => false) box17457_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box17457_8_gram19_run (by decide +kernel)

def box17457_8_gram3 : Tree 12 := .split 0 0x0 3 5 (-67942245762814) box17457_8_gram4 box17457_8_gram19
private theorem box17457_8_gram3_checked : box17457_8_gram3.checkToFrom row17457Orientation.signs (fun _ => false) box17457_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box17457_8_gram3_run box17457_8_gram3_left_eq box17457_8_gram3_right_eq box17457_8_gram4_checked box17457_8_gram19_checked

private def box17457_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_8_gram2_right.bind (run row17457Orientation.signs 2 0x40314095))).map Grid.toRows)
private def box17457_8_gram20_run0 : Option (Grid 12) := box17457_8_gram20_run0Rows.map Grid.ofRows
private theorem box17457_8_gram20_run0_eq : (box17457_8_gram2_right.bind (run row17457Orientation.signs 2 0x40314095)) = box17457_8_gram20_run0 := by decide +kernel

private theorem box17457_8_gram20_run : box17457_8_gram2_right.bind (run row17457Orientation.signs 2 0x40314095) = box17457_8_gram20_run0 :=
  box17457_8_gram20_run0_eq

private def box17457_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_8_gram20_run0 0 0 3 5 (-67942245762814) false).map Grid.toRows)
private def box17457_8_gram20_left : Option (Grid 12) := box17457_8_gram20_leftRows.map Grid.ofRows
private theorem box17457_8_gram20_left_eq : splitChild? row17457Orientation.signs box17457_8_gram20_run0 0 0 3 5 (-67942245762814) false = box17457_8_gram20_left := by decide +kernel

private def box17457_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_8_gram20_run0 0 0 3 5 (-67942245762814) true).map Grid.toRows)
private def box17457_8_gram20_right : Option (Grid 12) := box17457_8_gram20_rightRows.map Grid.ofRows
private theorem box17457_8_gram20_right_eq : splitChild? row17457Orientation.signs box17457_8_gram20_run0 0 0 3 5 (-67942245762814) true = box17457_8_gram20_right := by decide +kernel

private def box17457_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_8_gram20_left.bind (run row17457Orientation.signs 32 0xa096a9b4b9a4a09494539043ba91b9814031b9809180a96053104310b985a094b584a154b054985384538053914390435043843281328091b081a04140312150a9405340324091405140214051304310a154b0548053914390435043a04140314250534051304310a15450434031431042534053b543403151304310))).map Grid.toRows)
private def box17457_8_gram21_run0 : Option (Grid 12) := box17457_8_gram21_run0Rows.map Grid.ofRows
private theorem box17457_8_gram21_run0_eq : (box17457_8_gram20_left.bind (run row17457Orientation.signs 32 0xa096a9b4b9a4a09494539043ba91b9814031b9809180a96053104310b985a094b584a154b054985384538053914390435043843281328091b081a04140312150a9405340324091405140214051304310a154b0548053914390435043a04140314250534051304310a15450434031431042534053b543403151304310)) = box17457_8_gram21_run0 := by decide +kernel

private def box17457_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_8_gram21_run0.bind (run row17457Orientation.signs 30 0xa096a9b4b9a4a09494539043ba91b9814031b9809180a96053104310b985a094b584a154b054985384538053914390435043843281328091b081a041))).map Grid.toRows)
private def box17457_8_gram21_run32 : Option (Grid 12) := box17457_8_gram21_run32Rows.map Grid.ofRows
private theorem box17457_8_gram21_run32_eq : (box17457_8_gram21_run0.bind (run row17457Orientation.signs 30 0xa096a9b4b9a4a09494539043ba91b9814031b9809180a96053104310b985a094b584a154b054985384538053914390435043843281328091b081a041)) = box17457_8_gram21_run32 := by decide +kernel

private theorem box17457_8_gram21_run : box17457_8_gram20_left.bind (run row17457Orientation.signs 62 0xa096a9b4b9a4a09494539043ba91b9814031b9809180a96053104310b985a094b584a154b054985384538053914390435043843281328091b081a04140312150a9405340324091405140214051304310a154b0548053914390435043a04140314250534051304310a15450434031431042534053b543403151304310) = box17457_8_gram21_run32 :=
  run_from_eq row17457Orientation.signs 32 30 0xa096a9b4b9a4a09494539043ba91b9814031b9809180a96053104310b985a094b584a154b054985384538053914390435043843281328091b081a04140312150a9405340324091405140214051304310a154b0548053914390435043a04140314250534051304310a15450434031431042534053b543403151304310 box17457_8_gram21_run0_eq (box17457_8_gram21_run32_eq)

def box17457_8_gram21 : Tree 12 := .close 62 0xa096a9b4b9a4a09494539043ba91b9814031b9809180a96053104310b985a094b584a154b054985384538053914390435043843281328091b081a04140312150a9405340324091405140214051304310a154b0548053914390435043a04140314250534051304310a15450434031431042534053b543403151304310
private theorem box17457_8_gram21_checked : box17457_8_gram21.checkToFrom row17457Orientation.signs (fun _ => false) box17457_8_gram20_left = true :=
  Tree.checkToFrom_close_eq box17457_8_gram21_run (by decide +kernel)

private def box17457_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_8_gram20_right.bind (run row17457Orientation.signs 8 0x53989853539898535398985353989853))).map Grid.toRows)
private def box17457_8_gram22_run0 : Option (Grid 12) := box17457_8_gram22_run0Rows.map Grid.ofRows
private theorem box17457_8_gram22_run0_eq : (box17457_8_gram20_right.bind (run row17457Orientation.signs 8 0x53989853539898535398985353989853)) = box17457_8_gram22_run0 := by decide +kernel

private theorem box17457_8_gram22_run : box17457_8_gram20_right.bind (run row17457Orientation.signs 8 0x53989853539898535398985353989853) = box17457_8_gram22_run0 :=
  box17457_8_gram22_run0_eq

def box17457_8_gram22 : Tree 12 := .close 8 0x53989853539898535398985353989853
private theorem box17457_8_gram22_checked : box17457_8_gram22.checkToFrom row17457Orientation.signs (fun _ => false) box17457_8_gram20_right = true :=
  Tree.checkToFrom_close_eq box17457_8_gram22_run (by decide +kernel)

def box17457_8_gram20 : Tree 12 := .split 2 0x40314095 3 5 (-67942245762814) box17457_8_gram21 box17457_8_gram22
private theorem box17457_8_gram20_checked : box17457_8_gram20.checkToFrom row17457Orientation.signs (fun _ => false) box17457_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box17457_8_gram20_run box17457_8_gram20_left_eq box17457_8_gram20_right_eq box17457_8_gram21_checked box17457_8_gram22_checked

def box17457_8_gram2 : Tree 12 := .split 0 0x0 0 5 (112613482439871) box17457_8_gram3 box17457_8_gram20
private theorem box17457_8_gram2_checked : box17457_8_gram2.checkToFrom row17457Orientation.signs (fun _ => false) box17457_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box17457_8_gram2_run box17457_8_gram2_left_eq box17457_8_gram2_right_eq box17457_8_gram3_checked box17457_8_gram20_checked

def box17457_8_gram0 : Tree 12 := .split 2 0x21303280 3 5 (-113653457127535) box17457_8_gram1 box17457_8_gram2
private theorem box17457_8_gram0_checked : box17457_8_gram0.checkToFrom row17457Orientation.signs (fun _ => false) box17457_8_start = true :=
  Tree.checkToFrom_split_eq box17457_8_gram0_run box17457_8_gram0_left_eq box17457_8_gram0_right_eq box17457_8_gram1_checked box17457_8_gram2_checked

def box17457_8 : CoherenceTree 12 := .box box17457_8_gram0

theorem box17457_8_checked : box17457_8.withAngles row17457Pattern row17457Orientation.signs row17457Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17457Pattern) (s := row17457Orientation.signs) (cuts := row17457Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box17457_8_gram0)
    box17457_8_start_eq box17457_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
