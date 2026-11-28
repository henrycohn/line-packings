module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27873Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27873Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27873 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27873_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27873Pattern row27873Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box27873_15_start : Option (Grid 12) := box27873_15_startRows.map Grid.ofRows
private theorem box27873_15_start_eq : (some (angleStart row27873Pattern row27873Cuts (209329421742506, 209698857649439))) = box27873_15_start := by decide +kernel

private def box27873_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_15_start.bind (run row27873Orientation.signs 19 0x321084b154b1b4812130321081b4b784b1847184a87484b1b48121303210b18484b1a0412130))).map Grid.toRows)
private def box27873_15_gram0_run0 : Option (Grid 12) := box27873_15_gram0_run0Rows.map Grid.ofRows
private theorem box27873_15_gram0_run0_eq : (box27873_15_start.bind (run row27873Orientation.signs 19 0x321084b154b1b4812130321081b4b784b1847184a87484b1b48121303210b18484b1a0412130)) = box27873_15_gram0_run0 := by decide +kernel

private theorem box27873_15_gram0_run : box27873_15_start.bind (run row27873Orientation.signs 19 0x321084b154b1b4812130321081b4b784b1847184a87484b1b48121303210b18484b1a0412130) = box27873_15_gram0_run0 :=
  box27873_15_gram0_run0_eq

private def box27873_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_15_gram0_run0 0 0 3 4 (123841515658447) false).map Grid.toRows)
private def box27873_15_gram0_left : Option (Grid 12) := box27873_15_gram0_leftRows.map Grid.ofRows
private theorem box27873_15_gram0_left_eq : splitChild? row27873Orientation.signs box27873_15_gram0_run0 0 0 3 4 (123841515658447) false = box27873_15_gram0_left := by decide +kernel

private def box27873_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_15_gram0_run0 0 0 3 4 (123841515658447) true).map Grid.toRows)
private def box27873_15_gram0_right : Option (Grid 12) := box27873_15_gram0_rightRows.map Grid.ofRows
private theorem box27873_15_gram0_right_eq : splitChild? row27873Orientation.signs box27873_15_gram0_run0 0 0 3 4 (123841515658447) true = box27873_15_gram0_right := by decide +kernel

private def box27873_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_15_gram0_left.bind (run row27873Orientation.signs 32 0x91b8a194b0948193914398b143a1984191b8b394a1948193914398b143a1984191b8a1948193914398b143a1984191b864b5a1948193914398b143a1984191b8a1948193914343a1984191b8a194819398b1984191b89143984143b991b8819398b1b4819841819391439841903143b991b4a8b198b1ba439143439585b4b6545043b34153415431))).map Grid.toRows)
private def box27873_15_gram1_run0 : Option (Grid 12) := box27873_15_gram1_run0Rows.map Grid.ofRows
private theorem box27873_15_gram1_run0_eq : (box27873_15_gram0_left.bind (run row27873Orientation.signs 32 0x91b8a194b0948193914398b143a1984191b8b394a1948193914398b143a1984191b8a1948193914398b143a1984191b864b5a1948193914398b143a1984191b8a1948193914343a1984191b8a194819398b1984191b89143984143b991b8819398b1b4819841819391439841903143b991b4a8b198b1ba439143439585b4b6545043b34153415431)) = box27873_15_gram1_run0 := by decide +kernel

private def box27873_15_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_15_gram1_run0.bind (run row27873Orientation.signs 32 0x91b8a194b0948193914398b143a1984191b8b394a1948193914398b143a1984191b8a1948193914398b143a1984191b864b5a1948193914398b143a1984191b8a1948193914343a1))).map Grid.toRows)
private def box27873_15_gram1_run32 : Option (Grid 12) := box27873_15_gram1_run32Rows.map Grid.ofRows
private theorem box27873_15_gram1_run32_eq : (box27873_15_gram1_run0.bind (run row27873Orientation.signs 32 0x91b8a194b0948193914398b143a1984191b8b394a1948193914398b143a1984191b8a1948193914398b143a1984191b864b5a1948193914398b143a1984191b8a1948193914343a1)) = box27873_15_gram1_run32 := by decide +kernel

private def box27873_15_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_15_gram1_run32.bind (run row27873Orientation.signs 4 0x91b8a194b0948193))).map Grid.toRows)
private def box27873_15_gram1_run64 : Option (Grid 12) := box27873_15_gram1_run64Rows.map Grid.ofRows
private theorem box27873_15_gram1_run64_eq : (box27873_15_gram1_run32.bind (run row27873Orientation.signs 4 0x91b8a194b0948193)) = box27873_15_gram1_run64 := by decide +kernel

private theorem box27873_15_gram1_run : box27873_15_gram0_left.bind (run row27873Orientation.signs 68 0x91b8a194b0948193914398b143a1984191b8b394a1948193914398b143a1984191b8a1948193914398b143a1984191b864b5a1948193914398b143a1984191b8a1948193914343a1984191b8a194819398b1984191b89143984143b991b8819398b1b4819841819391439841903143b991b4a8b198b1ba439143439585b4b6545043b34153415431) = box27873_15_gram1_run64 :=
  run_from_eq row27873Orientation.signs 32 36 0x91b8a194b0948193914398b143a1984191b8b394a1948193914398b143a1984191b8a1948193914398b143a1984191b864b5a1948193914398b143a1984191b8a1948193914343a1984191b8a194819398b1984191b89143984143b991b8819398b1b4819841819391439841903143b991b4a8b198b1ba439143439585b4b6545043b34153415431 box27873_15_gram1_run0_eq (run_from_eq row27873Orientation.signs 32 4 0x91b8a194b0948193914398b143a1984191b8b394a1948193914398b143a1984191b8a1948193914398b143a1984191b864b5a1948193914398b143a1984191b8a1948193914343a1 box27873_15_gram1_run32_eq (box27873_15_gram1_run64_eq))

private def box27873_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_15_gram1_run64 0 0 1 7 (-93320802738941) false).map Grid.toRows)
private def box27873_15_gram1_left : Option (Grid 12) := box27873_15_gram1_leftRows.map Grid.ofRows
private theorem box27873_15_gram1_left_eq : splitChild? row27873Orientation.signs box27873_15_gram1_run64 0 0 1 7 (-93320802738941) false = box27873_15_gram1_left := by decide +kernel

private def box27873_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_15_gram1_run64 0 0 1 7 (-93320802738941) true).map Grid.toRows)
private def box27873_15_gram1_right : Option (Grid 12) := box27873_15_gram1_rightRows.map Grid.ofRows
private theorem box27873_15_gram1_right_eq : splitChild? row27873Orientation.signs box27873_15_gram1_run64 0 0 1 7 (-93320802738941) true = box27873_15_gram1_right := by decide +kernel

private def box27873_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_15_gram1_left.bind (run row27873Orientation.signs 19 0xa06260bab094ba43a06243a1b481a231a0313210218760b4ba94b394a394a194b094b0434031))).map Grid.toRows)
private def box27873_15_gram2_run0 : Option (Grid 12) := box27873_15_gram2_run0Rows.map Grid.ofRows
private theorem box27873_15_gram2_run0_eq : (box27873_15_gram1_left.bind (run row27873Orientation.signs 19 0xa06260bab094ba43a06243a1b481a231a0313210218760b4ba94b394a394a194b094b0434031)) = box27873_15_gram2_run0 := by decide +kernel

private theorem box27873_15_gram2_run : box27873_15_gram1_left.bind (run row27873Orientation.signs 19 0xa06260bab094ba43a06243a1b481a231a0313210218760b4ba94b394a394a194b094b0434031) = box27873_15_gram2_run0 :=
  box27873_15_gram2_run0_eq

def box27873_15_gram2 : Tree 12 := .close 19 0xa06260bab094ba43a06243a1b481a231a0313210218760b4ba94b394a394a194b094b0434031
private theorem box27873_15_gram2_checked : box27873_15_gram2.checkToFrom row27873Orientation.signs (fun _ => false) box27873_15_gram1_left = true :=
  Tree.checkToFrom_close_eq box27873_15_gram2_run (by decide +kernel)

private def box27873_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_15_gram1_right.bind (run row27873Orientation.signs 32 0x91b864a8a1948193a843914398b170b143a18651a84191b8b394a194619481939143b04398b143a1984191b8b28796a4a1948193914398b143a1b4818271984191b864a8a1948193a843914398b143a18651a841984191b871b4a19461948193914398b143a1b781984191b896a4a1948193914398b143a1984191b864a8a1948193914398b143a18651a841984191b8a19461948193914398b143a1984191b896a4a1948193914398b143a1984191b864a886b5a1948193a843914398b185b143a18651a841984191b8a394a19461948193914398b143a1984191b896a4a1948193914398b143a19841))).map Grid.toRows)
private def box27873_15_gram3_run0 : Option (Grid 12) := box27873_15_gram3_run0Rows.map Grid.ofRows
private theorem box27873_15_gram3_run0_eq : (box27873_15_gram1_right.bind (run row27873Orientation.signs 32 0x91b864a8a1948193a843914398b170b143a18651a84191b8b394a194619481939143b04398b143a1984191b8b28796a4a1948193914398b143a1b4818271984191b864a8a1948193a843914398b143a18651a841984191b871b4a19461948193914398b143a1b781984191b896a4a1948193914398b143a1984191b864a8a1948193914398b143a18651a841984191b8a19461948193914398b143a1984191b896a4a1948193914398b143a1984191b864a886b5a1948193a843914398b185b143a18651a841984191b8a394a19461948193914398b143a1984191b896a4a1948193914398b143a19841)) = box27873_15_gram3_run0 := by decide +kernel

private def box27873_15_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_15_gram3_run0.bind (run row27873Orientation.signs 32 0x91b864a8a1948193a843914398b170b143a18651a84191b8b394a194619481939143b04398b143a1984191b8b28796a4a1948193914398b143a1b4818271984191b864a8a1948193a843914398b143a18651a841984191b871b4a19461948193914398b143a1b781984191b896a4a1948193914398b143a1984191b864a8a1948193914398b143a18651a841984191b8a19461948193914398b143a1984191b896a4a1948193914398b1))).map Grid.toRows)
private def box27873_15_gram3_run32 : Option (Grid 12) := box27873_15_gram3_run32Rows.map Grid.ofRows
private theorem box27873_15_gram3_run32_eq : (box27873_15_gram3_run0.bind (run row27873Orientation.signs 32 0x91b864a8a1948193a843914398b170b143a18651a84191b8b394a194619481939143b04398b143a1984191b8b28796a4a1948193914398b143a1b4818271984191b864a8a1948193a843914398b143a18651a841984191b871b4a19461948193914398b143a1b781984191b896a4a1948193914398b143a1984191b864a8a1948193914398b143a18651a841984191b8a19461948193914398b143a1984191b896a4a1948193914398b1)) = box27873_15_gram3_run32 := by decide +kernel

private def box27873_15_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_15_gram3_run32.bind (run row27873Orientation.signs 32 0x91b864a8a1948193a843914398b170b143a18651a84191b8b394a194619481939143b04398b143a1984191b8b28796a4a1948193914398b143a1b4818271984191b864a8a1948193a843914398b143a18651a841984191b871b4a19461948193914398b143a1b7819841))).map Grid.toRows)
private def box27873_15_gram3_run64 : Option (Grid 12) := box27873_15_gram3_run64Rows.map Grid.ofRows
private theorem box27873_15_gram3_run64_eq : (box27873_15_gram3_run32.bind (run row27873Orientation.signs 32 0x91b864a8a1948193a843914398b170b143a18651a84191b8b394a194619481939143b04398b143a1984191b8b28796a4a1948193914398b143a1b4818271984191b864a8a1948193a843914398b143a18651a841984191b871b4a19461948193914398b143a1b7819841)) = box27873_15_gram3_run64 := by decide +kernel

private def box27873_15_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_15_gram3_run64.bind (run row27873Orientation.signs 21 0x91b864a8a1948193a843914398b170b143a18651a84191b8b394a194619481939143b04398b143a19841))).map Grid.toRows)
private def box27873_15_gram3_run96 : Option (Grid 12) := box27873_15_gram3_run96Rows.map Grid.ofRows
private theorem box27873_15_gram3_run96_eq : (box27873_15_gram3_run64.bind (run row27873Orientation.signs 21 0x91b864a8a1948193a843914398b170b143a18651a84191b8b394a194619481939143b04398b143a19841)) = box27873_15_gram3_run96 := by decide +kernel

private theorem box27873_15_gram3_run : box27873_15_gram1_right.bind (run row27873Orientation.signs 117 0x91b864a8a1948193a843914398b170b143a18651a84191b8b394a194619481939143b04398b143a1984191b8b28796a4a1948193914398b143a1b4818271984191b864a8a1948193a843914398b143a18651a841984191b871b4a19461948193914398b143a1b781984191b896a4a1948193914398b143a1984191b864a8a1948193914398b143a18651a841984191b8a19461948193914398b143a1984191b896a4a1948193914398b143a1984191b864a886b5a1948193a843914398b185b143a18651a841984191b8a394a19461948193914398b143a1984191b896a4a1948193914398b143a19841) = box27873_15_gram3_run96 :=
  run_from_eq row27873Orientation.signs 32 85 0x91b864a8a1948193a843914398b170b143a18651a84191b8b394a194619481939143b04398b143a1984191b8b28796a4a1948193914398b143a1b4818271984191b864a8a1948193a843914398b143a18651a841984191b871b4a19461948193914398b143a1b781984191b896a4a1948193914398b143a1984191b864a8a1948193914398b143a18651a841984191b8a19461948193914398b143a1984191b896a4a1948193914398b143a1984191b864a886b5a1948193a843914398b185b143a18651a841984191b8a394a19461948193914398b143a1984191b896a4a1948193914398b143a19841 box27873_15_gram3_run0_eq (run_from_eq row27873Orientation.signs 32 53 0x91b864a8a1948193a843914398b170b143a18651a84191b8b394a194619481939143b04398b143a1984191b8b28796a4a1948193914398b143a1b4818271984191b864a8a1948193a843914398b143a18651a841984191b871b4a19461948193914398b143a1b781984191b896a4a1948193914398b143a1984191b864a8a1948193914398b143a18651a841984191b8a19461948193914398b143a1984191b896a4a1948193914398b1 box27873_15_gram3_run32_eq (run_from_eq row27873Orientation.signs 32 21 0x91b864a8a1948193a843914398b170b143a18651a84191b8b394a194619481939143b04398b143a1984191b8b28796a4a1948193914398b143a1b4818271984191b864a8a1948193a843914398b143a18651a841984191b871b4a19461948193914398b143a1b7819841 box27873_15_gram3_run64_eq (box27873_15_gram3_run96_eq)))

private def box27873_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_15_gram3_run96 0 0 1 7 (-77534044490178) false).map Grid.toRows)
private def box27873_15_gram3_left : Option (Grid 12) := box27873_15_gram3_leftRows.map Grid.ofRows
private theorem box27873_15_gram3_left_eq : splitChild? row27873Orientation.signs box27873_15_gram3_run96 0 0 1 7 (-77534044490178) false = box27873_15_gram3_left := by decide +kernel

private def box27873_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_15_gram3_run96 0 0 1 7 (-77534044490178) true).map Grid.toRows)
private def box27873_15_gram3_right : Option (Grid 12) := box27873_15_gram3_rightRows.map Grid.ofRows
private theorem box27873_15_gram3_right_eq : splitChild? row27873Orientation.signs box27873_15_gram3_run96 0 0 1 7 (-77534044490178) true = box27873_15_gram3_right := by decide +kernel

private def box27873_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_15_gram3_left.bind (run row27873Orientation.signs 29 0x40a990a4a062a2319031403121b0321091b8b287218760b4a394a194b0948193b2739143b04398b173a143a1b781b48182719841a74173414031))).map Grid.toRows)
private def box27873_15_gram4_run0 : Option (Grid 12) := box27873_15_gram4_run0Rows.map Grid.ofRows
private theorem box27873_15_gram4_run0_eq : (box27873_15_gram3_left.bind (run row27873Orientation.signs 29 0x40a990a4a062a2319031403121b0321091b8b287218760b4a394a194b0948193b2739143b04398b173a143a1b781b48182719841a74173414031)) = box27873_15_gram4_run0 := by decide +kernel

private theorem box27873_15_gram4_run : box27873_15_gram3_left.bind (run row27873Orientation.signs 29 0x40a990a4a062a2319031403121b0321091b8b287218760b4a394a194b0948193b2739143b04398b173a143a1b781b48182719841a74173414031) = box27873_15_gram4_run0 :=
  box27873_15_gram4_run0_eq

def box27873_15_gram4 : Tree 12 := .close 29 0x40a990a4a062a2319031403121b0321091b8b287218760b4a394a194b0948193b2739143b04398b173a143a1b781b48182719841a74173414031
private theorem box27873_15_gram4_checked : box27873_15_gram4.checkToFrom row27873Orientation.signs (fun _ => false) box27873_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box27873_15_gram4_run (by decide +kernel)

private def box27873_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_15_gram3_right.bind (run row27873Orientation.signs 6 0xa0727051a7417541a231a031))).map Grid.toRows)
private def box27873_15_gram5_run0 : Option (Grid 12) := box27873_15_gram5_run0Rows.map Grid.ofRows
private theorem box27873_15_gram5_run0_eq : (box27873_15_gram3_right.bind (run row27873Orientation.signs 6 0xa0727051a7417541a231a031)) = box27873_15_gram5_run0 := by decide +kernel

private theorem box27873_15_gram5_run : box27873_15_gram3_right.bind (run row27873Orientation.signs 6 0xa0727051a7417541a231a031) = box27873_15_gram5_run0 :=
  box27873_15_gram5_run0_eq

def box27873_15_gram5 : Tree 12 := .close 6 0xa0727051a7417541a231a031
private theorem box27873_15_gram5_checked : box27873_15_gram5.checkToFrom row27873Orientation.signs (fun _ => false) box27873_15_gram3_right = true :=
  Tree.checkToFrom_close_eq box27873_15_gram5_run (by decide +kernel)

def box27873_15_gram3 : Tree 12 := .split 117 0x91b864a8a1948193a843914398b170b143a18651a84191b8b394a194619481939143b04398b143a1984191b8b28796a4a1948193914398b143a1b4818271984191b864a8a1948193a843914398b143a18651a841984191b871b4a19461948193914398b143a1b781984191b896a4a1948193914398b143a1984191b864a8a1948193914398b143a18651a841984191b8a19461948193914398b143a1984191b896a4a1948193914398b143a1984191b864a886b5a1948193a843914398b185b143a18651a841984191b8a394a19461948193914398b143a1984191b896a4a1948193914398b143a19841 1 7 (-77534044490178) box27873_15_gram4 box27873_15_gram5
private theorem box27873_15_gram3_checked : box27873_15_gram3.checkToFrom row27873Orientation.signs (fun _ => false) box27873_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box27873_15_gram3_run box27873_15_gram3_left_eq box27873_15_gram3_right_eq box27873_15_gram4_checked box27873_15_gram5_checked

def box27873_15_gram1 : Tree 12 := .split 68 0x91b8a194b0948193914398b143a1984191b8b394a1948193914398b143a1984191b8a1948193914398b143a1984191b864b5a1948193914398b143a1984191b8a1948193914343a1984191b8a194819398b1984191b89143984143b991b8819398b1b4819841819391439841903143b991b4a8b198b1ba439143439585b4b6545043b34153415431 1 7 (-93320802738941) box27873_15_gram2 box27873_15_gram3
private theorem box27873_15_gram1_checked : box27873_15_gram1.checkToFrom row27873Orientation.signs (fun _ => false) box27873_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27873_15_gram1_run box27873_15_gram1_left_eq box27873_15_gram1_right_eq box27873_15_gram2_checked box27873_15_gram3_checked

private def box27873_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_15_gram0_right.bind (run row27873Orientation.signs 10 0x43b8b34143b8b34143b8b34143b871b4b781b341))).map Grid.toRows)
private def box27873_15_gram6_run0 : Option (Grid 12) := box27873_15_gram6_run0Rows.map Grid.ofRows
private theorem box27873_15_gram6_run0_eq : (box27873_15_gram0_right.bind (run row27873Orientation.signs 10 0x43b8b34143b8b34143b8b34143b871b4b781b341)) = box27873_15_gram6_run0 := by decide +kernel

private theorem box27873_15_gram6_run : box27873_15_gram0_right.bind (run row27873Orientation.signs 10 0x43b8b34143b8b34143b8b34143b871b4b781b341) = box27873_15_gram6_run0 :=
  box27873_15_gram6_run0_eq

private def box27873_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_15_gram6_run0 0 0 1 7 (-93177263977961) false).map Grid.toRows)
private def box27873_15_gram6_left : Option (Grid 12) := box27873_15_gram6_leftRows.map Grid.ofRows
private theorem box27873_15_gram6_left_eq : splitChild? row27873Orientation.signs box27873_15_gram6_run0 0 0 1 7 (-93177263977961) false = box27873_15_gram6_left := by decide +kernel

private def box27873_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_15_gram6_run0 0 0 1 7 (-93177263977961) true).map Grid.toRows)
private def box27873_15_gram6_right : Option (Grid 12) := box27873_15_gram6_rightRows.map Grid.ofRows
private theorem box27873_15_gram6_right_eq : splitChild? row27873Orientation.signs box27873_15_gram6_run0 0 0 1 7 (-93177263977961) true = box27873_15_gram6_right := by decide +kernel

private def box27873_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_15_gram6_left.bind (run row27873Orientation.signs 21 0x43b8b34143b8b34143b8b34143b8b34143b8b34143b8b34143b8b34143b8b34143b8b287b7818271b341))).map Grid.toRows)
private def box27873_15_gram7_run0 : Option (Grid 12) := box27873_15_gram7_run0Rows.map Grid.ofRows
private theorem box27873_15_gram7_run0_eq : (box27873_15_gram6_left.bind (run row27873Orientation.signs 21 0x43b8b34143b8b34143b8b34143b8b34143b8b34143b8b34143b8b34143b8b34143b8b287b7818271b341)) = box27873_15_gram7_run0 := by decide +kernel

private theorem box27873_15_gram7_run : box27873_15_gram6_left.bind (run row27873Orientation.signs 21 0x43b8b34143b8b34143b8b34143b8b34143b8b34143b8b34143b8b34143b8b34143b8b287b7818271b341) = box27873_15_gram7_run0 :=
  box27873_15_gram7_run0_eq

private def box27873_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_15_gram7_run0 0 0 3 4 (145819860902994) false).map Grid.toRows)
private def box27873_15_gram7_left : Option (Grid 12) := box27873_15_gram7_leftRows.map Grid.ofRows
private theorem box27873_15_gram7_left_eq : splitChild? row27873Orientation.signs box27873_15_gram7_run0 0 0 3 4 (145819860902994) false = box27873_15_gram7_left := by decide +kernel

private def box27873_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_15_gram7_run0 0 0 3 4 (145819860902994) true).map Grid.toRows)
private def box27873_15_gram7_right : Option (Grid 12) := box27873_15_gram7_rightRows.map Grid.ofRows
private theorem box27873_15_gram7_right_eq : splitChild? row27873Orientation.signs box27873_15_gram7_run0 0 0 3 4 (145819860902994) true = box27873_15_gram7_right := by decide +kernel

private def box27873_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_15_gram7_left.bind (run row27873Orientation.signs 10 0x321021b0a394a194a094b08491438043b0414031))).map Grid.toRows)
private def box27873_15_gram8_run0 : Option (Grid 12) := box27873_15_gram8_run0Rows.map Grid.ofRows
private theorem box27873_15_gram8_run0_eq : (box27873_15_gram7_left.bind (run row27873Orientation.signs 10 0x321021b0a394a194a094b08491438043b0414031)) = box27873_15_gram8_run0 := by decide +kernel

private theorem box27873_15_gram8_run : box27873_15_gram7_left.bind (run row27873Orientation.signs 10 0x321021b0a394a194a094b08491438043b0414031) = box27873_15_gram8_run0 :=
  box27873_15_gram8_run0_eq

private def box27873_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_15_gram8_run0 0 0 1 7 (-109037925739233) false).map Grid.toRows)
private def box27873_15_gram8_left : Option (Grid 12) := box27873_15_gram8_leftRows.map Grid.ofRows
private theorem box27873_15_gram8_left_eq : splitChild? row27873Orientation.signs box27873_15_gram8_run0 0 0 1 7 (-109037925739233) false = box27873_15_gram8_left := by decide +kernel

private def box27873_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_15_gram8_run0 0 0 1 7 (-109037925739233) true).map Grid.toRows)
private def box27873_15_gram8_right : Option (Grid 12) := box27873_15_gram8_rightRows.map Grid.ofRows
private theorem box27873_15_gram8_right_eq : splitChild? row27873Orientation.signs box27873_15_gram8_run0 0 0 1 7 (-109037925739233) true = box27873_15_gram8_right := by decide +kernel

private def box27873_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_15_gram8_left.bind (run row27873Orientation.signs 8 0xa062a23160212130321032a121303271))).map Grid.toRows)
private def box27873_15_gram9_run0 : Option (Grid 12) := box27873_15_gram9_run0Rows.map Grid.ofRows
private theorem box27873_15_gram9_run0_eq : (box27873_15_gram8_left.bind (run row27873Orientation.signs 8 0xa062a23160212130321032a121303271)) = box27873_15_gram9_run0 := by decide +kernel

private theorem box27873_15_gram9_run : box27873_15_gram8_left.bind (run row27873Orientation.signs 8 0xa062a23160212130321032a121303271) = box27873_15_gram9_run0 :=
  box27873_15_gram9_run0_eq

def box27873_15_gram9 : Tree 12 := .close 8 0xa062a23160212130321032a121303271
private theorem box27873_15_gram9_checked : box27873_15_gram9.checkToFrom row27873Orientation.signs (fun _ => false) box27873_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box27873_15_gram9_run (by decide +kernel)

private theorem box27873_15_gram10_run : box27873_15_gram8_right.bind (run row27873Orientation.signs 0 0x0) = box27873_15_gram8_right :=
  run_from_zero row27873Orientation.signs 0 box27873_15_gram8_right

private def box27873_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_15_gram8_right 0 0 3 4 (134830688280720) false).map Grid.toRows)
private def box27873_15_gram10_left : Option (Grid 12) := box27873_15_gram10_leftRows.map Grid.ofRows
private theorem box27873_15_gram10_left_eq : splitChild? row27873Orientation.signs box27873_15_gram8_right 0 0 3 4 (134830688280720) false = box27873_15_gram10_left := by decide +kernel

private def box27873_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_15_gram8_right 0 0 3 4 (134830688280720) true).map Grid.toRows)
private def box27873_15_gram10_right : Option (Grid 12) := box27873_15_gram10_rightRows.map Grid.ofRows
private theorem box27873_15_gram10_right_eq : splitChild? row27873Orientation.signs box27873_15_gram8_right 0 0 3 4 (134830688280720) true = box27873_15_gram10_right := by decide +kernel

private def box27873_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_15_gram10_left.bind (run row27873Orientation.signs 10 0xa06260a1a231a0312130a394a194914332717341))).map Grid.toRows)
private def box27873_15_gram11_run0 : Option (Grid 12) := box27873_15_gram11_run0Rows.map Grid.ofRows
private theorem box27873_15_gram11_run0_eq : (box27873_15_gram10_left.bind (run row27873Orientation.signs 10 0xa06260a1a231a0312130a394a194914332717341)) = box27873_15_gram11_run0 := by decide +kernel

private theorem box27873_15_gram11_run : box27873_15_gram10_left.bind (run row27873Orientation.signs 10 0xa06260a1a231a0312130a394a194914332717341) = box27873_15_gram11_run0 :=
  box27873_15_gram11_run0_eq

def box27873_15_gram11 : Tree 12 := .close 10 0xa06260a1a231a0312130a394a194914332717341
private theorem box27873_15_gram11_checked : box27873_15_gram11.checkToFrom row27873Orientation.signs (fun _ => false) box27873_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box27873_15_gram11_run (by decide +kernel)

private def box27873_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_15_gram10_right.bind (run row27873Orientation.signs 16 0x40a990a440a3a06260a1a231a03121b0a394a194b084914390438043b0414031))).map Grid.toRows)
private def box27873_15_gram12_run0 : Option (Grid 12) := box27873_15_gram12_run0Rows.map Grid.ofRows
private theorem box27873_15_gram12_run0_eq : (box27873_15_gram10_right.bind (run row27873Orientation.signs 16 0x40a990a440a3a06260a1a231a03121b0a394a194b084914390438043b0414031)) = box27873_15_gram12_run0 := by decide +kernel

private theorem box27873_15_gram12_run : box27873_15_gram10_right.bind (run row27873Orientation.signs 16 0x40a990a440a3a06260a1a231a03121b0a394a194b084914390438043b0414031) = box27873_15_gram12_run0 :=
  box27873_15_gram12_run0_eq

def box27873_15_gram12 : Tree 12 := .close 16 0x40a990a440a3a06260a1a231a03121b0a394a194b084914390438043b0414031
private theorem box27873_15_gram12_checked : box27873_15_gram12.checkToFrom row27873Orientation.signs (fun _ => false) box27873_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box27873_15_gram12_run (by decide +kernel)

def box27873_15_gram10 : Tree 12 := .split 0 0x0 3 4 (134830688280720) box27873_15_gram11 box27873_15_gram12
private theorem box27873_15_gram10_checked : box27873_15_gram10.checkToFrom row27873Orientation.signs (fun _ => false) box27873_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box27873_15_gram10_run box27873_15_gram10_left_eq box27873_15_gram10_right_eq box27873_15_gram11_checked box27873_15_gram12_checked

def box27873_15_gram8 : Tree 12 := .split 10 0x321021b0a394a194a094b08491438043b0414031 1 7 (-109037925739233) box27873_15_gram9 box27873_15_gram10
private theorem box27873_15_gram8_checked : box27873_15_gram8.checkToFrom row27873Orientation.signs (fun _ => false) box27873_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box27873_15_gram8_run box27873_15_gram8_left_eq box27873_15_gram8_right_eq box27873_15_gram9_checked box27873_15_gram10_checked

private def box27873_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_15_gram7_right.bind (run row27873Orientation.signs 14 0xa231321021b0a194b0839140a394a094b384914390438043b0414031))).map Grid.toRows)
private def box27873_15_gram13_run0 : Option (Grid 12) := box27873_15_gram13_run0Rows.map Grid.ofRows
private theorem box27873_15_gram13_run0_eq : (box27873_15_gram7_right.bind (run row27873Orientation.signs 14 0xa231321021b0a194b0839140a394a094b384914390438043b0414031)) = box27873_15_gram13_run0 := by decide +kernel

private theorem box27873_15_gram13_run : box27873_15_gram7_right.bind (run row27873Orientation.signs 14 0xa231321021b0a194b0839140a394a094b384914390438043b0414031) = box27873_15_gram13_run0 :=
  box27873_15_gram13_run0_eq

private def box27873_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_15_gram13_run0 0 0 1 7 (-109037925739233) false).map Grid.toRows)
private def box27873_15_gram13_left : Option (Grid 12) := box27873_15_gram13_leftRows.map Grid.ofRows
private theorem box27873_15_gram13_left_eq : splitChild? row27873Orientation.signs box27873_15_gram13_run0 0 0 1 7 (-109037925739233) false = box27873_15_gram13_left := by decide +kernel

private def box27873_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_15_gram13_run0 0 0 1 7 (-109037925739233) true).map Grid.toRows)
private def box27873_15_gram13_right : Option (Grid 12) := box27873_15_gram13_rightRows.map Grid.ofRows
private theorem box27873_15_gram13_right_eq : splitChild? row27873Orientation.signs box27873_15_gram13_run0 0 0 1 7 (-109037925739233) true = box27873_15_gram13_right := by decide +kernel

private def box27873_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_15_gram13_left.bind (run row27873Orientation.signs 11 0xa062a23160212130321032a121303210217332717341))).map Grid.toRows)
private def box27873_15_gram14_run0 : Option (Grid 12) := box27873_15_gram14_run0Rows.map Grid.ofRows
private theorem box27873_15_gram14_run0_eq : (box27873_15_gram13_left.bind (run row27873Orientation.signs 11 0xa062a23160212130321032a121303210217332717341)) = box27873_15_gram14_run0 := by decide +kernel

private theorem box27873_15_gram14_run : box27873_15_gram13_left.bind (run row27873Orientation.signs 11 0xa062a23160212130321032a121303210217332717341) = box27873_15_gram14_run0 :=
  box27873_15_gram14_run0_eq

def box27873_15_gram14 : Tree 12 := .close 11 0xa062a23160212130321032a121303210217332717341
private theorem box27873_15_gram14_checked : box27873_15_gram14.checkToFrom row27873Orientation.signs (fun _ => false) box27873_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box27873_15_gram14_run (by decide +kernel)

private def box27873_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_15_gram13_right.bind (run row27873Orientation.signs 2 0x70317341))).map Grid.toRows)
private def box27873_15_gram15_run0 : Option (Grid 12) := box27873_15_gram15_run0Rows.map Grid.ofRows
private theorem box27873_15_gram15_run0_eq : (box27873_15_gram13_right.bind (run row27873Orientation.signs 2 0x70317341)) = box27873_15_gram15_run0 := by decide +kernel

private theorem box27873_15_gram15_run : box27873_15_gram13_right.bind (run row27873Orientation.signs 2 0x70317341) = box27873_15_gram15_run0 :=
  box27873_15_gram15_run0_eq

private def box27873_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_15_gram15_run0 0 0 3 4 (156809033525268) false).map Grid.toRows)
private def box27873_15_gram15_left : Option (Grid 12) := box27873_15_gram15_leftRows.map Grid.ofRows
private theorem box27873_15_gram15_left_eq : splitChild? row27873Orientation.signs box27873_15_gram15_run0 0 0 3 4 (156809033525268) false = box27873_15_gram15_left := by decide +kernel

private def box27873_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_15_gram15_run0 0 0 3 4 (156809033525268) true).map Grid.toRows)
private def box27873_15_gram15_right : Option (Grid 12) := box27873_15_gram15_rightRows.map Grid.ofRows
private theorem box27873_15_gram15_right_eq : splitChild? row27873Orientation.signs box27873_15_gram15_run0 0 0 3 4 (156809033525268) true = box27873_15_gram15_right := by decide +kernel

private def box27873_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_15_gram15_left.bind (run row27873Orientation.signs 10 0xa072a23121b03270a740a0949043b04170414031))).map Grid.toRows)
private def box27873_15_gram16_run0 : Option (Grid 12) := box27873_15_gram16_run0Rows.map Grid.ofRows
private theorem box27873_15_gram16_run0_eq : (box27873_15_gram15_left.bind (run row27873Orientation.signs 10 0xa072a23121b03270a740a0949043b04170414031)) = box27873_15_gram16_run0 := by decide +kernel

private theorem box27873_15_gram16_run : box27873_15_gram15_left.bind (run row27873Orientation.signs 10 0xa072a23121b03270a740a0949043b04170414031) = box27873_15_gram16_run0 :=
  box27873_15_gram16_run0_eq

def box27873_15_gram16 : Tree 12 := .close 10 0xa072a23121b03270a740a0949043b04170414031
private theorem box27873_15_gram16_checked : box27873_15_gram16.checkToFrom row27873Orientation.signs (fun _ => false) box27873_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box27873_15_gram16_run (by decide +kernel)

private def box27873_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_15_gram15_right.bind (run row27873Orientation.signs 15 0xa73232a1a2313270213032a7a394a19491839843a7439143734170414031))).map Grid.toRows)
private def box27873_15_gram17_run0 : Option (Grid 12) := box27873_15_gram17_run0Rows.map Grid.ofRows
private theorem box27873_15_gram17_run0_eq : (box27873_15_gram15_right.bind (run row27873Orientation.signs 15 0xa73232a1a2313270213032a7a394a19491839843a7439143734170414031)) = box27873_15_gram17_run0 := by decide +kernel

private theorem box27873_15_gram17_run : box27873_15_gram15_right.bind (run row27873Orientation.signs 15 0xa73232a1a2313270213032a7a394a19491839843a7439143734170414031) = box27873_15_gram17_run0 :=
  box27873_15_gram17_run0_eq

def box27873_15_gram17 : Tree 12 := .close 15 0xa73232a1a2313270213032a7a394a19491839843a7439143734170414031
private theorem box27873_15_gram17_checked : box27873_15_gram17.checkToFrom row27873Orientation.signs (fun _ => false) box27873_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box27873_15_gram17_run (by decide +kernel)

def box27873_15_gram15 : Tree 12 := .split 2 0x70317341 3 4 (156809033525268) box27873_15_gram16 box27873_15_gram17
private theorem box27873_15_gram15_checked : box27873_15_gram15.checkToFrom row27873Orientation.signs (fun _ => false) box27873_15_gram13_right = true :=
  Tree.checkToFrom_split_eq box27873_15_gram15_run box27873_15_gram15_left_eq box27873_15_gram15_right_eq box27873_15_gram16_checked box27873_15_gram17_checked

def box27873_15_gram13 : Tree 12 := .split 14 0xa231321021b0a194b0839140a394a094b384914390438043b0414031 1 7 (-109037925739233) box27873_15_gram14 box27873_15_gram15
private theorem box27873_15_gram13_checked : box27873_15_gram13.checkToFrom row27873Orientation.signs (fun _ => false) box27873_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box27873_15_gram13_run box27873_15_gram13_left_eq box27873_15_gram13_right_eq box27873_15_gram14_checked box27873_15_gram15_checked

def box27873_15_gram7 : Tree 12 := .split 21 0x43b8b34143b8b34143b8b34143b8b34143b8b34143b8b34143b8b34143b8b34143b8b287b7818271b341 3 4 (145819860902994) box27873_15_gram8 box27873_15_gram13
private theorem box27873_15_gram7_checked : box27873_15_gram7.checkToFrom row27873Orientation.signs (fun _ => false) box27873_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box27873_15_gram7_run box27873_15_gram7_left_eq box27873_15_gram7_right_eq box27873_15_gram8_checked box27873_15_gram13_checked

private def box27873_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_15_gram6_right.bind (run row27873Orientation.signs 18 0x43b8b34143b8b34143b8b34143b8b34143b8b34143b8b34143b8b34143b89174b741b341))).map Grid.toRows)
private def box27873_15_gram18_run0 : Option (Grid 12) := box27873_15_gram18_run0Rows.map Grid.ofRows
private theorem box27873_15_gram18_run0_eq : (box27873_15_gram6_right.bind (run row27873Orientation.signs 18 0x43b8b34143b8b34143b8b34143b8b34143b8b34143b8b34143b8b34143b89174b741b341)) = box27873_15_gram18_run0 := by decide +kernel

private theorem box27873_15_gram18_run : box27873_15_gram6_right.bind (run row27873Orientation.signs 18 0x43b8b34143b8b34143b8b34143b8b34143b8b34143b8b34143b8b34143b89174b741b341) = box27873_15_gram18_run0 :=
  box27873_15_gram18_run0_eq

private def box27873_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_15_gram18_run0 0 0 3 4 (145819860902994) false).map Grid.toRows)
private def box27873_15_gram18_left : Option (Grid 12) := box27873_15_gram18_leftRows.map Grid.ofRows
private theorem box27873_15_gram18_left_eq : splitChild? row27873Orientation.signs box27873_15_gram18_run0 0 0 3 4 (145819860902994) false = box27873_15_gram18_left := by decide +kernel

private def box27873_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_15_gram18_run0 0 0 3 4 (145819860902994) true).map Grid.toRows)
private def box27873_15_gram18_right : Option (Grid 12) := box27873_15_gram18_rightRows.map Grid.ofRows
private theorem box27873_15_gram18_right_eq : splitChild? row27873Orientation.signs box27873_15_gram18_run0 0 0 3 4 (145819860902994) true = box27873_15_gram18_right := by decide +kernel

private def box27873_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_15_gram18_left.bind (run row27873Orientation.signs 12 0xa231a03170b4a394a194b0849143b0438043b341b0414031))).map Grid.toRows)
private def box27873_15_gram19_run0 : Option (Grid 12) := box27873_15_gram19_run0Rows.map Grid.ofRows
private theorem box27873_15_gram19_run0_eq : (box27873_15_gram18_left.bind (run row27873Orientation.signs 12 0xa231a03170b4a394a194b0849143b0438043b341b0414031)) = box27873_15_gram19_run0 := by decide +kernel

private theorem box27873_15_gram19_run : box27873_15_gram18_left.bind (run row27873Orientation.signs 12 0xa231a03170b4a394a194b0849143b0438043b341b0414031) = box27873_15_gram19_run0 :=
  box27873_15_gram19_run0_eq

private def box27873_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_15_gram19_run0 0 0 1 7 (-77316602216690) false).map Grid.toRows)
private def box27873_15_gram19_left : Option (Grid 12) := box27873_15_gram19_leftRows.map Grid.ofRows
private theorem box27873_15_gram19_left_eq : splitChild? row27873Orientation.signs box27873_15_gram19_run0 0 0 1 7 (-77316602216690) false = box27873_15_gram19_left := by decide +kernel

private def box27873_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_15_gram19_run0 0 0 1 7 (-77316602216690) true).map Grid.toRows)
private def box27873_15_gram19_right : Option (Grid 12) := box27873_15_gram19_rightRows.map Grid.ofRows
private theorem box27873_15_gram19_right_eq : splitChild? row27873Orientation.signs box27873_15_gram19_run0 0 0 1 7 (-77316602216690) true = box27873_15_gram19_right := by decide +kernel

private def box27873_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_15_gram19_left.bind (run row27873Orientation.signs 3 0xb287b7818271))).map Grid.toRows)
private def box27873_15_gram20_run0 : Option (Grid 12) := box27873_15_gram20_run0Rows.map Grid.ofRows
private theorem box27873_15_gram20_run0_eq : (box27873_15_gram19_left.bind (run row27873Orientation.signs 3 0xb287b7818271)) = box27873_15_gram20_run0 := by decide +kernel

private theorem box27873_15_gram20_run : box27873_15_gram19_left.bind (run row27873Orientation.signs 3 0xb287b7818271) = box27873_15_gram20_run0 :=
  box27873_15_gram20_run0_eq

private def box27873_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_15_gram20_run0 0 0 3 4 (134830688280720) false).map Grid.toRows)
private def box27873_15_gram20_left : Option (Grid 12) := box27873_15_gram20_leftRows.map Grid.ofRows
private theorem box27873_15_gram20_left_eq : splitChild? row27873Orientation.signs box27873_15_gram20_run0 0 0 3 4 (134830688280720) false = box27873_15_gram20_left := by decide +kernel

private def box27873_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_15_gram20_run0 0 0 3 4 (134830688280720) true).map Grid.toRows)
private def box27873_15_gram20_right : Option (Grid 12) := box27873_15_gram20_rightRows.map Grid.ofRows
private theorem box27873_15_gram20_right_eq : splitChild? row27873Orientation.signs box27873_15_gram20_run0 0 0 3 4 (134830688280720) true = box27873_15_gram20_right := by decide +kernel

private def box27873_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_15_gram20_left.bind (run row27873Orientation.signs 18 0xa07270b1a741a231a03121b03210a394a194b084b2739143b0438043b3417341403121b0))).map Grid.toRows)
private def box27873_15_gram21_run0 : Option (Grid 12) := box27873_15_gram21_run0Rows.map Grid.ofRows
private theorem box27873_15_gram21_run0_eq : (box27873_15_gram20_left.bind (run row27873Orientation.signs 18 0xa07270b1a741a231a03121b03210a394a194b084b2739143b0438043b3417341403121b0)) = box27873_15_gram21_run0 := by decide +kernel

private theorem box27873_15_gram21_run : box27873_15_gram20_left.bind (run row27873Orientation.signs 18 0xa07270b1a741a231a03121b03210a394a194b084b2739143b0438043b3417341403121b0) = box27873_15_gram21_run0 :=
  box27873_15_gram21_run0_eq

def box27873_15_gram21 : Tree 12 := .close 18 0xa07270b1a741a231a03121b03210a394a194b084b2739143b0438043b3417341403121b0
private theorem box27873_15_gram21_checked : box27873_15_gram21.checkToFrom row27873Orientation.signs (fun _ => false) box27873_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box27873_15_gram21_run (by decide +kernel)

private def box27873_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_15_gram20_right.bind (run row27873Orientation.signs 7 0xa07270b17091a741a231a1949143))).map Grid.toRows)
private def box27873_15_gram22_run0 : Option (Grid 12) := box27873_15_gram22_run0Rows.map Grid.ofRows
private theorem box27873_15_gram22_run0_eq : (box27873_15_gram20_right.bind (run row27873Orientation.signs 7 0xa07270b17091a741a231a1949143)) = box27873_15_gram22_run0 := by decide +kernel

private theorem box27873_15_gram22_run : box27873_15_gram20_right.bind (run row27873Orientation.signs 7 0xa07270b17091a741a231a1949143) = box27873_15_gram22_run0 :=
  box27873_15_gram22_run0_eq

def box27873_15_gram22 : Tree 12 := .close 7 0xa07270b17091a741a231a1949143
private theorem box27873_15_gram22_checked : box27873_15_gram22.checkToFrom row27873Orientation.signs (fun _ => false) box27873_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box27873_15_gram22_run (by decide +kernel)

def box27873_15_gram20 : Tree 12 := .split 3 0xb287b7818271 3 4 (134830688280720) box27873_15_gram21 box27873_15_gram22
private theorem box27873_15_gram20_checked : box27873_15_gram20.checkToFrom row27873Orientation.signs (fun _ => false) box27873_15_gram19_left = true :=
  Tree.checkToFrom_split_eq box27873_15_gram20_run box27873_15_gram20_left_eq box27873_15_gram20_right_eq box27873_15_gram21_checked box27873_15_gram22_checked

private def box27873_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_15_gram19_right.bind (run row27873Orientation.signs 4 0xa07270b1b741a741))).map Grid.toRows)
private def box27873_15_gram23_run0 : Option (Grid 12) := box27873_15_gram23_run0Rows.map Grid.ofRows
private theorem box27873_15_gram23_run0_eq : (box27873_15_gram19_right.bind (run row27873Orientation.signs 4 0xa07270b1b741a741)) = box27873_15_gram23_run0 := by decide +kernel

private theorem box27873_15_gram23_run : box27873_15_gram19_right.bind (run row27873Orientation.signs 4 0xa07270b1b741a741) = box27873_15_gram23_run0 :=
  box27873_15_gram23_run0_eq

def box27873_15_gram23 : Tree 12 := .close 4 0xa07270b1b741a741
private theorem box27873_15_gram23_checked : box27873_15_gram23.checkToFrom row27873Orientation.signs (fun _ => false) box27873_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box27873_15_gram23_run (by decide +kernel)

def box27873_15_gram19 : Tree 12 := .split 12 0xa231a03170b4a394a194b0849143b0438043b341b0414031 1 7 (-77316602216690) box27873_15_gram20 box27873_15_gram23
private theorem box27873_15_gram19_checked : box27873_15_gram19.checkToFrom row27873Orientation.signs (fun _ => false) box27873_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box27873_15_gram19_run box27873_15_gram19_left_eq box27873_15_gram19_right_eq box27873_15_gram20_checked box27873_15_gram23_checked

private def box27873_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_15_gram18_right.bind (run row27873Orientation.signs 18 0x40a990a4a07270b1a281a871a7419031a19471947094b084a843914390438043b0414031))).map Grid.toRows)
private def box27873_15_gram24_run0 : Option (Grid 12) := box27873_15_gram24_run0Rows.map Grid.ofRows
private theorem box27873_15_gram24_run0_eq : (box27873_15_gram18_right.bind (run row27873Orientation.signs 18 0x40a990a4a07270b1a281a871a7419031a19471947094b084a843914390438043b0414031)) = box27873_15_gram24_run0 := by decide +kernel

private theorem box27873_15_gram24_run : box27873_15_gram18_right.bind (run row27873Orientation.signs 18 0x40a990a4a07270b1a281a871a7419031a19471947094b084a843914390438043b0414031) = box27873_15_gram24_run0 :=
  box27873_15_gram24_run0_eq

def box27873_15_gram24 : Tree 12 := .close 18 0x40a990a4a07270b1a281a871a7419031a19471947094b084a843914390438043b0414031
private theorem box27873_15_gram24_checked : box27873_15_gram24.checkToFrom row27873Orientation.signs (fun _ => false) box27873_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box27873_15_gram24_run (by decide +kernel)

def box27873_15_gram18 : Tree 12 := .split 18 0x43b8b34143b8b34143b8b34143b8b34143b8b34143b8b34143b8b34143b89174b741b341 3 4 (145819860902994) box27873_15_gram19 box27873_15_gram24
private theorem box27873_15_gram18_checked : box27873_15_gram18.checkToFrom row27873Orientation.signs (fun _ => false) box27873_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box27873_15_gram18_run box27873_15_gram18_left_eq box27873_15_gram18_right_eq box27873_15_gram19_checked box27873_15_gram24_checked

def box27873_15_gram6 : Tree 12 := .split 10 0x43b8b34143b8b34143b8b34143b871b4b781b341 1 7 (-93177263977961) box27873_15_gram7 box27873_15_gram18
private theorem box27873_15_gram6_checked : box27873_15_gram6.checkToFrom row27873Orientation.signs (fun _ => false) box27873_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27873_15_gram6_run box27873_15_gram6_left_eq box27873_15_gram6_right_eq box27873_15_gram7_checked box27873_15_gram18_checked

def box27873_15_gram0 : Tree 12 := .split 19 0x321084b154b1b4812130321081b4b784b1847184a87484b1b48121303210b18484b1a0412130 3 4 (123841515658447) box27873_15_gram1 box27873_15_gram6
private theorem box27873_15_gram0_checked : box27873_15_gram0.checkToFrom row27873Orientation.signs (fun _ => false) box27873_15_start = true :=
  Tree.checkToFrom_split_eq box27873_15_gram0_run box27873_15_gram0_left_eq box27873_15_gram0_right_eq box27873_15_gram1_checked box27873_15_gram6_checked

def box27873_15 : CoherenceTree 12 := .box box27873_15_gram0

theorem box27873_15_checked : box27873_15.withAngles row27873Pattern row27873Orientation.signs row27873Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27873Pattern) (s := row27873Orientation.signs) (cuts := row27873Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27873_15_gram0)
    box27873_15_start_eq box27873_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
