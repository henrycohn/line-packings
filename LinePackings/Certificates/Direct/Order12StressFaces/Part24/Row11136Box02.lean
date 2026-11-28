module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11136Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11136Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11136 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11136_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11136Pattern row11136Cuts (205265626766245, 206004498580110)))).map Grid.toRows)
private def box11136_2_start : Option (Grid 12) := box11136_2_startRows.map Grid.ofRows
private theorem box11136_2_start_eq : (some (angleStart row11136Pattern row11136Cuts (205265626766245, 206004498580110))) = box11136_2_start := by decide +kernel

private def box11136_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_2_start.bind (run row11136Orientation.signs 8 0x3210214086b993a895a753a795b654b6))).map Grid.toRows)
private def box11136_2_gram0_run0 : Option (Grid 12) := box11136_2_gram0_run0Rows.map Grid.ofRows
private theorem box11136_2_gram0_run0_eq : (box11136_2_start.bind (run row11136Orientation.signs 8 0x3210214086b993a895a753a795b654b6)) = box11136_2_gram0_run0 := by decide +kernel

private theorem box11136_2_gram0_run : box11136_2_start.bind (run row11136Orientation.signs 8 0x3210214086b993a895a753a795b654b6) = box11136_2_gram0_run0 :=
  box11136_2_gram0_run0_eq

private def box11136_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_2_gram0_run0 0 0 4 7 (-126195800567349) false).map Grid.toRows)
private def box11136_2_gram0_left : Option (Grid 12) := box11136_2_gram0_leftRows.map Grid.ofRows
private theorem box11136_2_gram0_left_eq : splitChild? row11136Orientation.signs box11136_2_gram0_run0 0 0 4 7 (-126195800567349) false = box11136_2_gram0_left := by decide +kernel

private def box11136_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_2_gram0_run0 0 0 4 7 (-126195800567349) true).map Grid.toRows)
private def box11136_2_gram0_right : Option (Grid 12) := box11136_2_gram0_rightRows.map Grid.ofRows
private theorem box11136_2_gram0_right_eq : splitChild? row11136Orientation.signs box11136_2_gram0_run0 0 0 4 7 (-126195800567349) true = box11136_2_gram0_right := by decide +kernel

private theorem box11136_2_gram1_run : box11136_2_gram0_left.bind (run row11136Orientation.signs 0 0x0) = box11136_2_gram0_left :=
  run_from_zero row11136Orientation.signs 0 box11136_2_gram0_left

private def box11136_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_2_gram0_left 0 0 4 7 (-166100149573730) false).map Grid.toRows)
private def box11136_2_gram1_left : Option (Grid 12) := box11136_2_gram1_leftRows.map Grid.ofRows
private theorem box11136_2_gram1_left_eq : splitChild? row11136Orientation.signs box11136_2_gram0_left 0 0 4 7 (-166100149573730) false = box11136_2_gram1_left := by decide +kernel

private def box11136_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_2_gram0_left 0 0 4 7 (-166100149573730) true).map Grid.toRows)
private def box11136_2_gram1_right : Option (Grid 12) := box11136_2_gram1_rightRows.map Grid.ofRows
private theorem box11136_2_gram1_right_eq : splitChild? row11136Orientation.signs box11136_2_gram0_left 0 0 4 7 (-166100149573730) true = box11136_2_gram1_right := by decide +kernel

private def box11136_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_2_gram1_left.bind (run row11136Orientation.signs 20 0x321021b66194b2543254b1839143534293b8b39853b7b9a754a743a78194b3749374917484a34371))).map Grid.toRows)
private def box11136_2_gram2_run0 : Option (Grid 12) := box11136_2_gram2_run0Rows.map Grid.ofRows
private theorem box11136_2_gram2_run0_eq : (box11136_2_gram1_left.bind (run row11136Orientation.signs 20 0x321021b66194b2543254b1839143534293b8b39853b7b9a754a743a78194b3749374917484a34371)) = box11136_2_gram2_run0 := by decide +kernel

private theorem box11136_2_gram2_run : box11136_2_gram1_left.bind (run row11136Orientation.signs 20 0x321021b66194b2543254b1839143534293b8b39853b7b9a754a743a78194b3749374917484a34371) = box11136_2_gram2_run0 :=
  box11136_2_gram2_run0_eq

def box11136_2_gram2 : Tree 12 := .close 20 0x321021b66194b2543254b1839143534293b8b39853b7b9a754a743a78194b3749374917484a34371
private theorem box11136_2_gram2_checked : box11136_2_gram2.checkToFrom row11136Orientation.signs (fun _ => false) box11136_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box11136_2_gram2_run (by decide +kernel)

private def box11136_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_2_gram1_right.bind (run row11136Orientation.signs 32 0x321032a882b621b6b186869484b282612130321032a8b69882b681b6b96482a3b183b342b1422130b69882b68496a2b5b174b964b2543254819386a9b698b9a7b4a754a753a7a39753974397a67491749764))).map Grid.toRows)
private def box11136_2_gram3_run0 : Option (Grid 12) := box11136_2_gram3_run0Rows.map Grid.ofRows
private theorem box11136_2_gram3_run0_eq : (box11136_2_gram1_right.bind (run row11136Orientation.signs 32 0x321032a882b621b6b186869484b282612130321032a8b69882b681b6b96482a3b183b342b1422130b69882b68496a2b5b174b964b2543254819386a9b698b9a7b4a754a753a7a39753974397a67491749764)) = box11136_2_gram3_run0 := by decide +kernel

private def box11136_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_2_gram3_run0.bind (run row11136Orientation.signs 9 0x321032a882b621b6b186869484b282612130))).map Grid.toRows)
private def box11136_2_gram3_run32 : Option (Grid 12) := box11136_2_gram3_run32Rows.map Grid.ofRows
private theorem box11136_2_gram3_run32_eq : (box11136_2_gram3_run0.bind (run row11136Orientation.signs 9 0x321032a882b621b6b186869484b282612130)) = box11136_2_gram3_run32 := by decide +kernel

private theorem box11136_2_gram3_run : box11136_2_gram1_right.bind (run row11136Orientation.signs 41 0x321032a882b621b6b186869484b282612130321032a8b69882b681b6b96482a3b183b342b1422130b69882b68496a2b5b174b964b2543254819386a9b698b9a7b4a754a753a7a39753974397a67491749764) = box11136_2_gram3_run32 :=
  run_from_eq row11136Orientation.signs 32 9 0x321032a882b621b6b186869484b282612130321032a8b69882b681b6b96482a3b183b342b1422130b69882b68496a2b5b174b964b2543254819386a9b698b9a7b4a754a753a7a39753974397a67491749764 box11136_2_gram3_run0_eq (box11136_2_gram3_run32_eq)

def box11136_2_gram3 : Tree 12 := .close 41 0x321032a882b621b6b186869484b282612130321032a8b69882b681b6b96482a3b183b342b1422130b69882b68496a2b5b174b964b2543254819386a9b698b9a7b4a754a753a7a39753974397a67491749764
private theorem box11136_2_gram3_checked : box11136_2_gram3.checkToFrom row11136Orientation.signs (fun _ => false) box11136_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box11136_2_gram3_run (by decide +kernel)

def box11136_2_gram1 : Tree 12 := .split 0 0x0 4 7 (-166100149573730) box11136_2_gram2 box11136_2_gram3
private theorem box11136_2_gram1_checked : box11136_2_gram1.checkToFrom row11136Orientation.signs (fun _ => false) box11136_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box11136_2_gram1_run box11136_2_gram1_left_eq box11136_2_gram1_right_eq box11136_2_gram2_checked box11136_2_gram3_checked

private def box11136_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_2_gram0_right.bind (run row11136Orientation.signs 18 0xa675a67465a774b6a674b6a774b6a675a674b6a765a774b6a674b6a774b6a67565a7a674))).map Grid.toRows)
private def box11136_2_gram4_run0 : Option (Grid 12) := box11136_2_gram4_run0Rows.map Grid.ofRows
private theorem box11136_2_gram4_run0_eq : (box11136_2_gram0_right.bind (run row11136Orientation.signs 18 0xa675a67465a774b6a674b6a774b6a675a674b6a765a774b6a674b6a774b6a67565a7a674)) = box11136_2_gram4_run0 := by decide +kernel

private theorem box11136_2_gram4_run : box11136_2_gram0_right.bind (run row11136Orientation.signs 18 0xa675a67465a774b6a674b6a774b6a675a674b6a765a774b6a674b6a774b6a67565a7a674) = box11136_2_gram4_run0 :=
  box11136_2_gram4_run0_eq

private def box11136_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_2_gram4_run0 0 0 4 7 (-90962919557715) false).map Grid.toRows)
private def box11136_2_gram4_left : Option (Grid 12) := box11136_2_gram4_leftRows.map Grid.ofRows
private theorem box11136_2_gram4_left_eq : splitChild? row11136Orientation.signs box11136_2_gram4_run0 0 0 4 7 (-90962919557715) false = box11136_2_gram4_left := by decide +kernel

private def box11136_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_2_gram4_run0 0 0 4 7 (-90962919557715) true).map Grid.toRows)
private def box11136_2_gram4_right : Option (Grid 12) := box11136_2_gram4_rightRows.map Grid.ofRows
private theorem box11136_2_gram4_right_eq : splitChild? row11136Orientation.signs box11136_2_gram4_run0 0 0 4 7 (-90962919557715) true = box11136_2_gram4_right := by decide +kernel

private def box11136_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_2_gram4_left.bind (run row11136Orientation.signs 32 0x216561b4b1745174b18371838753815365825362814251428241213086b984b987a963a993a832a8b698a6b765b7b4a754a7a397539795b685b674b682b681b68496b9865186b176a28563b451a48694b964a9649764b25482a3b18393a8b698b398a6b785b754a7b397a397439787b685b684b674b682b68496b964a964819387a986a993a8b698a6b7b964a964b254a25486b9b698b9a765a7b4a754a7a397b265a674a9649764))).map Grid.toRows)
private def box11136_2_gram5_run0 : Option (Grid 12) := box11136_2_gram5_run0Rows.map Grid.ofRows
private theorem box11136_2_gram5_run0_eq : (box11136_2_gram4_left.bind (run row11136Orientation.signs 32 0x216561b4b1745174b18371838753815365825362814251428241213086b984b987a963a993a832a8b698a6b765b7b4a754a7a397539795b685b674b682b681b68496b9865186b176a28563b451a48694b964a9649764b25482a3b18393a8b698b398a6b785b754a7b397a397439787b685b684b674b682b68496b964a964819387a986a993a8b698a6b7b964a964b254a25486b9b698b9a765a7b4a754a7a397b265a674a9649764)) = box11136_2_gram5_run0 := by decide +kernel

private def box11136_2_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_2_gram5_run0.bind (run row11136Orientation.signs 32 0x216561b4b1745174b18371838753815365825362814251428241213086b984b987a963a993a832a8b698a6b765b7b4a754a7a397539795b685b674b682b681b68496b9865186b176a28563b451a48694b964a9649764b25482a3b18393a8b698b398a6b785b754a7))).map Grid.toRows)
private def box11136_2_gram5_run32 : Option (Grid 12) := box11136_2_gram5_run32Rows.map Grid.ofRows
private theorem box11136_2_gram5_run32_eq : (box11136_2_gram5_run0.bind (run row11136Orientation.signs 32 0x216561b4b1745174b18371838753815365825362814251428241213086b984b987a963a993a832a8b698a6b765b7b4a754a7a397539795b685b674b682b681b68496b9865186b176a28563b451a48694b964a9649764b25482a3b18393a8b698b398a6b785b754a7)) = box11136_2_gram5_run32 := by decide +kernel

private def box11136_2_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_2_gram5_run32.bind (run row11136Orientation.signs 20 0x216561b4b1745174b18371838753815365825362814251428241213086b984b987a963a993a832a8))).map Grid.toRows)
private def box11136_2_gram5_run64 : Option (Grid 12) := box11136_2_gram5_run64Rows.map Grid.ofRows
private theorem box11136_2_gram5_run64_eq : (box11136_2_gram5_run32.bind (run row11136Orientation.signs 20 0x216561b4b1745174b18371838753815365825362814251428241213086b984b987a963a993a832a8)) = box11136_2_gram5_run64 := by decide +kernel

private theorem box11136_2_gram5_run : box11136_2_gram4_left.bind (run row11136Orientation.signs 84 0x216561b4b1745174b18371838753815365825362814251428241213086b984b987a963a993a832a8b698a6b765b7b4a754a7a397539795b685b674b682b681b68496b9865186b176a28563b451a48694b964a9649764b25482a3b18393a8b698b398a6b785b754a7b397a397439787b685b684b674b682b68496b964a964819387a986a993a8b698a6b7b964a964b254a25486b9b698b9a765a7b4a754a7a397b265a674a9649764) = box11136_2_gram5_run64 :=
  run_from_eq row11136Orientation.signs 32 52 0x216561b4b1745174b18371838753815365825362814251428241213086b984b987a963a993a832a8b698a6b765b7b4a754a7a397539795b685b674b682b681b68496b9865186b176a28563b451a48694b964a9649764b25482a3b18393a8b698b398a6b785b754a7b397a397439787b685b684b674b682b68496b964a964819387a986a993a8b698a6b7b964a964b254a25486b9b698b9a765a7b4a754a7a397b265a674a9649764 box11136_2_gram5_run0_eq (run_from_eq row11136Orientation.signs 32 20 0x216561b4b1745174b18371838753815365825362814251428241213086b984b987a963a993a832a8b698a6b765b7b4a754a7a397539795b685b674b682b681b68496b9865186b176a28563b451a48694b964a9649764b25482a3b18393a8b698b398a6b785b754a7 box11136_2_gram5_run32_eq (box11136_2_gram5_run64_eq))

def box11136_2_gram5 : Tree 12 := .close 84 0x216561b4b1745174b18371838753815365825362814251428241213086b984b987a963a993a832a8b698a6b765b7b4a754a7a397539795b685b674b682b681b68496b9865186b176a28563b451a48694b964a9649764b25482a3b18393a8b698b398a6b785b754a7b397a397439787b685b684b674b682b68496b964a964819387a986a993a8b698a6b7b964a964b254a25486b9b698b9a765a7b4a754a7a397b265a674a9649764
private theorem box11136_2_gram5_checked : box11136_2_gram5.checkToFrom row11136Orientation.signs (fun _ => false) box11136_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box11136_2_gram5_run (by decide +kernel)

private def box11136_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_2_gram4_right.bind (run row11136Orientation.signs 13 0x321032a993a8a3972196a276a974a67492749174a96497647264))).map Grid.toRows)
private def box11136_2_gram6_run0 : Option (Grid 12) := box11136_2_gram6_run0Rows.map Grid.ofRows
private theorem box11136_2_gram6_run0_eq : (box11136_2_gram4_right.bind (run row11136Orientation.signs 13 0x321032a993a8a3972196a276a974a67492749174a96497647264)) = box11136_2_gram6_run0 := by decide +kernel

private theorem box11136_2_gram6_run : box11136_2_gram4_right.bind (run row11136Orientation.signs 13 0x321032a993a8a3972196a276a974a67492749174a96497647264) = box11136_2_gram6_run0 :=
  box11136_2_gram6_run0_eq

def box11136_2_gram6 : Tree 12 := .close 13 0x321032a993a8a3972196a276a974a67492749174a96497647264
private theorem box11136_2_gram6_checked : box11136_2_gram6.checkToFrom row11136Orientation.signs (fun _ => false) box11136_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box11136_2_gram6_run (by decide +kernel)

def box11136_2_gram4 : Tree 12 := .split 18 0xa675a67465a774b6a674b6a774b6a675a674b6a765a774b6a674b6a774b6a67565a7a674 4 7 (-90962919557715) box11136_2_gram5 box11136_2_gram6
private theorem box11136_2_gram4_checked : box11136_2_gram4.checkToFrom row11136Orientation.signs (fun _ => false) box11136_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box11136_2_gram4_run box11136_2_gram4_left_eq box11136_2_gram4_right_eq box11136_2_gram5_checked box11136_2_gram6_checked

def box11136_2_gram0 : Tree 12 := .split 8 0x3210214086b993a895a753a795b654b6 4 7 (-126195800567349) box11136_2_gram1 box11136_2_gram4
private theorem box11136_2_gram0_checked : box11136_2_gram0.checkToFrom row11136Orientation.signs (fun _ => false) box11136_2_start = true :=
  Tree.checkToFrom_split_eq box11136_2_gram0_run box11136_2_gram0_left_eq box11136_2_gram0_right_eq box11136_2_gram1_checked box11136_2_gram4_checked

def box11136_2 : CoherenceTree 12 := .box box11136_2_gram0

theorem box11136_2_checked : box11136_2.withAngles row11136Pattern row11136Orientation.signs row11136Cuts
    (fun _ _ => false) (205265626766245, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11136Pattern) (s := row11136Orientation.signs) (cuts := row11136Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206004498580110)) (t := box11136_2_gram0)
    box11136_2_start_eq box11136_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
