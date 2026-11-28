module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box07.Bounds

/-! # Gram checks for row 27970 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram52_left.bind (run row27970Orientation.signs 1 0xb781))).map Grid.toRows)
private def box27970_7_gram53_run0 : Option (Grid 12) := box27970_7_gram53_run0Rows.map Grid.ofRows
private theorem box27970_7_gram53_run0_eq : (box27970_7_gram52_left.bind (run row27970Orientation.signs 1 0xb781)) = box27970_7_gram53_run0 := by decide +kernel

private theorem box27970_7_gram53_run : box27970_7_gram52_left.bind (run row27970Orientation.signs 1 0xb781) = box27970_7_gram53_run0 :=
  box27970_7_gram53_run0_eq

private def box27970_7_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram53_run0 0 0 3 11 (-90745389818229) false).map Grid.toRows)
private def box27970_7_gram53_left : Option (Grid 12) := box27970_7_gram53_leftRows.map Grid.ofRows
private theorem box27970_7_gram53_left_eq : splitChild? row27970Orientation.signs box27970_7_gram53_run0 0 0 3 11 (-90745389818229) false = box27970_7_gram53_left := by decide +kernel

private def box27970_7_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram53_run0 0 0 3 11 (-90745389818229) true).map Grid.toRows)
private def box27970_7_gram53_right : Option (Grid 12) := box27970_7_gram53_rightRows.map Grid.ofRows
private theorem box27970_7_gram53_right_eq : splitChild? row27970Orientation.signs box27970_7_gram53_run0 0 0 3 11 (-90745389818229) true = box27970_7_gram53_right := by decide +kernel

private def box27970_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram53_left.bind (run row27970Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27970_7_gram54_run0 : Option (Grid 12) := box27970_7_gram54_run0Rows.map Grid.ofRows
private theorem box27970_7_gram54_run0_eq : (box27970_7_gram53_left.bind (run row27970Orientation.signs 1 0x98b3)) = box27970_7_gram54_run0 := by decide +kernel

private theorem box27970_7_gram54_run : box27970_7_gram53_left.bind (run row27970Orientation.signs 1 0x98b3) = box27970_7_gram54_run0 :=
  box27970_7_gram54_run0_eq

private def box27970_7_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram54_run0 0 0 1 11 (44157022250192) false).map Grid.toRows)
private def box27970_7_gram54_left : Option (Grid 12) := box27970_7_gram54_leftRows.map Grid.ofRows
private theorem box27970_7_gram54_left_eq : splitChild? row27970Orientation.signs box27970_7_gram54_run0 0 0 1 11 (44157022250192) false = box27970_7_gram54_left := by decide +kernel

private def box27970_7_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram54_run0 0 0 1 11 (44157022250192) true).map Grid.toRows)
private def box27970_7_gram54_right : Option (Grid 12) := box27970_7_gram54_rightRows.map Grid.ofRows
private theorem box27970_7_gram54_right_eq : splitChild? row27970Orientation.signs box27970_7_gram54_run0 0 0 1 11 (44157022250192) true = box27970_7_gram54_right := by decide +kernel

private def box27970_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram54_left.bind (run row27970Orientation.signs 7 0x43b773b1b781819391b391b8b451))).map Grid.toRows)
private def box27970_7_gram55_run0 : Option (Grid 12) := box27970_7_gram55_run0Rows.map Grid.ofRows
private theorem box27970_7_gram55_run0_eq : (box27970_7_gram54_left.bind (run row27970Orientation.signs 7 0x43b773b1b781819391b391b8b451)) = box27970_7_gram55_run0 := by decide +kernel

private theorem box27970_7_gram55_run : box27970_7_gram54_left.bind (run row27970Orientation.signs 7 0x43b773b1b781819391b391b8b451) = box27970_7_gram55_run0 :=
  box27970_7_gram55_run0_eq

private def box27970_7_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram55_run0 0 0 3 11 (-102345187875804) false).map Grid.toRows)
private def box27970_7_gram55_left : Option (Grid 12) := box27970_7_gram55_leftRows.map Grid.ofRows
private theorem box27970_7_gram55_left_eq : splitChild? row27970Orientation.signs box27970_7_gram55_run0 0 0 3 11 (-102345187875804) false = box27970_7_gram55_left := by decide +kernel

private def box27970_7_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram55_run0 0 0 3 11 (-102345187875804) true).map Grid.toRows)
private def box27970_7_gram55_right : Option (Grid 12) := box27970_7_gram55_rightRows.map Grid.ofRows
private theorem box27970_7_gram55_right_eq : splitChild? row27970Orientation.signs box27970_7_gram55_run0 0 0 3 11 (-102345187875804) true = box27970_7_gram55_right := by decide +kernel

private def box27970_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram55_left.bind (run row27970Orientation.signs 32 0x108661b38063607263b170b1b781768161b063b971b496836372607270b1b7817681803161b0321063b981936072768161b021b073b861b896b498b391b381b370b1b031))).map Grid.toRows)
private def box27970_7_gram56_run0 : Option (Grid 12) := box27970_7_gram56_run0Rows.map Grid.ofRows
private theorem box27970_7_gram56_run0_eq : (box27970_7_gram55_left.bind (run row27970Orientation.signs 32 0x108661b38063607263b170b1b781768161b063b971b496836372607270b1b7817681803161b0321063b981936072768161b021b073b861b896b498b391b381b370b1b031)) = box27970_7_gram56_run0 := by decide +kernel

private def box27970_7_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram56_run0.bind (run row27970Orientation.signs 2 0x108661b3))).map Grid.toRows)
private def box27970_7_gram56_run32 : Option (Grid 12) := box27970_7_gram56_run32Rows.map Grid.ofRows
private theorem box27970_7_gram56_run32_eq : (box27970_7_gram56_run0.bind (run row27970Orientation.signs 2 0x108661b3)) = box27970_7_gram56_run32 := by decide +kernel

private theorem box27970_7_gram56_run : box27970_7_gram55_left.bind (run row27970Orientation.signs 34 0x108661b38063607263b170b1b781768161b063b971b496836372607270b1b7817681803161b0321063b981936072768161b021b073b861b896b498b391b381b370b1b031) = box27970_7_gram56_run32 :=
  run_from_eq row27970Orientation.signs 32 2 0x108661b38063607263b170b1b781768161b063b971b496836372607270b1b7817681803161b0321063b981936072768161b021b073b861b896b498b391b381b370b1b031 box27970_7_gram56_run0_eq (box27970_7_gram56_run32_eq)

def box27970_7_gram56 : Tree 12 := .close 34 0x108661b38063607263b170b1b781768161b063b971b496836372607270b1b7817681803161b0321063b981936072768161b021b073b861b896b498b391b381b370b1b031
private theorem box27970_7_gram56_checked : box27970_7_gram56.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram55_left = true :=
  Tree.checkToFrom_close_eq box27970_7_gram56_run (by decide +kernel)

private def box27970_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram55_right.bind (run row27970Orientation.signs 32 0x908696a494b364b3b46380636043607286b176b163b170b1b781768161b094a0643063b9a0b671b464b39683b4539453607263b143b170b1b78176816081803161b061b871b48193b453607243b180b170b1b7817681ba4161b063b861b8a19571b498b391b381b3ba53b45343b1b031))).map Grid.toRows)
private def box27970_7_gram57_run0 : Option (Grid 12) := box27970_7_gram57_run0Rows.map Grid.ofRows
private theorem box27970_7_gram57_run0_eq : (box27970_7_gram55_right.bind (run row27970Orientation.signs 32 0x908696a494b364b3b46380636043607286b176b163b170b1b781768161b094a0643063b9a0b671b464b39683b4539453607263b143b170b1b78176816081803161b061b871b48193b453607243b180b170b1b7817681ba4161b063b861b8a19571b498b391b381b3ba53b45343b1b031)) = box27970_7_gram57_run0 := by decide +kernel

private def box27970_7_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram57_run0.bind (run row27970Orientation.signs 24 0x908696a494b364b3b46380636043607286b176b163b170b1b781768161b094a0643063b9a0b671b464b39683b4539453))).map Grid.toRows)
private def box27970_7_gram57_run32 : Option (Grid 12) := box27970_7_gram57_run32Rows.map Grid.ofRows
private theorem box27970_7_gram57_run32_eq : (box27970_7_gram57_run0.bind (run row27970Orientation.signs 24 0x908696a494b364b3b46380636043607286b176b163b170b1b781768161b094a0643063b9a0b671b464b39683b4539453)) = box27970_7_gram57_run32 := by decide +kernel

private theorem box27970_7_gram57_run : box27970_7_gram55_right.bind (run row27970Orientation.signs 56 0x908696a494b364b3b46380636043607286b176b163b170b1b781768161b094a0643063b9a0b671b464b39683b4539453607263b143b170b1b78176816081803161b061b871b48193b453607243b180b170b1b7817681ba4161b063b861b8a19571b498b391b381b3ba53b45343b1b031) = box27970_7_gram57_run32 :=
  run_from_eq row27970Orientation.signs 32 24 0x908696a494b364b3b46380636043607286b176b163b170b1b781768161b094a0643063b9a0b671b464b39683b4539453607263b143b170b1b78176816081803161b061b871b48193b453607243b180b170b1b7817681ba4161b063b861b8a19571b498b391b381b3ba53b45343b1b031 box27970_7_gram57_run0_eq (box27970_7_gram57_run32_eq)

def box27970_7_gram57 : Tree 12 := .close 56 0x908696a494b364b3b46380636043607286b176b163b170b1b781768161b094a0643063b9a0b671b464b39683b4539453607263b143b170b1b78176816081803161b061b871b48193b453607243b180b170b1b7817681ba4161b063b861b8a19571b498b391b381b3ba53b45343b1b031
private theorem box27970_7_gram57_checked : box27970_7_gram57.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram55_right = true :=
  Tree.checkToFrom_close_eq box27970_7_gram57_run (by decide +kernel)

def box27970_7_gram55 : Tree 12 := .split 7 0x43b773b1b781819391b391b8b451 3 11 (-102345187875804) box27970_7_gram56 box27970_7_gram57
private theorem box27970_7_gram55_checked : box27970_7_gram55.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram54_left = true :=
  Tree.checkToFrom_split_eq box27970_7_gram55_run box27970_7_gram55_left_eq box27970_7_gram55_right_eq box27970_7_gram56_checked box27970_7_gram57_checked

private def box27970_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram54_right.bind (run row27970Orientation.signs 15 0x71b4b78161b8819340b191b3b04343b173b843b891b881b3b781b451b031))).map Grid.toRows)
private def box27970_7_gram58_run0 : Option (Grid 12) := box27970_7_gram58_run0Rows.map Grid.ofRows
private theorem box27970_7_gram58_run0_eq : (box27970_7_gram54_right.bind (run row27970Orientation.signs 15 0x71b4b78161b8819340b191b3b04343b173b843b891b881b3b781b451b031)) = box27970_7_gram58_run0 := by decide +kernel

private theorem box27970_7_gram58_run : box27970_7_gram54_right.bind (run row27970Orientation.signs 15 0x71b4b78161b8819340b191b3b04343b173b843b891b881b3b781b451b031) = box27970_7_gram58_run0 :=
  box27970_7_gram58_run0_eq

private def box27970_7_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram58_run0 0 0 3 11 (-102345187875804) false).map Grid.toRows)
private def box27970_7_gram58_left : Option (Grid 12) := box27970_7_gram58_leftRows.map Grid.ofRows
private theorem box27970_7_gram58_left_eq : splitChild? row27970Orientation.signs box27970_7_gram58_run0 0 0 3 11 (-102345187875804) false = box27970_7_gram58_left := by decide +kernel

private def box27970_7_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram58_run0 0 0 3 11 (-102345187875804) true).map Grid.toRows)
private def box27970_7_gram58_right : Option (Grid 12) := box27970_7_gram58_rightRows.map Grid.ofRows
private theorem box27970_7_gram58_right_eq : splitChild? row27970Orientation.signs box27970_7_gram58_run0 0 0 3 11 (-102345187875804) true = box27970_7_gram58_right := by decide +kernel

private def box27970_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram58_left.bind (run row27970Orientation.signs 25 0x108680636372607270b1768161b071b4607276b180b170b1b78161b3819363b973b896b471b461b498b394b391b3b781b031))).map Grid.toRows)
private def box27970_7_gram59_run0 : Option (Grid 12) := box27970_7_gram59_run0Rows.map Grid.ofRows
private theorem box27970_7_gram59_run0_eq : (box27970_7_gram58_left.bind (run row27970Orientation.signs 25 0x108680636372607270b1768161b071b4607276b180b170b1b78161b3819363b973b896b471b461b498b394b391b3b781b031)) = box27970_7_gram59_run0 := by decide +kernel

private theorem box27970_7_gram59_run : box27970_7_gram58_left.bind (run row27970Orientation.signs 25 0x108680636372607270b1768161b071b4607276b180b170b1b78161b3819363b973b896b471b461b498b394b391b3b781b031) = box27970_7_gram59_run0 :=
  box27970_7_gram59_run0_eq

def box27970_7_gram59 : Tree 12 := .close 25 0x108680636372607270b1768161b071b4607276b180b170b1b78161b3819363b973b896b471b461b498b394b391b3b781b031
private theorem box27970_7_gram59_checked : box27970_7_gram59.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram58_left = true :=
  Tree.checkToFrom_close_eq box27970_7_gram59_run (by decide +kernel)

private def box27970_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram58_right.bind (run row27970Orientation.signs 32 0x806464b364a380636372607276b184b173b17681803161b043a0a3403210a3b9a0b671b464b361b3ba938193ba43a043607270b160b1b781768161b021b063b9a395a09596b471b498b395b394b391b353b143b150b1b781b031))).map Grid.toRows)
private def box27970_7_gram60_run0 : Option (Grid 12) := box27970_7_gram60_run0Rows.map Grid.ofRows
private theorem box27970_7_gram60_run0_eq : (box27970_7_gram58_right.bind (run row27970Orientation.signs 32 0x806464b364a380636372607276b184b173b17681803161b043a0a3403210a3b9a0b671b464b361b3ba938193ba43a043607270b160b1b781768161b021b063b9a395a09596b471b498b395b394b391b353b143b150b1b781b031)) = box27970_7_gram60_run0 := by decide +kernel

private def box27970_7_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram60_run0.bind (run row27970Orientation.signs 13 0x806464b364a380636372607276b184b173b17681803161b043a0))).map Grid.toRows)
private def box27970_7_gram60_run32 : Option (Grid 12) := box27970_7_gram60_run32Rows.map Grid.ofRows
private theorem box27970_7_gram60_run32_eq : (box27970_7_gram60_run0.bind (run row27970Orientation.signs 13 0x806464b364a380636372607276b184b173b17681803161b043a0)) = box27970_7_gram60_run32 := by decide +kernel

private theorem box27970_7_gram60_run : box27970_7_gram58_right.bind (run row27970Orientation.signs 45 0x806464b364a380636372607276b184b173b17681803161b043a0a3403210a3b9a0b671b464b361b3ba938193ba43a043607270b160b1b781768161b021b063b9a395a09596b471b498b395b394b391b353b143b150b1b781b031) = box27970_7_gram60_run32 :=
  run_from_eq row27970Orientation.signs 32 13 0x806464b364a380636372607276b184b173b17681803161b043a0a3403210a3b9a0b671b464b361b3ba938193ba43a043607270b160b1b781768161b021b063b9a395a09596b471b498b395b394b391b353b143b150b1b781b031 box27970_7_gram60_run0_eq (box27970_7_gram60_run32_eq)

def box27970_7_gram60 : Tree 12 := .close 45 0x806464b364a380636372607276b184b173b17681803161b043a0a3403210a3b9a0b671b464b361b3ba938193ba43a043607270b160b1b781768161b021b063b9a395a09596b471b498b395b394b391b353b143b150b1b781b031
private theorem box27970_7_gram60_checked : box27970_7_gram60.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram58_right = true :=
  Tree.checkToFrom_close_eq box27970_7_gram60_run (by decide +kernel)

def box27970_7_gram58 : Tree 12 := .split 15 0x71b4b78161b8819340b191b3b04343b173b843b891b881b3b781b451b031 3 11 (-102345187875804) box27970_7_gram59 box27970_7_gram60
private theorem box27970_7_gram58_checked : box27970_7_gram58.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram54_right = true :=
  Tree.checkToFrom_split_eq box27970_7_gram58_run box27970_7_gram58_left_eq box27970_7_gram58_right_eq box27970_7_gram59_checked box27970_7_gram60_checked

def box27970_7_gram54 : Tree 12 := .split 1 0x98b3 1 11 (44157022250192) box27970_7_gram55 box27970_7_gram58
private theorem box27970_7_gram54_checked : box27970_7_gram54.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram53_left = true :=
  Tree.checkToFrom_split_eq box27970_7_gram54_run box27970_7_gram54_left_eq box27970_7_gram54_right_eq box27970_7_gram55_checked box27970_7_gram58_checked

private def box27970_7_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram53_right.bind (run row27970Orientation.signs 7 0x437163b891b898b391b3b09373b1))).map Grid.toRows)
private def box27970_7_gram61_run0 : Option (Grid 12) := box27970_7_gram61_run0Rows.map Grid.ofRows
private theorem box27970_7_gram61_run0_eq : (box27970_7_gram53_right.bind (run row27970Orientation.signs 7 0x437163b891b898b391b3b09373b1)) = box27970_7_gram61_run0 := by decide +kernel

private theorem box27970_7_gram61_run : box27970_7_gram53_right.bind (run row27970Orientation.signs 7 0x437163b891b898b391b3b09373b1) = box27970_7_gram61_run0 :=
  box27970_7_gram61_run0_eq

private def box27970_7_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram61_run0 0 0 1 11 (44157022250192) false).map Grid.toRows)
private def box27970_7_gram61_left : Option (Grid 12) := box27970_7_gram61_leftRows.map Grid.ofRows
private theorem box27970_7_gram61_left_eq : splitChild? row27970Orientation.signs box27970_7_gram61_run0 0 0 1 11 (44157022250192) false = box27970_7_gram61_left := by decide +kernel

private def box27970_7_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram61_run0 0 0 1 11 (44157022250192) true).map Grid.toRows)
private def box27970_7_gram61_right : Option (Grid 12) := box27970_7_gram61_rightRows.map Grid.ofRows
private theorem box27970_7_gram61_right_eq : splitChild? row27970Orientation.signs box27970_7_gram61_run0 0 0 1 11 (44157022250192) true = box27970_7_gram61_right := by decide +kernel

private def box27970_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram61_left.bind (run row27970Orientation.signs 32 0x8271218071b482712180b7818271218071b4b7818271218071b4b781827121808271218071b4b7818271ba41218071b4b781827121b0b21071b480b1b781b27121b071b48193b453a14343b1b781b27121b0b21061b871b491b38193b45343b1b781b271405161b021b0b21091b871b481b3b45343b150b1b781b451b031))).map Grid.toRows)
private def box27970_7_gram62_run0 : Option (Grid 12) := box27970_7_gram62_run0Rows.map Grid.ofRows
private theorem box27970_7_gram62_run0_eq : (box27970_7_gram61_left.bind (run row27970Orientation.signs 32 0x8271218071b482712180b7818271218071b4b7818271218071b4b781827121808271218071b4b7818271ba41218071b4b781827121b0b21071b480b1b781b27121b071b48193b453a14343b1b781b27121b0b21061b871b491b38193b45343b1b781b271405161b021b0b21091b871b481b3b45343b150b1b781b451b031)) = box27970_7_gram62_run0 := by decide +kernel

private def box27970_7_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram62_run0.bind (run row27970Orientation.signs 31 0x8271218071b482712180b7818271218071b4b7818271218071b4b781827121808271218071b4b7818271ba41218071b4b781827121b0b21071b480b1b781))).map Grid.toRows)
private def box27970_7_gram62_run32 : Option (Grid 12) := box27970_7_gram62_run32Rows.map Grid.ofRows
private theorem box27970_7_gram62_run32_eq : (box27970_7_gram62_run0.bind (run row27970Orientation.signs 31 0x8271218071b482712180b7818271218071b4b7818271218071b4b781827121808271218071b4b7818271ba41218071b4b781827121b0b21071b480b1b781)) = box27970_7_gram62_run32 := by decide +kernel

private theorem box27970_7_gram62_run : box27970_7_gram61_left.bind (run row27970Orientation.signs 63 0x8271218071b482712180b7818271218071b4b7818271218071b4b781827121808271218071b4b7818271ba41218071b4b781827121b0b21071b480b1b781b27121b071b48193b453a14343b1b781b27121b0b21061b871b491b38193b45343b1b781b271405161b021b0b21091b871b481b3b45343b150b1b781b451b031) = box27970_7_gram62_run32 :=
  run_from_eq row27970Orientation.signs 32 31 0x8271218071b482712180b7818271218071b4b7818271218071b4b781827121808271218071b4b7818271ba41218071b4b781827121b0b21071b480b1b781b27121b071b48193b453a14343b1b781b27121b0b21061b871b491b38193b45343b1b781b271405161b021b0b21091b871b481b3b45343b150b1b781b451b031 box27970_7_gram62_run0_eq (box27970_7_gram62_run32_eq)

private def box27970_7_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram62_run32 0 0 3 11 (-79145591760654) false).map Grid.toRows)
private def box27970_7_gram62_left : Option (Grid 12) := box27970_7_gram62_leftRows.map Grid.ofRows
private theorem box27970_7_gram62_left_eq : splitChild? row27970Orientation.signs box27970_7_gram62_run32 0 0 3 11 (-79145591760654) false = box27970_7_gram62_left := by decide +kernel

private def box27970_7_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram62_run32 0 0 3 11 (-79145591760654) true).map Grid.toRows)
private def box27970_7_gram62_right : Option (Grid 12) := box27970_7_gram62_rightRows.map Grid.ofRows
private theorem box27970_7_gram62_right_eq : splitChild? row27970Orientation.signs box27970_7_gram62_run32 0 0 3 11 (-79145591760654) true = box27970_7_gram62_right := by decide +kernel

private def box27970_7_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram62_left.bind (run row27970Orientation.signs 32 0x20a6a296a096908696a460a496b394b364b3928380639653b4536543a0436043a0826372607286b143b132b170b1b7817681a281a081b2718271762194a02180a34064303210a8b963b9a2b6a0b6b2a692a6a18671b464b39683618260826372607276b132b180b1b7817681a2816081b2718271ba4161b02180b2103210a8b9a2b671b48193a093b453a182607243b180b170b1b7817681a2818271ba41903161b02180b210a8b973b8a2b6a19571b498b394b391b381b361b380b3ba53b453607270b1b78176818271b0312180b210))).map Grid.toRows)
private def box27970_7_gram63_run0 : Option (Grid 12) := box27970_7_gram63_run0Rows.map Grid.ofRows
private theorem box27970_7_gram63_run0_eq : (box27970_7_gram62_left.bind (run row27970Orientation.signs 32 0x20a6a296a096908696a460a496b394b364b3928380639653b4536543a0436043a0826372607286b143b132b170b1b7817681a281a081b2718271762194a02180a34064303210a8b963b9a2b6a0b6b2a692a6a18671b464b39683618260826372607276b132b180b1b7817681a2816081b2718271ba4161b02180b2103210a8b9a2b671b48193a093b453a182607243b180b170b1b7817681a2818271ba41903161b02180b210a8b973b8a2b6a19571b498b394b391b381b361b380b3ba53b453607270b1b78176818271b0312180b210)) = box27970_7_gram63_run0 := by decide +kernel

private def box27970_7_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram63_run0.bind (run row27970Orientation.signs 32 0x20a6a296a096908696a460a496b394b364b3928380639653b4536543a0436043a0826372607286b143b132b170b1b7817681a281a081b2718271762194a02180a34064303210a8b963b9a2b6a0b6b2a692a6a18671b464b39683618260826372607276b132b180b1b7817681a2816081b2718271ba4161b02180b2103210a8b9a2b671b48193a093b453a182607243b1))).map Grid.toRows)
private def box27970_7_gram63_run32 : Option (Grid 12) := box27970_7_gram63_run32Rows.map Grid.ofRows
private theorem box27970_7_gram63_run32_eq : (box27970_7_gram63_run0.bind (run row27970Orientation.signs 32 0x20a6a296a096908696a460a496b394b364b3928380639653b4536543a0436043a0826372607286b143b132b170b1b7817681a281a081b2718271762194a02180a34064303210a8b963b9a2b6a0b6b2a692a6a18671b464b39683618260826372607276b132b180b1b7817681a2816081b2718271ba4161b02180b2103210a8b9a2b671b48193a093b453a182607243b1)) = box27970_7_gram63_run32 := by decide +kernel

private def box27970_7_gram63_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram63_run32.bind (run row27970Orientation.signs 32 0x20a6a296a096908696a460a496b394b364b3928380639653b4536543a0436043a0826372607286b143b132b170b1b7817681a281a081b2718271762194a02180a34064303210a8b963b9a2b6a0b6b2a6))).map Grid.toRows)
private def box27970_7_gram63_run64 : Option (Grid 12) := box27970_7_gram63_run64Rows.map Grid.ofRows
private theorem box27970_7_gram63_run64_eq : (box27970_7_gram63_run32.bind (run row27970Orientation.signs 32 0x20a6a296a096908696a460a496b394b364b3928380639653b4536543a0436043a0826372607286b143b132b170b1b7817681a281a081b2718271762194a02180a34064303210a8b963b9a2b6a0b6b2a6)) = box27970_7_gram63_run64 := by decide +kernel

private def box27970_7_gram63_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram63_run64.bind (run row27970Orientation.signs 8 0x20a6a296a096908696a460a496b394b3))).map Grid.toRows)
private def box27970_7_gram63_run96 : Option (Grid 12) := box27970_7_gram63_run96Rows.map Grid.ofRows
private theorem box27970_7_gram63_run96_eq : (box27970_7_gram63_run64.bind (run row27970Orientation.signs 8 0x20a6a296a096908696a460a496b394b3)) = box27970_7_gram63_run96 := by decide +kernel

private theorem box27970_7_gram63_run : box27970_7_gram62_left.bind (run row27970Orientation.signs 104 0x20a6a296a096908696a460a496b394b364b3928380639653b4536543a0436043a0826372607286b143b132b170b1b7817681a281a081b2718271762194a02180a34064303210a8b963b9a2b6a0b6b2a692a6a18671b464b39683618260826372607276b132b180b1b7817681a2816081b2718271ba4161b02180b2103210a8b9a2b671b48193a093b453a182607243b180b170b1b7817681a2818271ba41903161b02180b210a8b973b8a2b6a19571b498b394b391b381b361b380b3ba53b453607270b1b78176818271b0312180b210) = box27970_7_gram63_run96 :=
  run_from_eq row27970Orientation.signs 32 72 0x20a6a296a096908696a460a496b394b364b3928380639653b4536543a0436043a0826372607286b143b132b170b1b7817681a281a081b2718271762194a02180a34064303210a8b963b9a2b6a0b6b2a692a6a18671b464b39683618260826372607276b132b180b1b7817681a2816081b2718271ba4161b02180b2103210a8b9a2b671b48193a093b453a182607243b180b170b1b7817681a2818271ba41903161b02180b210a8b973b8a2b6a19571b498b394b391b381b361b380b3ba53b453607270b1b78176818271b0312180b210 box27970_7_gram63_run0_eq (run_from_eq row27970Orientation.signs 32 40 0x20a6a296a096908696a460a496b394b364b3928380639653b4536543a0436043a0826372607286b143b132b170b1b7817681a281a081b2718271762194a02180a34064303210a8b963b9a2b6a0b6b2a692a6a18671b464b39683618260826372607276b132b180b1b7817681a2816081b2718271ba4161b02180b2103210a8b9a2b671b48193a093b453a182607243b1 box27970_7_gram63_run32_eq (run_from_eq row27970Orientation.signs 32 8 0x20a6a296a096908696a460a496b394b364b3928380639653b4536543a0436043a0826372607286b143b132b170b1b7817681a281a081b2718271762194a02180a34064303210a8b963b9a2b6a0b6b2a6 box27970_7_gram63_run64_eq (box27970_7_gram63_run96_eq)))

def box27970_7_gram63 : Tree 12 := .close 104 0x20a6a296a096908696a460a496b394b364b3928380639653b4536543a0436043a0826372607286b143b132b170b1b7817681a281a081b2718271762194a02180a34064303210a8b963b9a2b6a0b6b2a692a6a18671b464b39683618260826372607276b132b180b1b7817681a2816081b2718271ba4161b02180b2103210a8b9a2b671b48193a093b453a182607243b180b170b1b7817681a2818271ba41903161b02180b210a8b973b8a2b6a19571b498b394b391b381b361b380b3ba53b453607270b1b78176818271b0312180b210
private theorem box27970_7_gram63_checked : box27970_7_gram63.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram62_left = true :=
  Tree.checkToFrom_close_eq box27970_7_gram63_run (by decide +kernel)

private def box27970_7_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram62_right.bind (run row27970Orientation.signs 32 0xa83232b1a2818271b26182a02180a8203210a8b9a3b961a8a2b6a0b671b48193ba43a043607243b180b1b7817681a08170818271ba4161b02130b2103210a8b9a395a19571b4a05498b391b381b3ba53b45353b143b132b180b150b1b271b0312180))).map Grid.toRows)
private def box27970_7_gram64_run0 : Option (Grid 12) := box27970_7_gram64_run0Rows.map Grid.ofRows
private theorem box27970_7_gram64_run0_eq : (box27970_7_gram62_right.bind (run row27970Orientation.signs 32 0xa83232b1a2818271b26182a02180a8203210a8b9a3b961a8a2b6a0b671b48193ba43a043607243b180b1b7817681a08170818271ba4161b02130b2103210a8b9a395a19571b4a05498b391b381b3ba53b45353b143b132b180b150b1b271b0312180)) = box27970_7_gram64_run0 := by decide +kernel

private def box27970_7_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram64_run0.bind (run row27970Orientation.signs 17 0xa83232b1a2818271b26182a02180a8203210a8b9a3b961a8a2b6a0b671b48193ba43))).map Grid.toRows)
private def box27970_7_gram64_run32 : Option (Grid 12) := box27970_7_gram64_run32Rows.map Grid.ofRows
private theorem box27970_7_gram64_run32_eq : (box27970_7_gram64_run0.bind (run row27970Orientation.signs 17 0xa83232b1a2818271b26182a02180a8203210a8b9a3b961a8a2b6a0b671b48193ba43)) = box27970_7_gram64_run32 := by decide +kernel

private theorem box27970_7_gram64_run : box27970_7_gram62_right.bind (run row27970Orientation.signs 49 0xa83232b1a2818271b26182a02180a8203210a8b9a3b961a8a2b6a0b671b48193ba43a043607243b180b1b7817681a08170818271ba4161b02130b2103210a8b9a395a19571b4a05498b391b381b3ba53b45353b143b132b180b150b1b271b0312180) = box27970_7_gram64_run32 :=
  run_from_eq row27970Orientation.signs 32 17 0xa83232b1a2818271b26182a02180a8203210a8b9a3b961a8a2b6a0b671b48193ba43a043607243b180b1b7817681a08170818271ba4161b02130b2103210a8b9a395a19571b4a05498b391b381b3ba53b45353b143b132b180b150b1b271b0312180 box27970_7_gram64_run0_eq (box27970_7_gram64_run32_eq)

def box27970_7_gram64 : Tree 12 := .close 49 0xa83232b1a2818271b26182a02180a8203210a8b9a3b961a8a2b6a0b671b48193ba43a043607243b180b1b7817681a08170818271ba4161b02130b2103210a8b9a395a19571b4a05498b391b381b3ba53b45353b143b132b180b150b1b271b0312180
private theorem box27970_7_gram64_checked : box27970_7_gram64.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram62_right = true :=
  Tree.checkToFrom_close_eq box27970_7_gram64_run (by decide +kernel)

def box27970_7_gram62 : Tree 12 := .split 63 0x8271218071b482712180b7818271218071b4b7818271218071b4b781827121808271218071b4b7818271ba41218071b4b781827121b0b21071b480b1b781b27121b071b48193b453a14343b1b781b27121b0b21061b871b491b38193b45343b1b781b271405161b021b0b21091b871b481b3b45343b150b1b781b451b031 3 11 (-79145591760654) box27970_7_gram63 box27970_7_gram64
private theorem box27970_7_gram62_checked : box27970_7_gram62.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram61_left = true :=
  Tree.checkToFrom_split_eq box27970_7_gram62_run box27970_7_gram62_left_eq box27970_7_gram62_right_eq box27970_7_gram63_checked box27970_7_gram64_checked

private def box27970_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram61_right.bind (run row27970Orientation.signs 22 0x71b4b78171b4b78171b4b78171b4b7813210819361b021b0b210a39575b4b27491b361b353b1b781b451b031))).map Grid.toRows)
private def box27970_7_gram65_run0 : Option (Grid 12) := box27970_7_gram65_run0Rows.map Grid.ofRows
private theorem box27970_7_gram65_run0_eq : (box27970_7_gram61_right.bind (run row27970Orientation.signs 22 0x71b4b78171b4b78171b4b78171b4b7813210819361b021b0b210a39575b4b27491b361b353b1b781b451b031)) = box27970_7_gram65_run0 := by decide +kernel

private theorem box27970_7_gram65_run : box27970_7_gram61_right.bind (run row27970Orientation.signs 22 0x71b4b78171b4b78171b4b78171b4b7813210819361b021b0b210a39575b4b27491b361b353b1b781b451b031) = box27970_7_gram65_run0 :=
  box27970_7_gram65_run0_eq

private def box27970_7_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram65_run0 0 0 3 11 (-79145591760654) false).map Grid.toRows)
private def box27970_7_gram65_left : Option (Grid 12) := box27970_7_gram65_leftRows.map Grid.ofRows
private theorem box27970_7_gram65_left_eq : splitChild? row27970Orientation.signs box27970_7_gram65_run0 0 0 3 11 (-79145591760654) false = box27970_7_gram65_left := by decide +kernel

private def box27970_7_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram65_run0 0 0 3 11 (-79145591760654) true).map Grid.toRows)
private def box27970_7_gram65_right : Option (Grid 12) := box27970_7_gram65_rightRows.map Grid.ofRows
private theorem box27970_7_gram65_right_eq : splitChild? row27970Orientation.signs box27970_7_gram65_run0 0 0 3 11 (-79145591760654) true = box27970_7_gram65_right := by decide +kernel

private def box27970_7_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram65_left.bind (run row27970Orientation.signs 32 0xa06464a340a3a043a08264726372607276b173b142b132b180b170b1b7817681b281827161b021b03210a8b9a3b963b961b8a2b6a0b6b2a6a09571b464b38193a0939683a253ba436372607276b170b1b7817681527161b021b05210a3b963b973b861b896b471b498b394b391b381b3ba435043607275b153b143b170b140b1b7817681b031))).map Grid.toRows)
private def box27970_7_gram66_run0 : Option (Grid 12) := box27970_7_gram66_run0Rows.map Grid.ofRows
private theorem box27970_7_gram66_run0_eq : (box27970_7_gram65_left.bind (run row27970Orientation.signs 32 0xa06464a340a3a043a08264726372607276b173b142b132b180b170b1b7817681b281827161b021b03210a8b9a3b963b961b8a2b6a0b6b2a6a09571b464b38193a0939683a253ba436372607276b170b1b7817681527161b021b05210a3b963b973b861b896b471b498b394b391b381b3ba435043607275b153b143b170b140b1b7817681b031)) = box27970_7_gram66_run0 := by decide +kernel

private def box27970_7_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram66_run0.bind (run row27970Orientation.signs 32 0xa06464a340a3a043a08264726372607276b173b142b132b180b170b1b7817681b281827161b021b03210a8b9a3b963b961b8a2b6a0b6b2a6a09571b464b38193a0939683a253))).map Grid.toRows)
private def box27970_7_gram66_run32 : Option (Grid 12) := box27970_7_gram66_run32Rows.map Grid.ofRows
private theorem box27970_7_gram66_run32_eq : (box27970_7_gram66_run0.bind (run row27970Orientation.signs 32 0xa06464a340a3a043a08264726372607276b173b142b132b180b170b1b7817681b281827161b021b03210a8b9a3b963b961b8a2b6a0b6b2a6a09571b464b38193a0939683a253)) = box27970_7_gram66_run32 := by decide +kernel

private def box27970_7_gram66_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram66_run32.bind (run row27970Orientation.signs 3 0xa06464a340a3))).map Grid.toRows)
private def box27970_7_gram66_run64 : Option (Grid 12) := box27970_7_gram66_run64Rows.map Grid.ofRows
private theorem box27970_7_gram66_run64_eq : (box27970_7_gram66_run32.bind (run row27970Orientation.signs 3 0xa06464a340a3)) = box27970_7_gram66_run64 := by decide +kernel

private theorem box27970_7_gram66_run : box27970_7_gram65_left.bind (run row27970Orientation.signs 67 0xa06464a340a3a043a08264726372607276b173b142b132b180b170b1b7817681b281827161b021b03210a8b9a3b963b961b8a2b6a0b6b2a6a09571b464b38193a0939683a253ba436372607276b170b1b7817681527161b021b05210a3b963b973b861b896b471b498b394b391b381b3ba435043607275b153b143b170b140b1b7817681b031) = box27970_7_gram66_run64 :=
  run_from_eq row27970Orientation.signs 32 35 0xa06464a340a3a043a08264726372607276b173b142b132b180b170b1b7817681b281827161b021b03210a8b9a3b963b961b8a2b6a0b6b2a6a09571b464b38193a0939683a253ba436372607276b170b1b7817681527161b021b05210a3b963b973b861b896b471b498b394b391b381b3ba435043607275b153b143b170b140b1b7817681b031 box27970_7_gram66_run0_eq (run_from_eq row27970Orientation.signs 32 3 0xa06464a340a3a043a08264726372607276b173b142b132b180b170b1b7817681b281827161b021b03210a8b9a3b963b961b8a2b6a0b6b2a6a09571b464b38193a0939683a253 box27970_7_gram66_run32_eq (box27970_7_gram66_run64_eq))

def box27970_7_gram66 : Tree 12 := .close 67 0xa06464a340a3a043a08264726372607276b173b142b132b180b170b1b7817681b281827161b021b03210a8b9a3b963b961b8a2b6a0b6b2a6a09571b464b38193a0939683a253ba436372607276b170b1b7817681527161b021b05210a3b963b973b861b896b471b498b394b391b381b3ba435043607275b153b143b170b140b1b7817681b031
private theorem box27970_7_gram66_checked : box27970_7_gram66.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram65_left = true :=
  Tree.checkToFrom_close_eq box27970_7_gram66_run (by decide +kernel)

private def box27970_7_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram65_right.bind (run row27970Orientation.signs 32 0x80a2a082a072a83232b1a28182718261a82161b021b0b2103210a8b9a3b9a2b6b2a6a09561b3a093a253ba43a182607276818271527161b021b0b2105210a8b9a3b963b8a2b671b498b3ba4375b153b143b180b170b150b1b781b031))).map Grid.toRows)
private def box27970_7_gram67_run0 : Option (Grid 12) := box27970_7_gram67_run0Rows.map Grid.ofRows
private theorem box27970_7_gram67_run0_eq : (box27970_7_gram65_right.bind (run row27970Orientation.signs 32 0x80a2a082a072a83232b1a28182718261a82161b021b0b2103210a8b9a3b9a2b6b2a6a09561b3a093a253ba43a182607276818271527161b021b0b2105210a8b9a3b963b8a2b671b498b3ba4375b153b143b180b170b150b1b781b031)) = box27970_7_gram67_run0 := by decide +kernel

private def box27970_7_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram67_run0.bind (run row27970Orientation.signs 14 0x80a2a082a072a83232b1a28182718261a82161b021b0b2103210a8b9))).map Grid.toRows)
private def box27970_7_gram67_run32 : Option (Grid 12) := box27970_7_gram67_run32Rows.map Grid.ofRows
private theorem box27970_7_gram67_run32_eq : (box27970_7_gram67_run0.bind (run row27970Orientation.signs 14 0x80a2a082a072a83232b1a28182718261a82161b021b0b2103210a8b9)) = box27970_7_gram67_run32 := by decide +kernel

private theorem box27970_7_gram67_run : box27970_7_gram65_right.bind (run row27970Orientation.signs 46 0x80a2a082a072a83232b1a28182718261a82161b021b0b2103210a8b9a3b9a2b6b2a6a09561b3a093a253ba43a182607276818271527161b021b0b2105210a8b9a3b963b8a2b671b498b3ba4375b153b143b180b170b150b1b781b031) = box27970_7_gram67_run32 :=
  run_from_eq row27970Orientation.signs 32 14 0x80a2a082a072a83232b1a28182718261a82161b021b0b2103210a8b9a3b9a2b6b2a6a09561b3a093a253ba43a182607276818271527161b021b0b2105210a8b9a3b963b8a2b671b498b3ba4375b153b143b180b170b150b1b781b031 box27970_7_gram67_run0_eq (box27970_7_gram67_run32_eq)

def box27970_7_gram67 : Tree 12 := .close 46 0x80a2a082a072a83232b1a28182718261a82161b021b0b2103210a8b9a3b9a2b6b2a6a09561b3a093a253ba43a182607276818271527161b021b0b2105210a8b9a3b963b8a2b671b498b3ba4375b153b143b180b170b150b1b781b031
private theorem box27970_7_gram67_checked : box27970_7_gram67.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram65_right = true :=
  Tree.checkToFrom_close_eq box27970_7_gram67_run (by decide +kernel)

def box27970_7_gram65 : Tree 12 := .split 22 0x71b4b78171b4b78171b4b78171b4b7813210819361b021b0b210a39575b4b27491b361b353b1b781b451b031 3 11 (-79145591760654) box27970_7_gram66 box27970_7_gram67
private theorem box27970_7_gram65_checked : box27970_7_gram65.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram61_right = true :=
  Tree.checkToFrom_split_eq box27970_7_gram65_run box27970_7_gram65_left_eq box27970_7_gram65_right_eq box27970_7_gram66_checked box27970_7_gram67_checked

def box27970_7_gram61 : Tree 12 := .split 7 0x437163b891b898b391b3b09373b1 1 11 (44157022250192) box27970_7_gram62 box27970_7_gram65
private theorem box27970_7_gram61_checked : box27970_7_gram61.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram53_right = true :=
  Tree.checkToFrom_split_eq box27970_7_gram61_run box27970_7_gram61_left_eq box27970_7_gram61_right_eq box27970_7_gram62_checked box27970_7_gram65_checked

def box27970_7_gram53 : Tree 12 := .split 1 0xb781 3 11 (-90745389818229) box27970_7_gram54 box27970_7_gram61
theorem box27970_7_gram53_checked : box27970_7_gram53.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram52_left = true :=
  Tree.checkToFrom_split_eq box27970_7_gram53_run box27970_7_gram53_left_eq box27970_7_gram53_right_eq box27970_7_gram54_checked box27970_7_gram61_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
