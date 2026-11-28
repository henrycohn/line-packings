module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box00.Bounds

/-! # Gram checks for row 12112 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_0_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram99_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_0_gram100_run0 : Option (Grid 12) := box12112_0_gram100_run0Rows.map Grid.ofRows
private theorem box12112_0_gram100_run0_eq : (box12112_0_gram99_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_0_gram100_run0 := by decide +kernel

private theorem box12112_0_gram100_run : box12112_0_gram99_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_0_gram100_run0 :=
  box12112_0_gram100_run0_eq

private def box12112_0_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram100_run0 0 0 2 3 (45428816781313) false).map Grid.toRows)
private def box12112_0_gram100_left : Option (Grid 12) := box12112_0_gram100_leftRows.map Grid.ofRows
private theorem box12112_0_gram100_left_eq : splitChild? row12112Orientation.signs box12112_0_gram100_run0 0 0 2 3 (45428816781313) false = box12112_0_gram100_left := by decide +kernel

private def box12112_0_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram100_run0 0 0 2 3 (45428816781313) true).map Grid.toRows)
private def box12112_0_gram100_right : Option (Grid 12) := box12112_0_gram100_rightRows.map Grid.ofRows
private theorem box12112_0_gram100_right_eq : splitChild? row12112Orientation.signs box12112_0_gram100_run0 0 0 2 3 (45428816781313) true = box12112_0_gram100_right := by decide +kernel

private def box12112_0_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram100_left.bind (run row12112Orientation.signs 2 0x86322130))).map Grid.toRows)
private def box12112_0_gram101_run0 : Option (Grid 12) := box12112_0_gram101_run0Rows.map Grid.ofRows
private theorem box12112_0_gram101_run0_eq : (box12112_0_gram100_left.bind (run row12112Orientation.signs 2 0x86322130)) = box12112_0_gram101_run0 := by decide +kernel

private theorem box12112_0_gram101_run : box12112_0_gram100_left.bind (run row12112Orientation.signs 2 0x86322130) = box12112_0_gram101_run0 :=
  box12112_0_gram101_run0_eq

private def box12112_0_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram101_run0 0 0 3 6 (-14848526844376) false).map Grid.toRows)
private def box12112_0_gram101_left : Option (Grid 12) := box12112_0_gram101_leftRows.map Grid.ofRows
private theorem box12112_0_gram101_left_eq : splitChild? row12112Orientation.signs box12112_0_gram101_run0 0 0 3 6 (-14848526844376) false = box12112_0_gram101_left := by decide +kernel

private def box12112_0_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram101_run0 0 0 3 6 (-14848526844376) true).map Grid.toRows)
private def box12112_0_gram101_right : Option (Grid 12) := box12112_0_gram101_rightRows.map Grid.ofRows
private theorem box12112_0_gram101_right_eq : splitChild? row12112Orientation.signs box12112_0_gram101_run0 0 0 3 6 (-14848526844376) true = box12112_0_gram101_right := by decide +kernel

private def box12112_0_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram101_left.bind (run row12112Orientation.signs 4 0x7683726386326532))).map Grid.toRows)
private def box12112_0_gram102_run0 : Option (Grid 12) := box12112_0_gram102_run0Rows.map Grid.ofRows
private theorem box12112_0_gram102_run0_eq : (box12112_0_gram101_left.bind (run row12112Orientation.signs 4 0x7683726386326532)) = box12112_0_gram102_run0 := by decide +kernel

private theorem box12112_0_gram102_run : box12112_0_gram101_left.bind (run row12112Orientation.signs 4 0x7683726386326532) = box12112_0_gram102_run0 :=
  box12112_0_gram102_run0_eq

private def box12112_0_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram102_run0 0 0 2 8 (-180177260714722) false).map Grid.toRows)
private def box12112_0_gram102_left : Option (Grid 12) := box12112_0_gram102_leftRows.map Grid.ofRows
private theorem box12112_0_gram102_left_eq : splitChild? row12112Orientation.signs box12112_0_gram102_run0 0 0 2 8 (-180177260714722) false = box12112_0_gram102_left := by decide +kernel

private def box12112_0_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram102_run0 0 0 2 8 (-180177260714722) true).map Grid.toRows)
private def box12112_0_gram102_right : Option (Grid 12) := box12112_0_gram102_rightRows.map Grid.ofRows
private theorem box12112_0_gram102_right_eq : splitChild? row12112Orientation.signs box12112_0_gram102_run0 0 0 2 8 (-180177260714722) true = box12112_0_gram102_right := by decide +kernel

private def box12112_0_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram102_left.bind (run row12112Orientation.signs 8 0x92859582756392857683728350828632))).map Grid.toRows)
private def box12112_0_gram103_run0 : Option (Grid 12) := box12112_0_gram103_run0Rows.map Grid.ofRows
private theorem box12112_0_gram103_run0_eq : (box12112_0_gram102_left.bind (run row12112Orientation.signs 8 0x92859582756392857683728350828632)) = box12112_0_gram103_run0 := by decide +kernel

private theorem box12112_0_gram103_run : box12112_0_gram102_left.bind (run row12112Orientation.signs 8 0x92859582756392857683728350828632) = box12112_0_gram103_run0 :=
  box12112_0_gram103_run0_eq

private def box12112_0_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram103_run0 0 0 2 3 (29519347427611) false).map Grid.toRows)
private def box12112_0_gram103_left : Option (Grid 12) := box12112_0_gram103_leftRows.map Grid.ofRows
private theorem box12112_0_gram103_left_eq : splitChild? row12112Orientation.signs box12112_0_gram103_run0 0 0 2 3 (29519347427611) false = box12112_0_gram103_left := by decide +kernel

private def box12112_0_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram103_run0 0 0 2 3 (29519347427611) true).map Grid.toRows)
private def box12112_0_gram103_right : Option (Grid 12) := box12112_0_gram103_rightRows.map Grid.ofRows
private theorem box12112_0_gram103_right_eq : splitChild? row12112Orientation.signs box12112_0_gram103_run0 0 0 2 3 (29519347427611) true = box12112_0_gram103_right := by decide +kernel

private def box12112_0_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram103_left.bind (run row12112Orientation.signs 32 0x72a442a37483728342636453a2534361a34164314231a7214321849021304210321074ba54ba4398a3b76197b376769593659065a19497837183b56321636532b4326432813261328491439140814251a9414031a7212130421032104398619781969576b376b27691767695a2857285a8759365978351632163b372a1727532a72195806197917690767695a2857285a8759365a194b26370637532713270329071a72195806130609891769076a2857285a1947632753265327132513270329071903191767285708572839183865353829362906250626532813261328032703260322130))).map Grid.toRows)
private def box12112_0_gram104_run0 : Option (Grid 12) := box12112_0_gram104_run0Rows.map Grid.ofRows
private theorem box12112_0_gram104_run0_eq : (box12112_0_gram103_left.bind (run row12112Orientation.signs 32 0x72a442a37483728342636453a2534361a34164314231a7214321849021304210321074ba54ba4398a3b76197b376769593659065a19497837183b56321636532b4326432813261328491439140814251a9414031a7212130421032104398619781969576b376b27691767695a2857285a8759365978351632163b372a1727532a72195806197917690767695a2857285a8759365a194b26370637532713270329071a72195806130609891769076a2857285a1947632753265327132513270329071903191767285708572839183865353829362906250626532813261328032703260322130)) = box12112_0_gram104_run0 := by decide +kernel

private def box12112_0_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram104_run0.bind (run row12112Orientation.signs 32 0x72a442a37483728342636453a2534361a34164314231a7214321849021304210321074ba54ba4398a3b76197b376769593659065a19497837183b56321636532b4326432813261328491439140814251a9414031a7212130421032104398619781969576b376b27691767695a2857285a8759365978351632163b372a1727532a72195806197917690767695a2857285a8759365a194b26370637532713270329071a7219580))).map Grid.toRows)
private def box12112_0_gram104_run32 : Option (Grid 12) := box12112_0_gram104_run32Rows.map Grid.ofRows
private theorem box12112_0_gram104_run32_eq : (box12112_0_gram104_run0.bind (run row12112Orientation.signs 32 0x72a442a37483728342636453a2534361a34164314231a7214321849021304210321074ba54ba4398a3b76197b376769593659065a19497837183b56321636532b4326432813261328491439140814251a9414031a7212130421032104398619781969576b376b27691767695a2857285a8759365978351632163b372a1727532a72195806197917690767695a2857285a8759365a194b26370637532713270329071a7219580)) = box12112_0_gram104_run32 := by decide +kernel

private def box12112_0_gram104_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram104_run32.bind (run row12112Orientation.signs 32 0x72a442a37483728342636453a2534361a34164314231a7214321849021304210321074ba54ba4398a3b76197b376769593659065a19497837183b56321636532b4326432813261328491439140814251a9414031a7212130421032104398619781969576b376))).map Grid.toRows)
private def box12112_0_gram104_run64 : Option (Grid 12) := box12112_0_gram104_run64Rows.map Grid.ofRows
private theorem box12112_0_gram104_run64_eq : (box12112_0_gram104_run32.bind (run row12112Orientation.signs 32 0x72a442a37483728342636453a2534361a34164314231a7214321849021304210321074ba54ba4398a3b76197b376769593659065a19497837183b56321636532b4326432813261328491439140814251a9414031a7212130421032104398619781969576b376)) = box12112_0_gram104_run64 := by decide +kernel

private def box12112_0_gram104_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram104_run64.bind (run row12112Orientation.signs 19 0x72a442a37483728342636453a2534361a34164314231a7214321849021304210321074ba54ba))).map Grid.toRows)
private def box12112_0_gram104_run96 : Option (Grid 12) := box12112_0_gram104_run96Rows.map Grid.ofRows
private theorem box12112_0_gram104_run96_eq : (box12112_0_gram104_run64.bind (run row12112Orientation.signs 19 0x72a442a37483728342636453a2534361a34164314231a7214321849021304210321074ba54ba)) = box12112_0_gram104_run96 := by decide +kernel

private theorem box12112_0_gram104_run : box12112_0_gram103_left.bind (run row12112Orientation.signs 115 0x72a442a37483728342636453a2534361a34164314231a7214321849021304210321074ba54ba4398a3b76197b376769593659065a19497837183b56321636532b4326432813261328491439140814251a9414031a7212130421032104398619781969576b376b27691767695a2857285a8759365978351632163b372a1727532a72195806197917690767695a2857285a8759365a194b26370637532713270329071a72195806130609891769076a2857285a1947632753265327132513270329071903191767285708572839183865353829362906250626532813261328032703260322130) = box12112_0_gram104_run96 :=
  run_from_eq row12112Orientation.signs 32 83 0x72a442a37483728342636453a2534361a34164314231a7214321849021304210321074ba54ba4398a3b76197b376769593659065a19497837183b56321636532b4326432813261328491439140814251a9414031a7212130421032104398619781969576b376b27691767695a2857285a8759365978351632163b372a1727532a72195806197917690767695a2857285a8759365a194b26370637532713270329071a72195806130609891769076a2857285a1947632753265327132513270329071903191767285708572839183865353829362906250626532813261328032703260322130 box12112_0_gram104_run0_eq (run_from_eq row12112Orientation.signs 32 51 0x72a442a37483728342636453a2534361a34164314231a7214321849021304210321074ba54ba4398a3b76197b376769593659065a19497837183b56321636532b4326432813261328491439140814251a9414031a7212130421032104398619781969576b376b27691767695a2857285a8759365978351632163b372a1727532a72195806197917690767695a2857285a8759365a194b26370637532713270329071a7219580 box12112_0_gram104_run32_eq (run_from_eq row12112Orientation.signs 32 19 0x72a442a37483728342636453a2534361a34164314231a7214321849021304210321074ba54ba4398a3b76197b376769593659065a19497837183b56321636532b4326432813261328491439140814251a9414031a7212130421032104398619781969576b376 box12112_0_gram104_run64_eq (box12112_0_gram104_run96_eq)))

def box12112_0_gram104 : Tree 12 := .close 115 0x72a442a37483728342636453a2534361a34164314231a7214321849021304210321074ba54ba4398a3b76197b376769593659065a19497837183b56321636532b4326432813261328491439140814251a9414031a7212130421032104398619781969576b376b27691767695a2857285a8759365978351632163b372a1727532a72195806197917690767695a2857285a8759365a194b26370637532713270329071a72195806130609891769076a2857285a1947632753265327132513270329071903191767285708572839183865353829362906250626532813261328032703260322130
private theorem box12112_0_gram104_checked : box12112_0_gram104.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram103_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram104_run (by decide +kernel)

private def box12112_0_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram103_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_0_gram105_run0 : Option (Grid 12) := box12112_0_gram105_run0Rows.map Grid.ofRows
private theorem box12112_0_gram105_run0_eq : (box12112_0_gram103_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_0_gram105_run0 := by decide +kernel

private theorem box12112_0_gram105_run : box12112_0_gram103_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_0_gram105_run0 :=
  box12112_0_gram105_run0_eq

def box12112_0_gram105 : Tree 12 := .close 1 0x8032
private theorem box12112_0_gram105_checked : box12112_0_gram105.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram103_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram105_run (by decide +kernel)

def box12112_0_gram103 : Tree 12 := .split 8 0x92859582756392857683728350828632 2 3 (29519347427611) box12112_0_gram104 box12112_0_gram105
private theorem box12112_0_gram103_checked : box12112_0_gram103.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram102_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram103_run box12112_0_gram103_left_eq box12112_0_gram103_right_eq box12112_0_gram104_checked box12112_0_gram105_checked

private theorem box12112_0_gram106_run : box12112_0_gram102_right.bind (run row12112Orientation.signs 0 0x0) = box12112_0_gram102_right :=
  run_from_zero row12112Orientation.signs 0 box12112_0_gram102_right

private def box12112_0_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram102_right 0 0 2 3 (29519347427611) false).map Grid.toRows)
private def box12112_0_gram106_left : Option (Grid 12) := box12112_0_gram106_leftRows.map Grid.ofRows
private theorem box12112_0_gram106_left_eq : splitChild? row12112Orientation.signs box12112_0_gram102_right 0 0 2 3 (29519347427611) false = box12112_0_gram106_left := by decide +kernel

private def box12112_0_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram102_right 0 0 2 3 (29519347427611) true).map Grid.toRows)
private def box12112_0_gram106_right : Option (Grid 12) := box12112_0_gram106_rightRows.map Grid.ofRows
private theorem box12112_0_gram106_right_eq : splitChild? row12112Orientation.signs box12112_0_gram102_right 0 0 2 3 (29519347427611) true = box12112_0_gram106_right := by decide +kernel

private def box12112_0_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram106_left.bind (run row12112Orientation.signs 14 0x72857532728575327285753251324210728375635162653261322130))).map Grid.toRows)
private def box12112_0_gram107_run0 : Option (Grid 12) := box12112_0_gram107_run0Rows.map Grid.ofRows
private theorem box12112_0_gram107_run0_eq : (box12112_0_gram106_left.bind (run row12112Orientation.signs 14 0x72857532728575327285753251324210728375635162653261322130)) = box12112_0_gram107_run0 := by decide +kernel

private theorem box12112_0_gram107_run : box12112_0_gram106_left.bind (run row12112Orientation.signs 14 0x72857532728575327285753251324210728375635162653261322130) = box12112_0_gram107_run0 :=
  box12112_0_gram107_run0_eq

private def box12112_0_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram107_run0 0 0 3 6 (-27005256174174) false).map Grid.toRows)
private def box12112_0_gram107_left : Option (Grid 12) := box12112_0_gram107_leftRows.map Grid.ofRows
private theorem box12112_0_gram107_left_eq : splitChild? row12112Orientation.signs box12112_0_gram107_run0 0 0 3 6 (-27005256174174) false = box12112_0_gram107_left := by decide +kernel

private def box12112_0_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram107_run0 0 0 3 6 (-27005256174174) true).map Grid.toRows)
private def box12112_0_gram107_right : Option (Grid 12) := box12112_0_gram107_rightRows.map Grid.ofRows
private theorem box12112_0_gram107_right_eq : splitChild? row12112Orientation.signs box12112_0_gram107_run0 0 0 3 6 (-27005256174174) true = box12112_0_gram107_right := by decide +kernel

private def box12112_0_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram107_left.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_0_gram108_run0 : Option (Grid 12) := box12112_0_gram108_run0Rows.map Grid.ofRows
private theorem box12112_0_gram108_run0_eq : (box12112_0_gram107_left.bind (run row12112Orientation.signs 1 0x6532)) = box12112_0_gram108_run0 := by decide +kernel

private theorem box12112_0_gram108_run : box12112_0_gram107_left.bind (run row12112Orientation.signs 1 0x6532) = box12112_0_gram108_run0 :=
  box12112_0_gram108_run0_eq

private def box12112_0_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram108_run0 0 0 2 8 (-168279590526093) false).map Grid.toRows)
private def box12112_0_gram108_left : Option (Grid 12) := box12112_0_gram108_leftRows.map Grid.ofRows
private theorem box12112_0_gram108_left_eq : splitChild? row12112Orientation.signs box12112_0_gram108_run0 0 0 2 8 (-168279590526093) false = box12112_0_gram108_left := by decide +kernel

private def box12112_0_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram108_run0 0 0 2 8 (-168279590526093) true).map Grid.toRows)
private def box12112_0_gram108_right : Option (Grid 12) := box12112_0_gram108_rightRows.map Grid.ofRows
private theorem box12112_0_gram108_right_eq : splitChild? row12112Orientation.signs box12112_0_gram108_run0 0 0 2 8 (-168279590526093) true = box12112_0_gram108_right := by decide +kernel

private def box12112_0_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram108_left.bind (run row12112Orientation.signs 22 0x9783713291767695728593659783918395829271936595829172753271329271928676837283865286328132))).map Grid.toRows)
private def box12112_0_gram109_run0 : Option (Grid 12) := box12112_0_gram109_run0Rows.map Grid.ofRows
private theorem box12112_0_gram109_run0_eq : (box12112_0_gram108_left.bind (run row12112Orientation.signs 22 0x9783713291767695728593659783918395829271936595829172753271329271928676837283865286328132)) = box12112_0_gram109_run0 := by decide +kernel

private theorem box12112_0_gram109_run : box12112_0_gram108_left.bind (run row12112Orientation.signs 22 0x9783713291767695728593659783918395829271936595829172753271329271928676837283865286328132) = box12112_0_gram109_run0 :=
  box12112_0_gram109_run0_eq

private def box12112_0_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram109_run0 0 0 2 3 (21564612750760) false).map Grid.toRows)
private def box12112_0_gram109_left : Option (Grid 12) := box12112_0_gram109_leftRows.map Grid.ofRows
private theorem box12112_0_gram109_left_eq : splitChild? row12112Orientation.signs box12112_0_gram109_run0 0 0 2 3 (21564612750760) false = box12112_0_gram109_left := by decide +kernel

private def box12112_0_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram109_run0 0 0 2 3 (21564612750760) true).map Grid.toRows)
private def box12112_0_gram109_right : Option (Grid 12) := box12112_0_gram109_rightRows.map Grid.ofRows
private theorem box12112_0_gram109_right_eq : splitChild? row12112Orientation.signs box12112_0_gram109_run0 0 0 2 3 (21564612750760) true = box12112_0_gram109_right := by decide +kernel

private def box12112_0_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram109_left.bind (run row12112Orientation.signs 14 0x63212130619732969286917686939362865265327132613292712130))).map Grid.toRows)
private def box12112_0_gram110_run0 : Option (Grid 12) := box12112_0_gram110_run0Rows.map Grid.ofRows
private theorem box12112_0_gram110_run0_eq : (box12112_0_gram109_left.bind (run row12112Orientation.signs 14 0x63212130619732969286917686939362865265327132613292712130)) = box12112_0_gram110_run0 := by decide +kernel

private theorem box12112_0_gram110_run : box12112_0_gram109_left.bind (run row12112Orientation.signs 14 0x63212130619732969286917686939362865265327132613292712130) = box12112_0_gram110_run0 :=
  box12112_0_gram110_run0_eq

def box12112_0_gram110 : Tree 12 := .close 14 0x63212130619732969286917686939362865265327132613292712130
private theorem box12112_0_gram110_checked : box12112_0_gram110.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram109_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram110_run (by decide +kernel)

private def box12112_0_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram109_right.bind (run row12112Orientation.signs 9 0x928592839563538295629362653292712130))).map Grid.toRows)
private def box12112_0_gram111_run0 : Option (Grid 12) := box12112_0_gram111_run0Rows.map Grid.ofRows
private theorem box12112_0_gram111_run0_eq : (box12112_0_gram109_right.bind (run row12112Orientation.signs 9 0x928592839563538295629362653292712130)) = box12112_0_gram111_run0 := by decide +kernel

private theorem box12112_0_gram111_run : box12112_0_gram109_right.bind (run row12112Orientation.signs 9 0x928592839563538295629362653292712130) = box12112_0_gram111_run0 :=
  box12112_0_gram111_run0_eq

def box12112_0_gram111 : Tree 12 := .close 9 0x928592839563538295629362653292712130
private theorem box12112_0_gram111_checked : box12112_0_gram111.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram109_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram111_run (by decide +kernel)

def box12112_0_gram109 : Tree 12 := .split 22 0x9783713291767695728593659783918395829271936595829172753271329271928676837283865286328132 2 3 (21564612750760) box12112_0_gram110 box12112_0_gram111
private theorem box12112_0_gram109_checked : box12112_0_gram109.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram108_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram109_run box12112_0_gram109_left_eq box12112_0_gram109_right_eq box12112_0_gram110_checked box12112_0_gram111_checked

private def box12112_0_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram108_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b163b372b263b372b2767683863272838652))).map Grid.toRows)
private def box12112_0_gram112_run0 : Option (Grid 12) := box12112_0_gram112_run0Rows.map Grid.ofRows
private theorem box12112_0_gram112_run0_eq : (box12112_0_gram108_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b163b372b263b372b2767683863272838652)) = box12112_0_gram112_run0 := by decide +kernel

private theorem box12112_0_gram112_run : box12112_0_gram108_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b163b372b263b372b2767683863272838652) = box12112_0_gram112_run0 :=
  box12112_0_gram112_run0_eq

private def box12112_0_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram112_run0 0 0 2 3 (21564612750760) false).map Grid.toRows)
private def box12112_0_gram112_left : Option (Grid 12) := box12112_0_gram112_leftRows.map Grid.ofRows
private theorem box12112_0_gram112_left_eq : splitChild? row12112Orientation.signs box12112_0_gram112_run0 0 0 2 3 (21564612750760) false = box12112_0_gram112_left := by decide +kernel

private def box12112_0_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram112_run0 0 0 2 3 (21564612750760) true).map Grid.toRows)
private def box12112_0_gram112_right : Option (Grid 12) := box12112_0_gram112_rightRows.map Grid.ofRows
private theorem box12112_0_gram112_right_eq : splitChild? row12112Orientation.signs box12112_0_gram112_run0 0 0 2 3 (21564612750760) true = box12112_0_gram112_right := by decide +kernel

private def box12112_0_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram112_left.bind (run row12112Orientation.signs 21 0xb194b983b8739172b962b432b1324251421054ba92869283b2635163b37293628632b532613292712130))).map Grid.toRows)
private def box12112_0_gram113_run0 : Option (Grid 12) := box12112_0_gram113_run0Rows.map Grid.ofRows
private theorem box12112_0_gram113_run0_eq : (box12112_0_gram112_left.bind (run row12112Orientation.signs 21 0xb194b983b8739172b962b432b1324251421054ba92869283b2635163b37293628632b532613292712130)) = box12112_0_gram113_run0 := by decide +kernel

private theorem box12112_0_gram113_run : box12112_0_gram112_left.bind (run row12112Orientation.signs 21 0xb194b983b8739172b962b432b1324251421054ba92869283b2635163b37293628632b532613292712130) = box12112_0_gram113_run0 :=
  box12112_0_gram113_run0_eq

def box12112_0_gram113 : Tree 12 := .close 21 0xb194b983b8739172b962b432b1324251421054ba92869283b2635163b37293628632b532613292712130
private theorem box12112_0_gram113_checked : box12112_0_gram113.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram112_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram113_run (by decide +kernel)

private def box12112_0_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram112_right.bind (run row12112Orientation.signs 7 0xb1a5a1949172b532b13251322130))).map Grid.toRows)
private def box12112_0_gram114_run0 : Option (Grid 12) := box12112_0_gram114_run0Rows.map Grid.ofRows
private theorem box12112_0_gram114_run0_eq : (box12112_0_gram112_right.bind (run row12112Orientation.signs 7 0xb1a5a1949172b532b13251322130)) = box12112_0_gram114_run0 := by decide +kernel

private theorem box12112_0_gram114_run : box12112_0_gram112_right.bind (run row12112Orientation.signs 7 0xb1a5a1949172b532b13251322130) = box12112_0_gram114_run0 :=
  box12112_0_gram114_run0_eq

def box12112_0_gram114 : Tree 12 := .close 7 0xb1a5a1949172b532b13251322130
private theorem box12112_0_gram114_checked : box12112_0_gram114.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram112_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram114_run (by decide +kernel)

def box12112_0_gram112 : Tree 12 := .split 14 0xb263b372b263b372b263b163b372b263b372b2767683863272838652 2 3 (21564612750760) box12112_0_gram113 box12112_0_gram114
private theorem box12112_0_gram112_checked : box12112_0_gram112.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram108_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram112_run box12112_0_gram112_left_eq box12112_0_gram112_right_eq box12112_0_gram113_checked box12112_0_gram114_checked

def box12112_0_gram108 : Tree 12 := .split 1 0x6532 2 8 (-168279590526093) box12112_0_gram109 box12112_0_gram112
private theorem box12112_0_gram108_checked : box12112_0_gram108.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram107_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram108_run box12112_0_gram108_left_eq box12112_0_gram108_right_eq box12112_0_gram109_checked box12112_0_gram112_checked

private def box12112_0_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram107_right.bind (run row12112Orientation.signs 5 0x51635063763265326132))).map Grid.toRows)
private def box12112_0_gram115_run0 : Option (Grid 12) := box12112_0_gram115_run0Rows.map Grid.ofRows
private theorem box12112_0_gram115_run0_eq : (box12112_0_gram107_right.bind (run row12112Orientation.signs 5 0x51635063763265326132)) = box12112_0_gram115_run0 := by decide +kernel

private theorem box12112_0_gram115_run : box12112_0_gram107_right.bind (run row12112Orientation.signs 5 0x51635063763265326132) = box12112_0_gram115_run0 :=
  box12112_0_gram115_run0_eq

private def box12112_0_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram115_run0 0 0 2 8 (-168279590526093) false).map Grid.toRows)
private def box12112_0_gram115_left : Option (Grid 12) := box12112_0_gram115_leftRows.map Grid.ofRows
private theorem box12112_0_gram115_left_eq : splitChild? row12112Orientation.signs box12112_0_gram115_run0 0 0 2 8 (-168279590526093) false = box12112_0_gram115_left := by decide +kernel

private def box12112_0_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram115_run0 0 0 2 8 (-168279590526093) true).map Grid.toRows)
private def box12112_0_gram115_right : Option (Grid 12) := box12112_0_gram115_rightRows.map Grid.ofRows
private theorem box12112_0_gram115_right_eq : splitChild? row12112Orientation.signs box12112_0_gram115_run0 0 0 2 8 (-168279590526093) true = box12112_0_gram115_right := by decide +kernel

private def box12112_0_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram115_left.bind (run row12112Orientation.signs 32 0x429643656194645343b24251431054bab432927142514051431054bab372b43242514051431054bab563b263b372405154bab563b263b372b263b372b263b3727285b263b372b263b37275327132b263b37291727285b26375329286b37676837283508286528632))).map Grid.toRows)
private def box12112_0_gram116_run0 : Option (Grid 12) := box12112_0_gram116_run0Rows.map Grid.ofRows
private theorem box12112_0_gram116_run0_eq : (box12112_0_gram115_left.bind (run row12112Orientation.signs 32 0x429643656194645343b24251431054bab432927142514051431054bab372b43242514051431054bab563b263b372405154bab563b263b372b263b372b263b3727285b263b372b263b37275327132b263b37291727285b26375329286b37676837283508286528632)) = box12112_0_gram116_run0 := by decide +kernel

private def box12112_0_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram116_run0.bind (run row12112Orientation.signs 20 0x429643656194645343b24251431054bab432927142514051431054bab372b43242514051431054ba))).map Grid.toRows)
private def box12112_0_gram116_run32 : Option (Grid 12) := box12112_0_gram116_run32Rows.map Grid.ofRows
private theorem box12112_0_gram116_run32_eq : (box12112_0_gram116_run0.bind (run row12112Orientation.signs 20 0x429643656194645343b24251431054bab432927142514051431054bab372b43242514051431054ba)) = box12112_0_gram116_run32 := by decide +kernel

private theorem box12112_0_gram116_run : box12112_0_gram115_left.bind (run row12112Orientation.signs 52 0x429643656194645343b24251431054bab432927142514051431054bab372b43242514051431054bab563b263b372405154bab563b263b372b263b372b263b3727285b263b372b263b37275327132b263b37291727285b26375329286b37676837283508286528632) = box12112_0_gram116_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0x429643656194645343b24251431054bab432927142514051431054bab372b43242514051431054bab563b263b372405154bab563b263b372b263b372b263b3727285b263b372b263b37275327132b263b37291727285b26375329286b37676837283508286528632 box12112_0_gram116_run0_eq (box12112_0_gram116_run32_eq)

private def box12112_0_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram116_run32 0 0 2 3 (21564612750760) false).map Grid.toRows)
private def box12112_0_gram116_left : Option (Grid 12) := box12112_0_gram116_leftRows.map Grid.ofRows
private theorem box12112_0_gram116_left_eq : splitChild? row12112Orientation.signs box12112_0_gram116_run32 0 0 2 3 (21564612750760) false = box12112_0_gram116_left := by decide +kernel

private def box12112_0_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram116_run32 0 0 2 3 (21564612750760) true).map Grid.toRows)
private def box12112_0_gram116_right : Option (Grid 12) := box12112_0_gram116_rightRows.map Grid.ofRows
private theorem box12112_0_gram116_right_eq : splitChild? row12112Orientation.signs box12112_0_gram116_run32 0 0 2 3 (21564612750760) true = box12112_0_gram116_right := by decide +kernel

private def box12112_0_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram116_left.bind (run row12112Orientation.signs 3 0x634143212130))).map Grid.toRows)
private def box12112_0_gram117_run0 : Option (Grid 12) := box12112_0_gram117_run0Rows.map Grid.ofRows
private theorem box12112_0_gram117_run0_eq : (box12112_0_gram116_left.bind (run row12112Orientation.signs 3 0x634143212130)) = box12112_0_gram117_run0 := by decide +kernel

private theorem box12112_0_gram117_run : box12112_0_gram116_left.bind (run row12112Orientation.signs 3 0x634143212130) = box12112_0_gram117_run0 :=
  box12112_0_gram117_run0_eq

def box12112_0_gram117 : Tree 12 := .close 3 0x634143212130
private theorem box12112_0_gram117_checked : box12112_0_gram117.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram116_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram117_run (by decide +kernel)

private def box12112_0_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram116_right.bind (run row12112Orientation.signs 2 0x43212130))).map Grid.toRows)
private def box12112_0_gram118_run0 : Option (Grid 12) := box12112_0_gram118_run0Rows.map Grid.ofRows
private theorem box12112_0_gram118_run0_eq : (box12112_0_gram116_right.bind (run row12112Orientation.signs 2 0x43212130)) = box12112_0_gram118_run0 := by decide +kernel

private theorem box12112_0_gram118_run : box12112_0_gram116_right.bind (run row12112Orientation.signs 2 0x43212130) = box12112_0_gram118_run0 :=
  box12112_0_gram118_run0_eq

def box12112_0_gram118 : Tree 12 := .close 2 0x43212130
private theorem box12112_0_gram118_checked : box12112_0_gram118.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram116_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram118_run (by decide +kernel)

def box12112_0_gram116 : Tree 12 := .split 52 0x429643656194645343b24251431054bab432927142514051431054bab372b43242514051431054bab563b263b372405154bab563b263b372b263b372b263b3727285b263b372b263b37275327132b263b37291727285b26375329286b37676837283508286528632 2 3 (21564612750760) box12112_0_gram117 box12112_0_gram118
private theorem box12112_0_gram116_checked : box12112_0_gram116.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram115_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram116_run box12112_0_gram116_left_eq box12112_0_gram116_right_eq box12112_0_gram117_checked box12112_0_gram118_checked

private def box12112_0_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram115_right.bind (run row12112Orientation.signs 32 0xb1a4b463645343b2b432b132a1324251a341431054ba43b2b372a172b4324251403154baa2b8a3b7a8b5a7b5a285b873b563b26343b2b372425154baa8b5b863b563b263b372b263b163b372b263b3727532b276768372838652))).map Grid.toRows)
private def box12112_0_gram119_run0 : Option (Grid 12) := box12112_0_gram119_run0Rows.map Grid.ofRows
private theorem box12112_0_gram119_run0_eq : (box12112_0_gram115_right.bind (run row12112Orientation.signs 32 0xb1a4b463645343b2b432b132a1324251a341431054ba43b2b372a172b4324251403154baa2b8a3b7a8b5a7b5a285b873b563b26343b2b372425154baa8b5b863b563b263b372b263b163b372b263b3727532b276768372838652)) = box12112_0_gram119_run0 := by decide +kernel

private def box12112_0_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram119_run0.bind (run row12112Orientation.signs 13 0xb1a4b463645343b2b432b132a1324251a341431054ba43b2b372))).map Grid.toRows)
private def box12112_0_gram119_run32 : Option (Grid 12) := box12112_0_gram119_run32Rows.map Grid.ofRows
private theorem box12112_0_gram119_run32_eq : (box12112_0_gram119_run0.bind (run row12112Orientation.signs 13 0xb1a4b463645343b2b432b132a1324251a341431054ba43b2b372)) = box12112_0_gram119_run32 := by decide +kernel

private theorem box12112_0_gram119_run : box12112_0_gram115_right.bind (run row12112Orientation.signs 45 0xb1a4b463645343b2b432b132a1324251a341431054ba43b2b372a172b4324251403154baa2b8a3b7a8b5a7b5a285b873b563b26343b2b372425154baa8b5b863b563b263b372b263b163b372b263b3727532b276768372838652) = box12112_0_gram119_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xb1a4b463645343b2b432b132a1324251a341431054ba43b2b372a172b4324251403154baa2b8a3b7a8b5a7b5a285b873b563b26343b2b372425154baa8b5b863b563b263b372b263b163b372b263b3727532b276768372838652 box12112_0_gram119_run0_eq (box12112_0_gram119_run32_eq)

def box12112_0_gram119 : Tree 12 := .close 45 0xb1a4b463645343b2b432b132a1324251a341431054ba43b2b372a172b4324251403154baa2b8a3b7a8b5a7b5a285b873b563b26343b2b372425154baa8b5b863b563b263b372b263b163b372b263b3727532b276768372838652
private theorem box12112_0_gram119_checked : box12112_0_gram119.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram115_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram119_run (by decide +kernel)

def box12112_0_gram115 : Tree 12 := .split 5 0x51635063763265326132 2 8 (-168279590526093) box12112_0_gram116 box12112_0_gram119
private theorem box12112_0_gram115_checked : box12112_0_gram115.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram107_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram115_run box12112_0_gram115_left_eq box12112_0_gram115_right_eq box12112_0_gram116_checked box12112_0_gram119_checked

def box12112_0_gram107 : Tree 12 := .split 14 0x72857532728575327285753251324210728375635162653261322130 3 6 (-27005256174174) box12112_0_gram108 box12112_0_gram115
private theorem box12112_0_gram107_checked : box12112_0_gram107.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram106_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram107_run box12112_0_gram107_left_eq box12112_0_gram107_right_eq box12112_0_gram108_checked box12112_0_gram115_checked

private def box12112_0_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram106_right.bind (run row12112Orientation.signs 30 0x809690629071609871327032907172857183867380527532703250327521819372839183726350639362516290628632813261325132603292712130))).map Grid.toRows)
private def box12112_0_gram120_run0 : Option (Grid 12) := box12112_0_gram120_run0Rows.map Grid.ofRows
private theorem box12112_0_gram120_run0_eq : (box12112_0_gram106_right.bind (run row12112Orientation.signs 30 0x809690629071609871327032907172857183867380527532703250327521819372839183726350639362516290628632813261325132603292712130)) = box12112_0_gram120_run0 := by decide +kernel

private theorem box12112_0_gram120_run : box12112_0_gram106_right.bind (run row12112Orientation.signs 30 0x809690629071609871327032907172857183867380527532703250327521819372839183726350639362516290628632813261325132603292712130) = box12112_0_gram120_run0 :=
  box12112_0_gram120_run0_eq

def box12112_0_gram120 : Tree 12 := .close 30 0x809690629071609871327032907172857183867380527532703250327521819372839183726350639362516290628632813261325132603292712130
private theorem box12112_0_gram120_checked : box12112_0_gram120.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram106_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram120_run (by decide +kernel)

def box12112_0_gram106 : Tree 12 := .split 0 0x0 2 3 (29519347427611) box12112_0_gram107 box12112_0_gram120
private theorem box12112_0_gram106_checked : box12112_0_gram106.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram102_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram106_run box12112_0_gram106_left_eq box12112_0_gram106_right_eq box12112_0_gram107_checked box12112_0_gram120_checked

def box12112_0_gram102 : Tree 12 := .split 4 0x7683726386326532 2 8 (-180177260714722) box12112_0_gram103 box12112_0_gram106
private theorem box12112_0_gram102_checked : box12112_0_gram102.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram101_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram102_run box12112_0_gram102_left_eq box12112_0_gram102_right_eq box12112_0_gram103_checked box12112_0_gram106_checked

private def box12112_0_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram101_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132))).map Grid.toRows)
private def box12112_0_gram121_run0 : Option (Grid 12) := box12112_0_gram121_run0Rows.map Grid.ofRows
private theorem box12112_0_gram121_run0_eq : (box12112_0_gram101_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132)) = box12112_0_gram121_run0 := by decide +kernel

private theorem box12112_0_gram121_run : box12112_0_gram101_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132) = box12112_0_gram121_run0 :=
  box12112_0_gram121_run0_eq

private def box12112_0_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram121_run0 0 0 2 8 (-180177260714722) false).map Grid.toRows)
private def box12112_0_gram121_left : Option (Grid 12) := box12112_0_gram121_leftRows.map Grid.ofRows
private theorem box12112_0_gram121_left_eq : splitChild? row12112Orientation.signs box12112_0_gram121_run0 0 0 2 8 (-180177260714722) false = box12112_0_gram121_left := by decide +kernel

private def box12112_0_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram121_run0 0 0 2 8 (-180177260714722) true).map Grid.toRows)
private def box12112_0_gram121_right : Option (Grid 12) := box12112_0_gram121_rightRows.map Grid.ofRows
private theorem box12112_0_gram121_right_eq : splitChild? row12112Orientation.signs box12112_0_gram121_run0 0 0 2 8 (-180177260714722) true = box12112_0_gram121_right := by decide +kernel

private def box12112_0_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram121_left.bind (run row12112Orientation.signs 16 0xb38795868653b83265323280b38780626052b832b387768386535082b8328632))).map Grid.toRows)
private def box12112_0_gram122_run0 : Option (Grid 12) := box12112_0_gram122_run0Rows.map Grid.ofRows
private theorem box12112_0_gram122_run0_eq : (box12112_0_gram121_left.bind (run row12112Orientation.signs 16 0xb38795868653b83265323280b38780626052b832b387768386535082b8328632)) = box12112_0_gram122_run0 := by decide +kernel

private theorem box12112_0_gram122_run : box12112_0_gram121_left.bind (run row12112Orientation.signs 16 0xb38795868653b83265323280b38780626052b832b387768386535082b8328632) = box12112_0_gram122_run0 :=
  box12112_0_gram122_run0_eq

private def box12112_0_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram122_run0 0 0 2 3 (26910423404127) false).map Grid.toRows)
private def box12112_0_gram122_left : Option (Grid 12) := box12112_0_gram122_leftRows.map Grid.ofRows
private theorem box12112_0_gram122_left_eq : splitChild? row12112Orientation.signs box12112_0_gram122_run0 0 0 2 3 (26910423404127) false = box12112_0_gram122_left := by decide +kernel

private def box12112_0_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram122_run0 0 0 2 3 (26910423404127) true).map Grid.toRows)
private def box12112_0_gram122_right : Option (Grid 12) := box12112_0_gram122_rightRows.map Grid.ofRows
private theorem box12112_0_gram122_right_eq : splitChild? row12112Orientation.signs box12112_0_gram122_run0 0 0 2 3 (26910423404127) true = box12112_0_gram122_right := by decide +kernel

private def box12112_0_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram122_left.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a194b563b372b1327132a941a721b32151bab1a5a285a8759183b563b263b16351632163b372a172b1327132a72161977695a2857285a8759365a1949183b263b37275327132a72195865386a28572859365a1949183b2638653b37276327532653271329586538672859365b1657283b5637563b2638653538286326532813261322130))).map Grid.toRows)
private def box12112_0_gram123_run0 : Option (Grid 12) := box12112_0_gram123_run0Rows.map Grid.ofRows
private theorem box12112_0_gram123_run0_eq : (box12112_0_gram122_left.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a194b563b372b1327132a941a721b32151bab1a5a285a8759183b563b263b16351632163b372a172b1327132a72161977695a2857285a8759365a1949183b263b37275327132a72195865386a28572859365a1949183b2638653b37276327532653271329586538672859365b1657283b5637563b2638653538286326532813261322130)) = box12112_0_gram123_run0 := by decide +kernel

private def box12112_0_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram123_run0.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a194b563b372b1327132a941a721b32151bab1a5a285a8759183b563b263b16351632163b372a172b1327132a72161977695a2857285a8759365a1949183b263b3727532))).map Grid.toRows)
private def box12112_0_gram123_run32 : Option (Grid 12) := box12112_0_gram123_run32Rows.map Grid.ofRows
private theorem box12112_0_gram123_run32_eq : (box12112_0_gram123_run0.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a194b563b372b1327132a941a721b32151bab1a5a285a8759183b563b263b16351632163b372a172b1327132a72161977695a2857285a8759365a1949183b263b3727532)) = box12112_0_gram123_run32 := by decide +kernel

private def box12112_0_gram123_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram123_run32.bind (run row12112Orientation.signs 5 0x51baa1b7b1a5a194b563))).map Grid.toRows)
private def box12112_0_gram123_run64 : Option (Grid 12) := box12112_0_gram123_run64Rows.map Grid.ofRows
private theorem box12112_0_gram123_run64_eq : (box12112_0_gram123_run32.bind (run row12112Orientation.signs 5 0x51baa1b7b1a5a194b563)) = box12112_0_gram123_run64 := by decide +kernel

private theorem box12112_0_gram123_run : box12112_0_gram122_left.bind (run row12112Orientation.signs 69 0x51baa1b7b1a5a194b563b372b1327132a941a721b32151bab1a5a285a8759183b563b263b16351632163b372a172b1327132a72161977695a2857285a8759365a1949183b263b37275327132a72195865386a28572859365a1949183b2638653b37276327532653271329586538672859365b1657283b5637563b2638653538286326532813261322130) = box12112_0_gram123_run64 :=
  run_from_eq row12112Orientation.signs 32 37 0x51baa1b7b1a5a194b563b372b1327132a941a721b32151bab1a5a285a8759183b563b263b16351632163b372a172b1327132a72161977695a2857285a8759365a1949183b263b37275327132a72195865386a28572859365a1949183b2638653b37276327532653271329586538672859365b1657283b5637563b2638653538286326532813261322130 box12112_0_gram123_run0_eq (run_from_eq row12112Orientation.signs 32 5 0x51baa1b7b1a5a194b563b372b1327132a941a721b32151bab1a5a285a8759183b563b263b16351632163b372a172b1327132a72161977695a2857285a8759365a1949183b263b3727532 box12112_0_gram123_run32_eq (box12112_0_gram123_run64_eq))

def box12112_0_gram123 : Tree 12 := .close 69 0x51baa1b7b1a5a194b563b372b1327132a941a721b32151bab1a5a285a8759183b563b263b16351632163b372a172b1327132a72161977695a2857285a8759365a1949183b263b37275327132a72195865386a28572859365a1949183b2638653b37276327532653271329586538672859365b1657283b5637563b2638653538286326532813261322130
private theorem box12112_0_gram123_checked : box12112_0_gram123.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram122_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram123_run (by decide +kernel)

private def box12112_0_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram122_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_0_gram124_run0 : Option (Grid 12) := box12112_0_gram124_run0Rows.map Grid.ofRows
private theorem box12112_0_gram124_run0_eq : (box12112_0_gram122_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_0_gram124_run0 := by decide +kernel

private theorem box12112_0_gram124_run : box12112_0_gram122_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_0_gram124_run0 :=
  box12112_0_gram124_run0_eq

def box12112_0_gram124 : Tree 12 := .close 1 0x8032
private theorem box12112_0_gram124_checked : box12112_0_gram124.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram122_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram124_run (by decide +kernel)

def box12112_0_gram122 : Tree 12 := .split 16 0xb38795868653b83265323280b38780626052b832b387768386535082b8328632 2 3 (26910423404127) box12112_0_gram123 box12112_0_gram124
private theorem box12112_0_gram122_checked : box12112_0_gram122.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram121_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram122_run box12112_0_gram122_left_eq box12112_0_gram122_right_eq box12112_0_gram123_checked box12112_0_gram124_checked

private def box12112_0_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram121_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_0_gram125_run0 : Option (Grid 12) := box12112_0_gram125_run0Rows.map Grid.ofRows
private theorem box12112_0_gram125_run0_eq : (box12112_0_gram121_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_0_gram125_run0 := by decide +kernel

private theorem box12112_0_gram125_run : box12112_0_gram121_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_0_gram125_run0 :=
  box12112_0_gram125_run0_eq

private def box12112_0_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram125_run0 0 0 2 3 (29519347427611) false).map Grid.toRows)
private def box12112_0_gram125_left : Option (Grid 12) := box12112_0_gram125_leftRows.map Grid.ofRows
private theorem box12112_0_gram125_left_eq : splitChild? row12112Orientation.signs box12112_0_gram125_run0 0 0 2 3 (29519347427611) false = box12112_0_gram125_left := by decide +kernel

private def box12112_0_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram125_run0 0 0 2 3 (29519347427611) true).map Grid.toRows)
private def box12112_0_gram125_right : Option (Grid 12) := box12112_0_gram125_rightRows.map Grid.ofRows
private theorem box12112_0_gram125_right_eq : splitChild? row12112Orientation.signs box12112_0_gram125_run0 0 0 2 3 (29519347427611) true = box12112_0_gram125_right := by decide +kernel

private def box12112_0_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram125_left.bind (run row12112Orientation.signs 27 0x76b3b263b372b263b372b263b372b263b372b263b3727285b263b372753272857532728575324210728572837563b263653251322130))).map Grid.toRows)
private def box12112_0_gram126_run0 : Option (Grid 12) := box12112_0_gram126_run0Rows.map Grid.ofRows
private theorem box12112_0_gram126_run0_eq : (box12112_0_gram125_left.bind (run row12112Orientation.signs 27 0x76b3b263b372b263b372b263b372b263b372b263b3727285b263b372753272857532728575324210728572837563b263653251322130)) = box12112_0_gram126_run0 := by decide +kernel

private theorem box12112_0_gram126_run : box12112_0_gram125_left.bind (run row12112Orientation.signs 27 0x76b3b263b372b263b372b263b372b263b372b263b3727285b263b372753272857532728575324210728572837563b263653251322130) = box12112_0_gram126_run0 :=
  box12112_0_gram126_run0_eq

private def box12112_0_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram126_run0 0 0 3 6 (-2691797514579) false).map Grid.toRows)
private def box12112_0_gram126_left : Option (Grid 12) := box12112_0_gram126_leftRows.map Grid.ofRows
private theorem box12112_0_gram126_left_eq : splitChild? row12112Orientation.signs box12112_0_gram126_run0 0 0 3 6 (-2691797514579) false = box12112_0_gram126_left := by decide +kernel

private def box12112_0_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram126_run0 0 0 3 6 (-2691797514579) true).map Grid.toRows)
private def box12112_0_gram126_right : Option (Grid 12) := box12112_0_gram126_rightRows.map Grid.ofRows
private theorem box12112_0_gram126_right_eq : splitChild? row12112Orientation.signs box12112_0_gram126_run0 0 0 3 6 (-2691797514579) true = box12112_0_gram126_right := by decide +kernel

private def box12112_0_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram126_left.bind (run row12112Orientation.signs 17 0x432142964365645354bab43292714310403143b2b372425154bab563516365326132))).map Grid.toRows)
private def box12112_0_gram127_run0 : Option (Grid 12) := box12112_0_gram127_run0Rows.map Grid.ofRows
private theorem box12112_0_gram127_run0_eq : (box12112_0_gram126_left.bind (run row12112Orientation.signs 17 0x432142964365645354bab43292714310403143b2b372425154bab563516365326132)) = box12112_0_gram127_run0 := by decide +kernel

private theorem box12112_0_gram127_run : box12112_0_gram126_left.bind (run row12112Orientation.signs 17 0x432142964365645354bab43292714310403143b2b372425154bab563516365326132) = box12112_0_gram127_run0 :=
  box12112_0_gram127_run0_eq

def box12112_0_gram127 : Tree 12 := .close 17 0x432142964365645354bab43292714310403143b2b372425154bab563516365326132
private theorem box12112_0_gram127_checked : box12112_0_gram127.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram126_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram127_run (by decide +kernel)

private def box12112_0_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram126_right.bind (run row12112Orientation.signs 32 0xb2a3b263a253a3b2b372a3414310a28572857563b263a253a3b243b2b372a17271324251403154baa8b5a7b5a285728576b3b5637563b26343b2b372425154baa3b7a8b5a7b5728576b3b873b5637563b2635163b37265326132))).map Grid.toRows)
private def box12112_0_gram128_run0 : Option (Grid 12) := box12112_0_gram128_run0Rows.map Grid.ofRows
private theorem box12112_0_gram128_run0_eq : (box12112_0_gram126_right.bind (run row12112Orientation.signs 32 0xb2a3b263a253a3b2b372a3414310a28572857563b263a253a3b243b2b372a17271324251403154baa8b5a7b5a285728576b3b5637563b26343b2b372425154baa3b7a8b5a7b5728576b3b873b5637563b2635163b37265326132)) = box12112_0_gram128_run0 := by decide +kernel

private def box12112_0_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram128_run0.bind (run row12112Orientation.signs 13 0xb2a3b263a253a3b2b372a3414310a28572857563b263a253a3b2))).map Grid.toRows)
private def box12112_0_gram128_run32 : Option (Grid 12) := box12112_0_gram128_run32Rows.map Grid.ofRows
private theorem box12112_0_gram128_run32_eq : (box12112_0_gram128_run0.bind (run row12112Orientation.signs 13 0xb2a3b263a253a3b2b372a3414310a28572857563b263a253a3b2)) = box12112_0_gram128_run32 := by decide +kernel

private theorem box12112_0_gram128_run : box12112_0_gram126_right.bind (run row12112Orientation.signs 45 0xb2a3b263a253a3b2b372a3414310a28572857563b263a253a3b243b2b372a17271324251403154baa8b5a7b5a285728576b3b5637563b26343b2b372425154baa3b7a8b5a7b5728576b3b873b5637563b2635163b37265326132) = box12112_0_gram128_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xb2a3b263a253a3b2b372a3414310a28572857563b263a253a3b243b2b372a17271324251403154baa8b5a7b5a285728576b3b5637563b26343b2b372425154baa3b7a8b5a7b5728576b3b873b5637563b2635163b37265326132 box12112_0_gram128_run0_eq (box12112_0_gram128_run32_eq)

def box12112_0_gram128 : Tree 12 := .close 45 0xb2a3b263a253a3b2b372a3414310a28572857563b263a253a3b243b2b372a17271324251403154baa8b5a7b5a285728576b3b5637563b26343b2b372425154baa3b7a8b5a7b5728576b3b873b5637563b2635163b37265326132
private theorem box12112_0_gram128_checked : box12112_0_gram128.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram126_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram128_run (by decide +kernel)

def box12112_0_gram126 : Tree 12 := .split 27 0x76b3b263b372b263b372b263b372b263b372b263b3727285b263b372753272857532728575324210728572837563b263653251322130 3 6 (-2691797514579) box12112_0_gram127 box12112_0_gram128
private theorem box12112_0_gram126_checked : box12112_0_gram126.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram125_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram126_run box12112_0_gram126_left_eq box12112_0_gram126_right_eq box12112_0_gram127_checked box12112_0_gram128_checked

private def box12112_0_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram125_right.bind (run row12112Orientation.signs 32 0x619464834321869084904296928690869071869064807032907140317285805270325032849143917521728391837183506386539362906281528632813261325132603292712130))).map Grid.toRows)
private def box12112_0_gram129_run0 : Option (Grid 12) := box12112_0_gram129_run0Rows.map Grid.ofRows
private theorem box12112_0_gram129_run0_eq : (box12112_0_gram125_right.bind (run row12112Orientation.signs 32 0x619464834321869084904296928690869071869064807032907140317285805270325032849143917521728391837183506386539362906281528632813261325132603292712130)) = box12112_0_gram129_run0 := by decide +kernel

private def box12112_0_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram129_run0.bind (run row12112Orientation.signs 4 0x6194648343218690))).map Grid.toRows)
private def box12112_0_gram129_run32 : Option (Grid 12) := box12112_0_gram129_run32Rows.map Grid.ofRows
private theorem box12112_0_gram129_run32_eq : (box12112_0_gram129_run0.bind (run row12112Orientation.signs 4 0x6194648343218690)) = box12112_0_gram129_run32 := by decide +kernel

private theorem box12112_0_gram129_run : box12112_0_gram125_right.bind (run row12112Orientation.signs 36 0x619464834321869084904296928690869071869064807032907140317285805270325032849143917521728391837183506386539362906281528632813261325132603292712130) = box12112_0_gram129_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x619464834321869084904296928690869071869064807032907140317285805270325032849143917521728391837183506386539362906281528632813261325132603292712130 box12112_0_gram129_run0_eq (box12112_0_gram129_run32_eq)

def box12112_0_gram129 : Tree 12 := .close 36 0x619464834321869084904296928690869071869064807032907140317285805270325032849143917521728391837183506386539362906281528632813261325132603292712130
private theorem box12112_0_gram129_checked : box12112_0_gram129.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram125_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram129_run (by decide +kernel)

def box12112_0_gram125 : Tree 12 := .split 1 0x7285 2 3 (29519347427611) box12112_0_gram126 box12112_0_gram129
private theorem box12112_0_gram125_checked : box12112_0_gram125.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram121_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram125_run box12112_0_gram125_left_eq box12112_0_gram125_right_eq box12112_0_gram126_checked box12112_0_gram129_checked

def box12112_0_gram121 : Tree 12 := .split 6 0x756376835163516265326132 2 8 (-180177260714722) box12112_0_gram122 box12112_0_gram125
private theorem box12112_0_gram121_checked : box12112_0_gram121.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram101_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram121_run box12112_0_gram121_left_eq box12112_0_gram121_right_eq box12112_0_gram122_checked box12112_0_gram125_checked

def box12112_0_gram101 : Tree 12 := .split 2 0x86322130 3 6 (-14848526844376) box12112_0_gram102 box12112_0_gram121
private theorem box12112_0_gram101_checked : box12112_0_gram101.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram100_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram101_run box12112_0_gram101_left_eq box12112_0_gram101_right_eq box12112_0_gram102_checked box12112_0_gram121_checked

private def box12112_0_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram100_right.bind (run row12112Orientation.signs 22 0x8231213032988296928686738632769192718231619882967283918393628632813261329271823172302130))).map Grid.toRows)
private def box12112_0_gram130_run0 : Option (Grid 12) := box12112_0_gram130_run0Rows.map Grid.ofRows
private theorem box12112_0_gram130_run0_eq : (box12112_0_gram100_right.bind (run row12112Orientation.signs 22 0x8231213032988296928686738632769192718231619882967283918393628632813261329271823172302130)) = box12112_0_gram130_run0 := by decide +kernel

private theorem box12112_0_gram130_run : box12112_0_gram100_right.bind (run row12112Orientation.signs 22 0x8231213032988296928686738632769192718231619882967283918393628632813261329271823172302130) = box12112_0_gram130_run0 :=
  box12112_0_gram130_run0_eq

def box12112_0_gram130 : Tree 12 := .close 22 0x8231213032988296928686738632769192718231619882967283918393628632813261329271823172302130
private theorem box12112_0_gram130_checked : box12112_0_gram130.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram100_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram130_run (by decide +kernel)

def box12112_0_gram100 : Tree 12 := .split 1 0x7283 2 3 (45428816781313) box12112_0_gram101 box12112_0_gram130
theorem box12112_0_gram100_checked : box12112_0_gram100.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram99_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram100_run box12112_0_gram100_left_eq box12112_0_gram100_right_eq box12112_0_gram101_checked box12112_0_gram130_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
